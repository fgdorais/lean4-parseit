import ParseItExamples.MIDI

open MIDI

/-- Chunk with the correct length. -/
private def chunk (type : String) (data : Array UInt8) : Array UInt8 :=
  let n := data.size
  type.toUTF8.data ++ #[(n >>> 24).toUInt8, (n >>> 16).toUInt8, (n >>> 8).toUInt8, n.toUInt8]
    ++ data

private def header : Array UInt8 := chunk "MThd" #[0, 0, 0, 1, 0, 96]

private def parse? (data : Array UInt8) : Option File := (MIDI.parse ⟨data⟩).toOption

/-- Events of a file with a single track. -/
private def track? (data : Array UInt8) : Option (Array TimedEvent) :=
  (parse? (header ++ chunk "MTrk" data)).bind (·.tracks[0]?)

private def error (data : Array UInt8) : String :=
  match MIDI.parse ⟨data⟩ with
  | .ok _ => "ok"
  | .error e => e

/-! Variable-length quantities, with the examples from the specification -/

private def varLength? (data : Array UInt8) : Option Nat :=
  ((varLength <* ParseIt.endOfInput).parseByteArray ⟨data⟩).toOption

#guard varLength? #[0x00] == some 0
#guard varLength? #[0x7F] == some 0x7F
#guard varLength? #[0x81, 0x00] == some 0x80
#guard varLength? #[0xFF, 0x7F] == some 0x3FFF
#guard varLength? #[0x81, 0x80, 0x00] == some 0x4000
#guard varLength? #[0xFF, 0xFF, 0xFF, 0x7F] == some 0x0FFFFFFF
#guard varLength? #[] == none
#guard varLength? #[0x81] == none
#guard varLength? #[0x81, 0x80, 0x80, 0x80, 0x00] == none

/-! The format 0 example file from the specification, which uses running status -/

private def specFile : Array UInt8 := #[
  0x4D, 0x54, 0x68, 0x64, 0x00, 0x00, 0x00, 0x06, 0x00, 0x00, 0x00, 0x01, 0x00, 0x60,
  0x4D, 0x54, 0x72, 0x6B, 0x00, 0x00, 0x00, 0x3B,
  0x00, 0xFF, 0x58, 0x04, 0x04, 0x02, 0x18, 0x08,
  0x00, 0xFF, 0x51, 0x03, 0x07, 0xA1, 0x20,
  0x00, 0xC0, 0x05,
  0x00, 0xC1, 0x2E,
  0x00, 0xC2, 0x46,
  0x00, 0x92, 0x30, 0x60,
  0x00, 0x3C, 0x60,
  0x60, 0x91, 0x43, 0x40,
  0x60, 0x90, 0x4C, 0x20,
  0x81, 0x40, 0x82, 0x30, 0x40,
  0x00, 0x3C, 0x40,
  0x00, 0x81, 0x43, 0x40,
  0x00, 0x80, 0x4C, 0x40,
  0x00, 0xFF, 0x2F, 0x00]

#guard parse? specFile == some {
  format := .single
  division := .metrical 96
  tracks := #[#[
    ⟨0, .other 0x58 #[4, 2, 24, 8]⟩,
    ⟨0, .tempo 500000⟩,
    ⟨0, .channel 0 (.program 5)⟩,
    ⟨0, .channel 1 (.program 46)⟩,
    ⟨0, .channel 2 (.program 70)⟩,
    ⟨0, .channel 2 (.noteOn 48 96)⟩,
    ⟨0, .channel 2 (.noteOn 60 96)⟩,
    ⟨96, .channel 1 (.noteOn 67 64)⟩,
    ⟨96, .channel 0 (.noteOn 76 32)⟩,
    ⟨192, .channel 2 (.noteOff 48 64)⟩,
    ⟨0, .channel 2 (.noteOff 60 64)⟩,
    ⟨0, .channel 1 (.noteOff 67 64)⟩,
    ⟨0, .channel 0 (.noteOff 76 64)⟩]] }

-- no proper prefix is a valid file
#guard (List.range specFile.size).all fun n => (parse? (specFile.take n)).isNone

/-! Events -/

#guard track? #[0, 0xFF, 0x2F, 0] == some #[]
#guard track? #[0, 0xEF, 0x00, 0x40, 0, 0xFF, 0x2F, 0] ==
  some #[⟨0, .channel 15 (.pitchBend 8192)⟩]
#guard track? #[0, 0xA0, 1, 2, 3, 0xB0, 4, 5, 6, 0xD0, 7, 0, 0xFF, 0x2F, 0] == some #[
  ⟨0, .channel 0 (.keyPressure 1 2)⟩,
  ⟨3, .channel 0 (.control 4 5)⟩,
  ⟨6, .channel 0 (.channelPressure 7)⟩]
#guard track? #[0, 0xF0, 2, 0x43, 0xF7, 1, 0xF7, 1, 0xF8, 0, 0xFF, 0x2F, 0] == some #[
  ⟨0, .sysEx #[0x43, 0xF7]⟩, ⟨1, .escape #[0xF8]⟩]
-- data byte without a status byte
#guard track? #[0, 0x40, 0x40, 0, 0xFF, 0x2F, 0] == none
-- running status does not continue after a meta event
#guard track? #[0, 0xC0, 1, 0, 0xFF, 0x01, 0, 0, 2, 0, 0xFF, 0x2F, 0] == none
-- system real time messages are not allowed in files
#guard track? #[0, 0xF8, 0, 0xFF, 0x2F, 0] == none
-- end of track is missing, malformed or early
#guard track? #[0, 0xC0, 1] == none
#guard track? #[0, 0xFF, 0x2F, 1, 0, 0, 0xFF, 0x2F, 0] == none
#guard track? #[0, 0xFF, 0x2F, 0, 0, 0xFF, 0x2F, 0] == none

/-! Chunks -/

private def emptyTrack : Array UInt8 := chunk "MTrk" #[0, 0xFF, 0x2F, 0]
private def alien : Array UInt8 := chunk "XFIH" #[1, 2, 3]

#guard parse? (alien ++ header ++ emptyTrack) == none
#guard parse? (header ++ alien ++ alien ++ emptyTrack ++ alien) ==
  some ⟨.single, .metrical 96, #[#[]]⟩
#guard parse? (chunk "MThd" #[0, 1, 0, 2, 0xE7, 40] ++ emptyTrack ++ alien ++ emptyTrack) ==
  some ⟨.simultaneous, .timecode 25 40, #[#[], #[]]⟩
#guard parse? (chunk "MThd" #[0, 2, 0, 1, 0, 96, 1, 2] ++ emptyTrack) ==
  some ⟨.independent, .metrical 96, #[#[]]⟩
#guard parse? (chunk "MThd" #[0, 3, 0, 1, 0, 96] ++ emptyTrack) == none
#guard parse? (chunk "MThd" #[0, 0, 0, 2, 0, 96] ++ emptyTrack ++ emptyTrack) == none
#guard parse? (chunk "MThd" #[0, 0, 0, 1] ++ emptyTrack) == none
-- wrong number of tracks
#guard parse? header == none
#guard parse? (header ++ emptyTrack ++ emptyTrack) == none
-- lengths far beyond the end of the input
#guard parse? (header ++ "XFIH".toUTF8.data ++ #[0xFF, 0xFF, 0xFF, 0xFF]) == none
#guard track? #[0, 0xF0, 0xFF, 0xFF, 0xFF, 0x7F] == none

/-! Errors -/

#guard error #[] == "unexpected input at 0; expected MThd chunk at 0"
#guard (error (header ++ chunk "MTrk" #[0, 0xF8])).endsWith
  "unexpected input 248 at 23; expected event at 23"
#guard error (header ++ chunk "MTrk" #[0, 0xFF, 0x2F, 0, 0]) ==
  "unexpected input at 26; expected end of track at 27 at 26"
