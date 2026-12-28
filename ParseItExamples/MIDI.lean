/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import ParseIt

/-! # A MIDI file parser

This example parses binary input: the tokens are the bytes of a `ByteArray`. Standard MIDI files
have several features that are common in binary formats.

* The file is a sequence of *chunks*. Each has a four byte type, the length of its data as a 32-bit
  big-endian integer, and then the data. Chunks of unknown type must be skipped.
* Times and lengths inside tracks are *variable-length quantities*, with seven bits in each byte.
  The high bit is set on every byte except the last.
* A channel message can omit its status byte when it is the same as for the previous message. This
  is called *running status*. It looks like it needs a parser with state, but it can be expressed in
  the grammar: a status byte is followed by one or more messages.

The format is defined in the [Standard MIDI Files specification][SMF].

[SMF]: https://midi.org/standard-midi-files-specification
-/

namespace MIDI

open ParseIt

/-! ## Syntax tree -/

/-- Messages for one channel. -/
inductive Message where
  /-- Release a key. -/
  | noteOff (key velocity : Fin 128)
  /-- Press a key. Velocity 0 also means release. -/
  | noteOn (key velocity : Fin 128)
  /-- Change the pressure on one key. -/
  | keyPressure (key pressure : Fin 128)
  /-- Change the value of a controller. -/
  | control (controller value : Fin 128)
  /-- Select an instrument. -/
  | program (number : Fin 128)
  /-- Change the pressure on the whole channel. -/
  | channelPressure (pressure : Fin 128)
  /-- Bend the pitch. The center value is 8192. -/
  | pitchBend (value : Fin 16384)
deriving Repr, DecidableEq

/-- Track events. The end of track event is not included since it is part of the track syntax. -/
inductive Event where
  /-- Message for a channel. -/
  | channel (channel : Fin 16) (message : Message)
  /-- System exclusive message, or a part of one. -/
  | sysEx (data : Array UInt8)
  /-- Arbitrary bytes to transmit. -/
  | escape (data : Array UInt8)
  /-- Tempo, in microseconds per quarter note. -/
  | tempo (microseconds : Nat)
  /-- Any other meta event, not decoded. -/
  | other (type : Fin 128) (data : Array UInt8)
deriving Repr, DecidableEq

/-- An event with the number of ticks since the previous event. -/
structure TimedEvent where
  /-- Ticks since the previous event. -/
  delta : Nat
  /-- The event. -/
  event : Event
deriving Repr, DecidableEq

/-- How the tracks of a file are related. -/
inductive Format where
  /-- Format 0: one track. -/
  | single
  /-- Format 1: tracks to play simultaneously. -/
  | simultaneous
  /-- Format 2: independent tracks. -/
  | independent
deriving Repr, DecidableEq

/-- The meaning of ticks. -/
inductive Division where
  /-- Ticks per quarter note. -/
  | metrical (ticks : Nat)
  /-- Frames per second, where 29 means 29.97, and ticks per frame. -/
  | timecode (frames ticks : Nat)
deriving Repr, DecidableEq

/-- Contents of a MIDI file. -/
structure File where
  /-- How the tracks are related. -/
  format : Format
  /-- The meaning of ticks. -/
  division : Division
  /-- The events of each track. -/
  tracks : Array (Array TimedEvent)
deriving Repr, DecidableEq

/-! ## Bytes and numbers -/

/-- MIDI parser monad. -/
protected abbrev Parser := ParseIt.Parser (Error.Simple ByteIterator) ByteIterator UInt8

/--
Parse `n` bytes of data.

The length `n` comes from the input so it can't be trusted. This is why this is not `take n`, which
allocates space for `n` results before parsing any.
-/
def bytes (n : Nat) : MIDI.Parser (Array UInt8) :=
  foldlN n Array.push #[] anyToken

/-- Parse an `n` byte big-endian integer. -/
def bigEndian (n : Nat) : MIDI.Parser Nat :=
  foldlN n (fun x b => 256 * x + b.toNat) 0 anyToken

/-- Parse a data byte. The high bit is always clear. -/
def dataByte : MIDI.Parser (Fin 128) :=
  tokenMap fun b => if h : b.toNat < 128 then some ⟨b.toNat, h⟩ else none

/-- Parse a variable-length quantity, which has at most four bytes. -/
def varLength : MIDI.Parser Nat :=
  withErrorMessage "expected variable-length quantity" do
    let high ← foldlUpTo 3 (fun x b => 128 * x + (b.toNat - 128)) 0 (tokenFilter (· ≥ 128))
    let low ← dataByte
    return 128 * high + low

/-! ## Events -/

/-- Parse a status byte for a channel message. Returns the kind of message and the channel. -/
def channelStatus : MIDI.Parser (UInt8 × Fin 16) :=
  tokenMap fun b =>
    if 0x80 ≤ b ∧ b < 0xF0 then some (b >>> 4, Fin.ofNat 16 b.toNat) else none

/-- Parse the data bytes for a channel message of the given kind. -/
def message : UInt8 → MIDI.Parser Message
  | 0x8 => .noteOff <$> dataByte <*> dataByte
  | 0x9 => .noteOn <$> dataByte <*> dataByte
  | 0xA => .keyPressure <$> dataByte <*> dataByte
  | 0xB => .control <$> dataByte <*> dataByte
  | 0xC => .program <$> dataByte
  | 0xD => .channelPressure <$> dataByte
  | 0xE => do
    -- the low bits come first
    let low ← dataByte
    let high ← dataByte
    return .pitchBend ⟨128 * high + low, by omega⟩
  | _ => throwUnexpected

/--
Parse a status byte with all the channel messages that use it. The time before the first message is
`delta`.

After the first message, repetition ends when a time is not followed by a data byte. That time is
not consumed, so it is still there for the next event.
-/
def channelEvents (delta : Nat) : MIDI.Parser (Array TimedEvent) := do
  let (kind, channel) ← channelStatus
  let event := .channel channel <$> message kind
  let first ← event
  foldl Array.push #[⟨delta, first⟩] (TimedEvent.mk <$> varLength <*> event)

/-- Parse a system exclusive event. -/
def sysExEvent : MIDI.Parser Event :=
  first [
    token 0xF0 *> .sysEx <$> (varLength >>= bytes),
    token 0xF7 *> .escape <$> (varLength >>= bytes)]

/-- Parse a meta event other than end of track. -/
def metaEvent : MIDI.Parser Event := do
  drop 1 <| token 0xFF
  notFollowedBy (token 0x2F)
  let type ← dataByte
  if type = 0x51 then
    drop 1 <| token 3
    .tempo <$> bigEndian 3
  else
    .other type <$> (varLength >>= bytes)

/-- Parse the next events in a track. There can be more than one because of running status. -/
def events : MIDI.Parser (Array TimedEvent) := do
  let delta ← varLength
  withErrorMessage "expected event" <| first [
    channelEvents delta,
    (#[⟨delta, ·⟩]) <$> (sysExEvent <|> metaEvent)]

/-- Parse the end of track event. -/
def endOfTrack : MIDI.Parser Unit :=
  varLength *> drop 1 (tokenArray #[0xFF, 0x2F, 0x00])

/-! ## Chunks -/

/-- Parse the type of a chunk, which must be `type`, and then the length of its data. -/
def chunkStart (type : String) : MIDI.Parser Nat :=
  withErrorMessage s!"expected {type} chunk" do
    drop 1 <| tokenArray type.toUTF8.data
    bigEndian 4

/-- Parse a track chunk. The end of track event must be exactly at the end of the chunk. -/
def track : MIDI.Parser (Array TimedEvent) := do
  let length ← chunkStart "MTrk"
  let start : Nat ← getPos
  let (groups, _) ← takeUntil endOfTrack events
  let stop : Nat ← getPos
  unless stop = start + length do
    throwUnexpectedWithMessage (msg := s!"expected end of track at {start + length}")
  return groups.flatten

/-- Skip a chunk that is not a track. -/
def alienChunk : MIDI.Parser Unit := do
  notFollowedBy (chunkStart "MTrk")
  drop 4 anyToken
  let length ← bigEndian 4
  drop length anyToken

/-- Parse the format in the file header. -/
def format : MIDI.Parser Format :=
  withErrorMessage "expected format" do
    match ← bigEndian 2 with
    | 0 => return .single
    | 1 => return .simultaneous
    | 2 => return .independent
    | _ => throwUnexpected

/-- Parse the division in the file header. -/
def division : MIDI.Parser Division := do
  let high ← anyToken
  let low ← anyToken
  if high < 128 then
    return .metrical (256 * high.toNat + low.toNat)
  else
    -- the high byte is the negative of the number of frames per second
    return .timecode (256 - high.toNat) low.toNat

/-- Parse a MIDI file. -/
def file : MIDI.Parser File := do
  let length ← chunkStart "MThd"
  if length < 6 then
    throwUnexpectedWithMessage (msg := "header is too short")
  let format ← format
  let numTracks ← bigEndian 2
  if format = .single ∧ numTracks ≠ 1 then
    throwUnexpectedWithMessage (msg := "expected exactly one track")
  let division ← division
  -- later versions of the format may have a longer header
  drop (length - 6) anyToken
  let tracks ← take numTracks (dropMany alienChunk *> track)
  dropMany alienChunk
  endOfInput
  return { format, division, tracks }

/-- Parse the contents of a MIDI file. -/
def parse (data : ByteArray) : Except String File :=
  (file.parseByteArray data).mapError toString

end MIDI
