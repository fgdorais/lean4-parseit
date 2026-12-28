import ParseItExamples.Catalan

open Catalan

private def parse? (s : String) : Option Tree := (Catalan.parse s).toOption

private def errorPos? (s : String) : Option Nat :=
  match Catalan.parse s with
  | .ok _ => none
  | .error e => some e.pos.byteIdx

#guard parse? "" == some .nil
#guard parse? "()" == some (.node .nil .nil)
#guard parse? "()()" == some (.node .nil (.node .nil .nil))
#guard parse? "(())" == some (.node (.node .nil .nil) .nil)
#guard parse? "(()())()" ==
  some (.node (.node .nil (.node .nil .nil)) (.node .nil .nil))

#guard errorPos? "(" == some 1
#guard errorPos? ")" == some 0
#guard errorPos? "(()" == some 3
#guard errorPos? "())" == some 2
#guard errorPos? "(x)" == some 1
#guard errorPos? "() " == some 2

/-- All strings of `n` brackets. -/
private def strings : Nat → List String
  | 0 => [""]
  | n + 1 => (strings n).flatMap fun s => [s ++ "(", s ++ ")"]

-- the number of strings with `n` pairs of brackets that parse is the `n`-th Catalan number
#guard (List.range 6).map (fun n => ((strings (2 * n)).filterMap parse?).length) ==
  [1, 1, 2, 5, 14, 42]

-- deep and long strings
#guard (parse? ("".pushn '(' 1000 |>.pushn ')' 1000)).isSome
#guard (parse? (String.join (List.replicate 1000 "()"))).isSome

/-! The proofs only use the standard axioms -/

/-- info: 'Catalan.parse_eq_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms parse_eq_ok_iff

/-- info: 'Catalan.parse_succeeds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms parse_succeeds_iff

example : ∃ t, Catalan.parse "(()())()" = .ok t := by
  rw [parse_succeeds_iff]; decide +kernel
