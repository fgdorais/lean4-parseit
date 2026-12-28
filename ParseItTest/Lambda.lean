import ParseItExamples.Lambda

open Lambda

private def parse? (s : String) : Option (Term 0) := (Lambda.parse s).toOption

private def error? (s : String) : Option Lambda.Error :=
  match Lambda.parse s with
  | .ok _ => none
  | .error e => some e

/-! Names -/

-- the innermost variable is used
#guard match resolve ["x", "y", "x"] "x" with | .bound i _ _ => i == 0 | .unbound _ => false
#guard match resolve ["z", "y", "x"] "x" with | .bound i _ _ => i == 2 | .unbound _ => false
#guard match resolve ["z", "y"] "x" with | .bound .. => false | .unbound _ => true

/-! Terms -/

#guard parse? "λx. x" == some (.lam (.var 0))
#guard parse? "  \\ x .x " == some (.lam (.var 0))
#guard parse? "λx y. x" == some (.lam (.lam (.var 1)))
#guard parse? "λx y. x" == parse? "λa. λb. a"
#guard parse? "λx x. x" == some (.lam (.lam (.var 0)))
#guard parse? "λx. (λx. x) x" == some (.lam (.app (.lam (.var 0)) (.var 0)))
#guard parse? "λf x1. f x1 x1" == some (.lam (.lam (.app (.app (.var 1) (.var 0)) (.var 0))))
#guard parse? "λf x. f (f x)" == some (.lam (.lam (.app (.var 1) (.app (.var 1) (.var 0)))))
-- the body of an abstraction extends as far as possible
#guard parse? "λf. f λx. x f" == parse? "λf. (f (λx. (x f)))"

/-! Errors -/

#guard error? "x" == some (.unbound "x" ⟨0⟩)
#guard error? "\\x. x yz x" == some (.unbound "yz" ⟨6⟩)
#guard error? "\\x. (x (\\z. y))" == some (.unbound "y" ⟨12⟩)
-- the scope of a variable ends with the abstraction
#guard error? "(\\x. x) x" == some (.unbound "x" ⟨8⟩)
#guard error? "" == some (.syntax ⟨0⟩)
#guard error? "\\. x" == some (.syntax ⟨1⟩)
#guard error? "\\x" == some (.syntax ⟨2⟩)
#guard error? "\\x. " == some (.syntax ⟨4⟩)
#guard error? "\\x. (x" == some (.syntax ⟨6⟩)
#guard error? "\\x. x)" == some (.syntax ⟨5⟩)
#guard error? "\\x. x + x" == some (.syntax ⟨6⟩)
#guard (error? "\\x. y").map toString == some "unbound variable y at byte 4"

/-! Evaluation -/

private def eval? (s : String) (fuel : Nat := 100) : Option (Term 0) :=
  (parse? s).bind fun t => .lam <$> t.whnf fuel

#guard eval? "(λx y. x) (λz. z) (λz. z z)" == parse? "λz. z"
#guard eval? "(λx y. y) (λz. z) (λz. z z)" == parse? "λz. z z"
-- substitution does not capture variables
#guard eval? "(λx. (λy z. y) x) (λa. a a)" == parse? "λz. λa. a a"
#guard (Term.instantiate (.lam (.var 1)) (.var 0) : Term 1) == .lam (.var 1)
-- `2 + 2 = 4`, applied to functions that make the sum visible
#guard eval? "(λm n f x. m f (n f x)) (λf x. f (f x)) (λf x. f (f x)) (λr y. r) (λz. z)" ==
  parse? "λy. (λr y. r) ((λf x. f (f x)) (λr y. r) (λz. z))"
-- arguments are not evaluated
#guard eval? "(λx y. y) ((λx. x x) (λx. x x)) (λz. z)" == parse? "λz. z"
#guard eval? "(λx. x x) (λx. x x)" == none
