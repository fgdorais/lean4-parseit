/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import ParseIt

/-! # A lambda calculus parser with well-scoped results

In this example, the results of the parser carry proofs. The input is a term of the untyped lambda
calculus, where variables have names:
```
<term> ::= <atom> | <term> <atom>
<atom> ::= <name> | <abstraction> | "(" <term> ")"
<abstraction> ::= <lambda> <names> "." <term>
<names> ::= <name> | <name> <names>
<lambda> ::= "λ" | "\"
```
As usual, the body of an abstraction extends as far as possible.

The output is a `Term n`, where variables are replaced by numbers less than `n`, the number of
variables in scope. A `Term 0` is a closed term, so a parser for `Term 0` can't return a term with
an unbound variable: that would be a type error in the parser. Instead, unbound variables are
reported as parse errors.

There are two places where proofs are used:

* `resolve` finds the variable that a name refers to. Its result has a proof that this is the
  innermost variable with that name, or a proof that there is none.
* `Term.whnf` evaluates closed terms. It has no error case for unbound variables since the types
  show that there are none.
-/

namespace Lambda

open ParseIt ParseIt.Char

/-! ## Terms -/

/--
Terms with `n` variables in scope. Variables are de Bruijn indices: `0` is the innermost variable.
Names are not recorded, so terms that only differ in the names of bound variables are equal.
-/
inductive Term : Nat → Type where
  /-- A variable in scope. -/
  | var {n : Nat} (i : Fin n) : Term n
  /-- Abstraction. The body has one more variable in scope. -/
  | lam {n : Nat} (body : Term (n + 1)) : Term n
  /-- Application. -/
  | app {n : Nat} (function argument : Term n) : Term n
deriving Repr, DecidableEq

/-! ## Names -/

/--
The meaning of the name `x` in `scope`, the list of names of the variables in scope with the
innermost first.
-/
inductive Resolution (scope : List String) (x : String) where
  /-- The name refers to variable `i`, which is the innermost one with that name. -/
  | bound (i : Fin scope.length) (name_eq : scope[i] = x) (innermost : ∀ j < i, scope[j] ≠ x)
  /-- There is no variable with that name. -/
  | unbound (not_mem : x ∉ scope)

/-- Find the variable that `x` refers to. -/
def resolve (scope : List String) (x : String) : Resolution scope x :=
  match scope with
  | [] => .unbound List.not_mem_nil
  | y :: scope =>
    if h : y = x then
      .bound ⟨0, Nat.zero_lt_succ _⟩ h fun _ hj => absurd hj (Nat.not_lt_zero _)
    else
      match resolve scope x with
      | .bound i name_eq innermost =>
        .bound i.succ name_eq fun
          | ⟨0, _⟩, _ => h
          | ⟨j + 1, hj⟩, hlt =>
            innermost ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (Nat.lt_of_succ_lt_succ hlt)
      | .unbound not_mem => .unbound (by grind)

/-! ## Parser -/

/-- Parse errors. -/
inductive Error where
  /-- The input at `pos` does not follow the syntax. -/
  | syntax (pos : String.Pos.Raw)
  /-- The variable `name` at `pos` is not in scope. -/
  | unbound (name : String) (pos : String.Pos.Raw)
deriving Repr, DecidableEq

/-- Position of an error. -/
def Error.pos : Error → String.Pos.Raw
  | .syntax pos => pos
  | .unbound _ pos => pos

instance : ToString Error where
  toString
  | .syntax pos => s!"syntax error at byte {pos.byteIdx}"
  | .unbound name pos => s!"unbound variable {name} at byte {pos.byteIdx}"

/--
When all alternatives fail, the error furthest into the input is reported. For errors at the same
position, the first is reported. Since `atom` tries variables first, this keeps `unbound` errors.
-/
instance : ParseIt.Error Lambda.Error CharIterator Char where
  unexpected it _ := .syntax (HasPos.pos it)
  addMessage e _ _ := e
  merge e₁ e₂ := if e₁.pos < e₂.pos then e₂ else e₁

/-- Lambda calculus parser monad. -/
protected abbrev Parser := ParseIt.Parser Lambda.Error CharIterator Char

instance {α} : Inhabited (Lambda.Parser α) := ⟨throwUnexpected⟩

/-- Parse `p` and skip the white space after it. -/
def lexeme {α} (p : Lambda.Parser α) : Lambda.Parser α :=
  p <* dropMany ASCII.whitespace

/-- Parse a symbol. -/
def symbol (c : Char) : Lambda.Parser Unit :=
  lexeme <| drop 1 (char c)

/-- Parse a name: a letter and then any number of letters and digits. -/
def name : Lambda.Parser String :=
  lexeme do
    let (_, s) ← captureSlice (ASCII.alpha *> dropMany ASCII.alphanum)
    return s.copy

/-- Parse a variable, which must be in scope. -/
def boundVar (scope : List String) : Lambda.Parser (Term scope.length) := do
  let pos ← getPos
  let x ← name
  match resolve scope x with
  | .bound i _ _ => return .var i
  | .unbound _ => throw (.unbound x pos)

mutual

/--
Parse a term. The variables in scope are named in `scope`, with the innermost first.

The atoms continue until a closing parenthesis or the end of the input. Checking for these, instead
of using `takeMany1`, is what makes errors inside an atom errors for the whole term.
-/
partial def term (scope : List String) : Lambda.Parser (Term scope.length) := do
  let head ← atom scope
  let stop := lookAhead (symbol ')') <|> endOfInput
  Prod.fst <$> foldlUntil .app head stop (atom scope)

/-- Parse a variable, an abstraction or a term in parentheses. -/
partial def atom (scope : List String) : Lambda.Parser (Term scope.length) :=
  first [
    boundVar scope,
    (symbol 'λ' <|> symbol '\\') *> abstraction scope,
    symbol '(' *> term scope <* symbol ')']

/--
Parse an abstraction after the lambda. Each name is added to the scope for the rest of the
abstraction. Then the length of the scope is the number of variables in the body of a `lam`.
-/
partial def abstraction (scope : List String) : Lambda.Parser (Term scope.length) := do
  let x ← name
  .lam <$> first [
    symbol '.' *> term (x :: scope),
    abstraction (x :: scope)]

end

/-- Parse a closed term. -/
def parse (s : String) : Except Lambda.Error (Term 0) :=
  let p : Lambda.Parser (Term 0) := dropMany ASCII.whitespace *> term [] <* endOfInput
  p.parseString s

/-! ## Evaluation -/

namespace Term

/-- Replace each variable `i` with the variable `f i`. -/
def rename {m n : Nat} (f : Fin m → Fin n) : Term m → Term n
  | .var i => .var (f i)
  | .lam body => .lam (body.rename (Fin.cases 0 fun i => (f i).succ))
  | .app g a => .app (g.rename f) (a.rename f)

/-- Replace each variable `i` with the term `f i`. -/
def subst {m n : Nat} (f : Fin m → Term n) : Term m → Term n
  | .var i => f i
  | .lam body => .lam (body.subst (Fin.cases (.var 0) fun i => (f i).rename Fin.succ))
  | .app g a => .app (g.subst f) (a.subst f)

/-- Replace the innermost variable of `body` with `a`. -/
def instantiate {n : Nat} (body : Term (n + 1)) (a : Term n) : Term n :=
  body.subst (Fin.cases a .var)

/--
Evaluate a closed term to weak head normal form, which must be an abstraction, and return its body.
Returns `none` only if evaluation takes more than `fuel` nested steps.

For open terms, evaluation can also get stuck at a variable. Here this case is impossible because
a variable of a closed term is an element of `Fin 0`.
-/
def whnf (fuel : Nat) (t : Term 0) : Option (Term 1) :=
  match fuel, t with
  | _, .var i => i.elim0
  | _, .lam body => some body
  | 0, .app _ _ => none
  | fuel + 1, .app g a => do
    let body ← g.whnf fuel
    (body.instantiate a).whnf fuel

end Term

end Lambda
