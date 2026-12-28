/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ParseIt
import all ParseIt.Basic
import all ParseIt.Combinators
import all ParseIt.Char.Basic
import all ParseIt.Input
import Init.Data.String.Lemmas.Splits
import Std.Data.Iterators.Lemmas

/-! # A verified parser for balanced brackets

In this example, we write a parser for strings of balanced brackets and prove that it is correct.
The syntax is
```
<tree> ::= "" | "(" <tree> ")" <tree>
```
so the syntax trees are binary trees. The number of binary trees with `n` nodes is the `n`-th
Catalan number, and so is the number of balanced strings with `n` pairs of brackets.

The main results are:

* `parse_eq_ok_iff`: parsing `s` returns the tree `t` exactly when `s` is the string for `t`.
* `parse_succeeds_iff`: parsing `s` succeeds exactly when the brackets in `s` are balanced, where
  balanced is defined by counting brackets, without mentioning trees.

A parser is a function from an iterator to a result. The proofs are about `Iter.toList`, the list of
tokens that are left in the input. There are three steps:

1. For each basic parser, prove a lemma that describes its result in terms of `toList`. Only this
   step depends on how the parsers are implemented, which is why this file uses `import all`.
2. Use these to prove that `tree` is sound and complete, for any iterator of characters.
3. Prove that the iterator for a string has the characters of the string, to get results about
   `parse`.
-/

namespace Catalan

open ParseIt ParseIt.Char Std

/-! ## Trees and balanced strings -/

/-- Binary trees. -/
public inductive Tree where
  /-- The empty tree. -/
  | nil
  /-- A node with two subtrees. -/
  | node (left right : Tree)
deriving Repr, DecidableEq

/-- The characters of the string for a tree. -/
@[expose]
public def Tree.toList : Tree → List Char
  | .nil => []
  | .node left right => '(' :: left.toList ++ ')' :: right.toList

/-- The string for a tree. -/
@[expose]
public def Tree.toString (t : Tree) : String := String.ofList t.toList

/--
Check that brackets are balanced, after `depth` opening brackets that are not closed yet. There must
be no other characters.
-/
@[expose]
public def isBalanced (depth : Nat) : List Char → Bool
  | [] => depth == 0
  | c :: cs =>
    if c = '(' then
      isBalanced (depth + 1) cs
    else if c = ')' then
      match depth with
      | 0 => false
      | depth + 1 => isBalanced depth cs
    else
      false

/-! ## Parser -/

section Tree
variable {ε ι : Type} [Iterator ι Id Char] [Iterators.Finite ι Id] [Error ε ι Char]

/--
Parse a tree.

This parser is recursive, and it can't be `partial` because nothing can be proved about `partial`
definitions. So it is written as a function of the iterator, to show that the iterator has advanced
at each recursive call. The `Progress` in each result is what proves this.
-/
public def tree : Parser ε ι Char Tree := fun it =>
  match Parser.run (ε := ε) (char '(') it with
  | .error _ => .ok it (.refl it) .nil
  | .ok it₁ h₁ _ =>
    match h₁ with
    | .stay h₁ => .ok it₁ (.stay h₁) .nil -- impossible
    | .moved h₁ =>
      match (tree it₁ : Result ε it₁ Tree) with
      | .error e => .error e
      | .ok it₂ h₂ left =>
        match Parser.run (ε := ε) (char ')') it₂ with
        | .error e => .error e
        | .ok it₃ h₃ _ =>
          have h₃ := (h₃.trans h₂).advanced_of_trans h₁
          match (tree it₃ : Result ε it₃ Tree) with
          | .error e => .error e
          | .ok it₄ h₄ right => .ok it₄ (h₄.trans (.moved h₃)) (.node left right)
termination_by it => it.finitelyManySteps
decreasing_by all_goals assumption

end Tree

/-- Parse a string of balanced brackets. -/
public def parse (s : String) : Except (Error.Basic CharIterator) Tree :=
  Parser.parseString (tree <* endOfInput) s

/-! ## Step 1: basic parsers -/

section NextToken
variable {ι : Type} [Iterator ι Id Char] [Iterators.Finite ι Id]

/-- `nextToken` returns the first token that is left, if any. -/
theorem nextToken_eq {β} (it : Iter (α := ι) Char)
    (yield : (rest : Iter (α := ι) Char) → Advanced rest it → Char → β) (done : Unit → β) :
    (∃ rest h c, it.toList = c :: rest.toList ∧ nextToken it yield done = yield rest h c) ∨
    (it.toList = [] ∧ nextToken it yield done = done ()) := by
  fun_induction nextToken it yield done with
  | case1 it yield rest c h hs =>
    left
    exact ⟨rest, .of_yield h, c, by rw [Iter.toList_eq_match_step, hs], rfl⟩
  | case2 it yield it' h hs ih =>
    have : it.toList = it'.toList := by rw [Iter.toList_eq_match_step, hs]
    rw [this]
    grind
  | case3 it yield h hs =>
    right
    exact ⟨by rw [Iter.toList_eq_match_step, hs], rfl⟩

end NextToken

section SeqLeft
variable {ε ι α β : Type} [Iterator ι Id Char]

/-- `p <* q` runs `p` and then `q`, and returns the result of `p`. -/
theorem seqLeft_run (p : Parser ε ι Char α) (q : Parser ε ι Char β)
    (it : Iter (α := ι) Char) :
    Parser.run (p <* q) it = match p.run it with
      | .error e => .error e
      | .ok rest h x => match q.run rest with
        | .error e => .error e
        | .ok rest' h' _ => .ok rest' (h'.trans h) x := by
  simp only [Parser.run, SeqLeft.seqLeft, bind, pure]
  cases p it with
  | error e => rfl
  | ok rest h x =>
    dsimp only
    cases q rest with
    | error e => rfl
    | ok rest' h' y => cases h <;> cases h' <;> rfl

end SeqLeft

section Basic
variable {ε ι : Type} [Iterator ι Id Char] [Iterators.Finite ι Id] [Error ε ι Char]

/-- `char c` succeeds exactly when the next character is `c`. -/
theorem char_run (c : Char) (it : Iter (α := ι) Char) :
    (∃ rest h, it.toList = c :: rest.toList ∧
      Parser.run (ε := ε) (char c) it = .ok rest (.moved h) c) ∨
    ((∀ cs, it.toList ≠ c :: cs) ∧ ∃ e, Parser.run (ε := ε) (char c) it = .error e) := by
  simp only [Parser.run, char, withErrorMessage, token, tokenFilter, tokenMap, pure, bind]
  rcases nextToken_eq it (β := Result ε it Char) _ _ with ⟨rest, h, d, h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₂, h₁]
    by_cases hd : d = c
    · subst hd
      left
      exact ⟨rest, h, rfl, by simp⟩
    · right
      simp only [beq_iff_eq, hd]
      exact ⟨by simp [hd], _, rfl⟩
  · rw [h₂, h₁]
    right
    exact ⟨by simp, _, rfl⟩

/-- `endOfInput` succeeds exactly when there are no characters left. -/
theorem endOfInput_run (it : Iter (α := ι) Char) :
    (it.toList = [] ∧ Parser.run (ε := ε) endOfInput it = .ok it (.refl it) ⟨⟩) ∨
    (it.toList ≠ [] ∧ ∃ e, Parser.run (ε := ε) endOfInput it = .error e) := by
  simp only [Parser.run, endOfInput, pure]
  rcases nextToken_eq it (β := Result ε it Unit) _ _ with ⟨rest, h, c, h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₂, h₁]
    right
    exact ⟨by simp, _, rfl⟩
  · rw [h₂, h₁]
    left
    exact ⟨rfl, rfl⟩

end Basic

/-! ## Step 2: trees -/

section Correctness
variable {ε ι : Type} [Iterator ι Id Char] [Iterators.Finite ι Id] [Error ε ι Char]

/-- If `tree` returns `t`, then the characters it consumed are those of `t`. -/
public theorem tree_sound (it : Iter (α := ι) Char) {rest h t}
    (H : Parser.run (ε := ε) tree it = .ok rest h t) :
    it.toList = t.toList ++ rest.toList := by
  rw [Parser.run, tree] at H
  rcases char_run (ε := ε) '(' it with ⟨it₁, h₁, e₁, p₁⟩ | ⟨_, _, p₁⟩
  · simp only [p₁] at H
    split at H
    · cases H
    · rename_i it₂ h₂ left p₂
      have e₂ := tree_sound it₁ p₂
      rcases char_run (ε := ε) ')' it₂ with ⟨it₃, h₃, e₃, p₃⟩ | ⟨_, _, p₃⟩
      · simp only [p₃] at H
        have h₃ := ((Progress.moved h₃).trans h₂).advanced_of_trans h₁
        split at H
        · cases H
        · rename_i p₄
          have e₄ := tree_sound it₃ p₄
          cases H
          simp [Tree.toList, e₁, e₂, e₃, e₄]
      · simp only [p₃] at H
        cases H
  · simp only [p₁] at H
    cases H
    simp [Tree.toList]
termination_by it.finitelyManySteps
decreasing_by all_goals assumption

/--
If the characters of `t` are next in the input, then `tree` returns `t` and consumes only these.
They must not be followed by an opening bracket, since then `tree` would continue.
-/
public theorem tree_complete (t : Tree) (cs : List Char) (hcs : ∀ ds, cs ≠ '(' :: ds)
    (it : Iter (α := ι) Char) (H : it.toList = t.toList ++ cs) :
    ∃ rest h, Parser.run (ε := ε) tree it = .ok rest h t ∧ rest.toList = cs := by
  induction t generalizing cs it with
  | nil =>
    rw [Parser.run, tree]
    rcases char_run (ε := ε) '(' it with ⟨it₁, h₁, e₁, p₁⟩ | ⟨_, _, p₁⟩
    · exact absurd (H.symm.trans e₁) (hcs _)
    · simp only [p₁]
      exact ⟨it, _, rfl, H⟩
  | node left right ihl ihr =>
    rw [Parser.run, tree]
    rcases char_run (ε := ε) '(' it with ⟨it₁, h₁, e₁, p₁⟩ | ⟨h, _⟩
    · simp [Tree.toList, e₁] at H
      obtain ⟨it₂, h₂, p₂, e₂⟩ := ihl _ (by simp) it₁ H
      rcases char_run (ε := ε) ')' it₂ with ⟨it₃, h₃, e₃, p₃⟩ | ⟨h, _⟩
      · simp [e₃] at e₂
        obtain ⟨it₄, h₄, p₄, e₄⟩ := ihr cs hcs it₃ e₂
        rw [Parser.run] at p₂ p₄
        simp only [p₁, p₂, p₃, p₄]
        exact ⟨_, _, rfl, e₄⟩
      · exact absurd e₂ (h _)
    · simp [Tree.toList] at H
      exact absurd H (h _)

end Correctness

/-! ## Step 3: strings -/

/-- An iterator at position `pos` has the characters after `pos`. -/
theorem toList_of_splits {s : String.Slice} {pos : s.Pos} {t₁ t₂ : String} (h : pos.Splits t₁ t₂) :
    (⟨⟨s, pos⟩⟩ : Iter (α := CharIterator) Char).toList = t₂.toList := by
  generalize hl : t₂.toList = l
  induction l generalizing pos t₁ t₂ with
  | nil =>
    have hp : pos = s.endPos := h.eq_endPos_iff.2 (by simpa using hl)
    have : (⟨⟨s, pos⟩⟩ : Iter (α := CharIterator) Char).step.val = .done := by
      simp [Iter.step, IterM.step, Iterator.step, hp]
    rw [Iter.toList_eq_match_step, this]
  | cons c l ih =>
    have hp : pos ≠ s.endPos := fun hp => by simp [h.eq_endPos_iff.1 hp] at hl
    obtain ⟨t, rfl⟩ := h.exists_eq_singleton_append hp
    have : (⟨⟨s, pos⟩⟩ : Iter (α := CharIterator) Char).step.val =
        .yield ⟨⟨s, pos.next hp⟩⟩ (pos.get hp) := by
      simp [Iter.step, IterM.step, Iterator.step, hp, IterM.toIter]
    simp at hl
    rw [Iter.toList_eq_match_step, this]
    simp only [ih h.next hl.2, hl.1]

/-- The iterator for a string has the characters of the string. -/
theorem toList_ofSlice (s : String) : (CharIterator.ofSlice s.toSlice).toList = s.toList :=
  (toList_of_splits (String.Slice.splits_startPos s.toSlice)).trans (by simp)

/-- Parsing `s` returns the tree `t` exactly when `s` is the string for `t`. -/
public theorem parse_eq_ok_iff (s : String) (t : Tree) : parse s = .ok t ↔ s = t.toString := by
  have hs : s = t.toString ↔ (CharIterator.ofSlice s.toSlice).toList = t.toList := by
    rw [toList_ofSlice, Tree.toString, ← String.toList_inj, String.toList_ofList]
  rw [hs]
  simp only [parse, Parser.parseString, Parser.parseSlice, Parser.parse, seqLeft_run]
  generalize CharIterator.ofSlice s.toSlice = it
  constructor
  · intro H
    cases p : Parser.run (ε := Error.Basic CharIterator) tree it with
    | error e => simp [p] at H
    | ok rest h u =>
      rcases endOfInput_run (ε := Error.Basic CharIterator) rest with ⟨e, q⟩ | ⟨_, _, q⟩
      · simp only [p, q, Except.ok.injEq] at H
        simpa [e, H] using tree_sound it p
      · simp [p, q] at H
  · intro H
    obtain ⟨rest, h, p, e⟩ :=
      tree_complete (ε := Error.Basic CharIterator) t [] (by simp) it (by simpa using H)
    rcases endOfInput_run (ε := Error.Basic CharIterator) rest with ⟨_, q⟩ | ⟨h, _⟩
    · simp only [p, q]
    · exact absurd e h

/-- The string for a tree determines the tree. -/
public theorem Tree.toString_injective {t u : Tree} (h : t.toString = u.toString) : t = u := by
  have ht := (parse_eq_ok_iff t.toString t).2 rfl
  have hu := (parse_eq_ok_iff t.toString u).2 h
  exact Except.ok.inj (ht.symm.trans hu)

/-! ## Balanced strings -/

/-- The characters of a tree don't change whether brackets are balanced. -/
theorem isBalanced_append (t : Tree) (depth : Nat) (cs : List Char) :
    isBalanced depth (t.toList ++ cs) = isBalanced depth cs := by
  induction t generalizing depth cs with
  | nil => rfl
  | node left right ihl ihr => simp [Tree.toList, isBalanced, ihl, ihr]

/-- Balanced brackets start with a tree, which ends before the first unmatched closing bracket. -/
theorem exists_tree_of_isBalanced (depth : Nat) (cs : List Char) (h : isBalanced depth cs) :
    ∃ t ds, cs = Tree.toList t ++ ds ∧ isBalanced depth ds ∧
      ((depth = 0 ∧ ds = []) ∨ ∃ es, ds = ')' :: es) := by
  match cs with
  | [] => exact ⟨.nil, [], rfl, h, .inl ⟨by simpa [isBalanced] using h, rfl⟩⟩
  | c :: cs =>
    by_cases hc : c = '('
    · subst hc
      have h : isBalanced (depth + 1) cs := by simpa [isBalanced] using h
      obtain ⟨left, _, e₁, h₁, ⟨h₀, _⟩ | ⟨es, rfl⟩⟩ := exists_tree_of_isBalanced _ cs h
      · cases h₀
      · have h₁ : isBalanced depth es := by simpa [isBalanced] using h₁
        have : es.length < cs.length + 1 := by simp [e₁]; lia
        obtain ⟨right, fs, e₂, h₂, h₃⟩ := exists_tree_of_isBalanced _ es h₁
        exact ⟨.node left right, fs, by simp [Tree.toList, e₁, e₂], h₂, h₃⟩
    · by_cases hc' : c = ')'
      · exact ⟨.nil, c :: cs, rfl, h, .inr ⟨cs, by rw [hc']⟩⟩
      · simp [isBalanced, hc, hc'] at h
termination_by cs.length

/-- Brackets are balanced exactly when they are the string for a tree. -/
public theorem isBalanced_iff (s : String) :
    isBalanced 0 s.toList ↔ ∃ t : Tree, s = t.toString := by
  constructor
  · intro h
    obtain ⟨t, _, e, h', ⟨_, rfl⟩ | ⟨es, rfl⟩⟩ := exists_tree_of_isBalanced 0 _ h
    · exact ⟨t, by rw [Tree.toString, ← String.toList_inj, String.toList_ofList]; simpa using e⟩
    · simp [isBalanced] at h'
  · rintro ⟨t, rfl⟩
    simpa [Tree.toString, isBalanced] using isBalanced_append t 0 []

/-- Parsing succeeds exactly when the brackets are balanced. -/
public theorem parse_succeeds_iff (s : String) :
    (∃ t, parse s = .ok t) ↔ isBalanced 0 s.toList := by
  simp only [parse_eq_ok_iff, isBalanced_iff]

end Catalan
