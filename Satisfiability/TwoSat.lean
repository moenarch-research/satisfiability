/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Logic.Relation
public import Satisfiability.Resolution

/-!
# Clauses with at most two literals

A clause `a ∨ b` says that `¬a` implies `b` and that `¬b` implies `a`. The implication graph of a
set of such clauses has the literals as vertices and these implications as edges.

`not_satisfiable_iff_cycle` is the theorem of Aspvall, Plass and Tarjan: a set of nonempty clauses
with at most two literals is unsatisfiable iff some variable `x` is on a cycle through `x` and `¬x`.
The set may be infinite. The proof reads off the paths from a refutation by resolution.

## References

* M. R. Krom, *The decision problem for a class of first-order formulas in which all disjunctions
  are binary*, Zeitschrift für mathematische Logik und Grundlagen der Mathematik 13 (1967)
* B. Aspvall, M. F. Plass and R. E. Tarjan, *A linear-time algorithm for testing the truth of
  certain quantified Boolean formulas*, Information Processing Letters 8 (1979)
-/

@[expose] public section

namespace Satisfiability

open Relation (ReflTransGen)

universe u

variable {α : Type u} [DecidableEq α] {S : Set (Clause α)} {a b : Literal α} {C : Clause α}

/-- An edge of the implication graph: the clause `¬a ∨ b` is in `S`. A clause with a single literal
`b` is the clause `b ∨ b`, and gives the edge from `¬b` to `b`. -/
def Edge (S : Set (Clause α)) (a b : Literal α) : Prop :=
  ({a.negate, b} : Clause α) ∈ S

/-- A path in the implication graph. -/
abbrev Path (S : Set (Clause α)) : Literal α → Literal α → Prop :=
  ReflTransGen (Edge S)

/-- Some variable is on a cycle together with its negation. -/
def HasCycle (S : Set (Clause α)) : Prop :=
  ∃ x, Path S (x, true) (x, false) ∧ Path S (x, false) (x, true)

/-- An edge from `a` to `b` gives one from `¬b` to `¬a`. -/
theorem Edge.contrapose (h : Edge S a b) : Edge S b.negate a.negate := by
  rwa [Edge, negate_negate, Finset.pair_comm]

/-- Along a path, truth is passed on. -/
theorem holdsLiteral_of_path {v : α → Bool} (hv : Models v S) (h : Path S a b)
    (ha : HoldsLiteral v a) : HoldsLiteral v b := by
  induction h with
  | refl => exact ha
  | tail _ hbc ih =>
    obtain ⟨l, hl, hvl⟩ := hv _ hbc
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact absurd ih (holdsLiteral_negate.mp hvl)
    · exact Finset.mem_singleton.mp hl ▸ hvl

/-- A cycle through a variable and its negation excludes every model. -/
theorem not_satisfiable_of_hasCycle (h : HasCycle S) : ¬ Satisfiable S := by
  rintro ⟨v, hv⟩
  obtain ⟨x, h₁, h₂⟩ := h
  cases hx : v x with
  | true => simpa [HoldsLiteral, hx] using holdsLiteral_of_path hv h₁ hx
  | false => simpa [HoldsLiteral, hx] using holdsLiteral_of_path hv h₂ hx

/-- Paths from a literal to its opposite and back, whatever its sign, are a cycle. -/
theorem hasCycle_of_paths (h₁ : Path S a.negate a) (h₂ : Path S a a.negate) : HasCycle S := by
  obtain ⟨x, b⟩ := a
  cases b
  · exact ⟨x, h₁, h₂⟩
  · exact ⟨x, h₂, h₁⟩

/-- A clause derived from clauses with at most two literals is some `a ∨ b` with paths from `¬a` to
`b` and from `¬b` to `a`, unless there is a cycle. -/
theorem Derivable.paths (hne : ∅ ∉ S) (hS : ∀ C ∈ S, C.card ≤ 2) (h : Derivable S C) :
    HasCycle S ∨ ∃ a b, C = {a, b} ∧ Path S a.negate b ∧ Path S b.negate a := by
  induction h with
  | @ax C h =>
    have key : ∀ a b, C = {a, b} → Path S a.negate b ∧ Path S b.negate a := by
      rintro a b rfl
      have he : Edge S a.negate b := by rwa [Edge, negate_negate]
      exact ⟨.single he, .single (by simpa using he.contrapose)⟩
    have h₀ : C.card ≠ 0 := fun h' => hne (Finset.card_eq_zero.mp h' ▸ h)
    have h₂ := hS C h
    rcases (by omega : C.card = 1 ∨ C.card = 2) with h₁ | h₁
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h₁
      exact .inr ⟨a, a, by simpa using ha, key a a (by simpa using ha)⟩
    · obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.mp h₁
      exact .inr ⟨a, b, hab, key a b hab⟩
  | @resolve C D l h₁ h₂ hC hD ih₁ ih₂ =>
    clear hC hD
    rcases ih₁ with h | ⟨a, b, rfl, hab, hba⟩
    · exact .inl h
    rcases ih₂ with h | ⟨c, d, rfl, hcd, hdc⟩
    · exact .inl h
    -- Name the literals so that the resolution is on `a` and `c = ¬a`.
    wlog hal : l = a generalizing a b
    · have hbl : l = b := by simpa [hal] using h₁
      have := this b a (by rwa [Finset.pair_comm]) hba hab hbl
      rwa [Finset.pair_comm b a] at this
    wlog hcl : l.negate = c generalizing c d
    · have hdl : l.negate = d := by simpa [hcl] using h₂
      have := this d c (by rwa [Finset.pair_comm]) hdc hcd hdl
      rwa [Finset.pair_comm d c] at this
    subst hal hcl
    rw [negate_negate] at hcd
    by_cases hb : b = l
    · subst hb
      by_cases hd : d = b.negate
      · subst hd
        exact .inl (hasCycle_of_paths hab hcd)
      · refine .inr ⟨d, d, ?_, ?_, ?_⟩
        · simp [resolvent, Finset.erase_insert_eq_erase, Ne.symm hd]
        · exact hdc.trans (hab.trans hcd)
        · exact hdc.trans (hab.trans hcd)
    · by_cases hd : d = l.negate
      · subst hd
        refine .inr ⟨b, b, ?_, ?_, ?_⟩
        · simp [resolvent, Finset.erase_insert_eq_erase, Ne.symm hb]
        · exact hba.trans (hcd.trans hab)
        · exact hba.trans (hcd.trans hab)
      · refine .inr ⟨b, d, ?_, hba.trans hcd, hdc.trans hab⟩
        simp [resolvent, Finset.erase_insert_eq_erase, Ne.symm hb, Ne.symm hd]

/-- **The theorem of Aspvall, Plass and Tarjan**: a set of nonempty clauses with at most two
literals is unsatisfiable iff the implication graph has a cycle through a variable and its
negation. -/
theorem not_satisfiable_iff_cycle (hne : ∅ ∉ S) (hS : ∀ C ∈ S, C.card ≤ 2) :
    ¬ Satisfiable S ↔ HasCycle S := by
  refine ⟨fun h => ?_, not_satisfiable_of_hasCycle⟩
  rcases (not_satisfiable_iff_derivable.mp h).paths hne hS with h | ⟨a, b, h, -⟩
  · exact h
  · exact absurd (h ▸ Finset.insert_nonempty a {b}) Finset.not_nonempty_empty

end Satisfiability
