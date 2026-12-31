/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Function.Basic
public import Std.Sat.CNF

/-!
# Clauses and satisfiability

A literal is a variable together with a truth value, as in Lean's own `Std.Sat.Literal`. A clause is
a finite set of literals, read as their disjunction. A set of clauses is read as their conjunction.

Programs need an order in which to look at clauses, so the solver works with `CNF`, lists of lists
of literals. `ofLists` forgets the order, and all theorems are stated for sets of clauses.

* `Satisfiable`, `Entails`: the semantic notions.
* `restrict`: the clauses that remain once a literal is taken to be true, and how its models relate
  to those of the whole set.
* `entails_iff`: entailment as unsatisfiability.
* `sat_iff_models`: agreement with the semantics of `Std.Sat.CNF` in Lean's standard library.

## References

* U. Schöning, *Logic for Computer Scientists*, Birkhäuser (1989)
* A. Biere, M. Heule, H. van Maaren and T. Walsh (eds.), *Handbook of Satisfiability*, IOS Press
  (2009)
-/

@[expose] public section

namespace Satisfiability

open Std.Sat (Literal)

universe u

variable {α : Type u}

/-- A clause is a finite set of literals, read as a disjunction. -/
abbrev Clause (α : Type u) := Finset (Literal α)

/-- The literal `l` is true under the valuation `v`. -/
def HoldsLiteral (v : α → Bool) (l : Literal α) : Prop :=
  v l.1 = l.2

/-- A clause is true if one of its literals is. -/
def HoldsClause (v : α → Bool) (C : Clause α) : Prop :=
  ∃ l ∈ C, HoldsLiteral v l

/-- A valuation is a model of a set of clauses if all of them are true. -/
def Models (v : α → Bool) (S : Set (Clause α)) : Prop :=
  ∀ C ∈ S, HoldsClause v C

/-- A set of clauses is satisfiable if it has a model. -/
def Satisfiable (S : Set (Clause α)) : Prop :=
  ∃ v, Models v S

/-- `S` entails `C` if `C` is true in every model of `S`. -/
def Entails (S : Set (Clause α)) (C : Clause α) : Prop :=
  ∀ v, Models v S → HoldsClause v C

instance (v : α → Bool) : DecidablePred (HoldsLiteral v) := fun l =>
  inferInstanceAs (Decidable (v l.1 = l.2))

instance (v : α → Bool) : DecidablePred (HoldsClause v) := fun C =>
  inferInstanceAs (Decidable (∃ l ∈ C, HoldsLiteral v l))

@[simp]
theorem negate_negate (l : Literal α) : l.negate.negate = l := by
  simp [Literal.negate]

theorem negate_ne (l : Literal α) : l.negate ≠ l := fun h => by
  simpa [Literal.negate] using congrArg Prod.snd h

theorem negate_inj {l k : Literal α} : l.negate = k.negate ↔ l = k :=
  ⟨fun h => by simpa using congrArg Literal.negate h, fun h => h ▸ rfl⟩

@[simp]
theorem holdsLiteral_negate {v : α → Bool} {l : Literal α} :
    HoldsLiteral v l.negate ↔ ¬ HoldsLiteral v l := by
  simp only [HoldsLiteral, Literal.negate]
  cases v l.1 <;> cases l.2 <;> decide

/-- Two literals with the same variable are equal or opposite. -/
theorem eq_or_eq_negate {l k : Literal α} (h : l.1 = k.1) : l = k ∨ l = k.negate := by
  obtain ⟨x, a⟩ := l
  obtain ⟨y, b⟩ := k
  obtain rfl : x = y := h
  cases a <;> cases b <;> simp [Literal.negate]

theorem not_holdsClause_empty (v : α → Bool) : ¬ HoldsClause v (∅ : Clause α) := by
  simp [HoldsClause]

@[simp]
theorem holdsClause_singleton {v : α → Bool} {l : Literal α} :
    HoldsClause v {l} ↔ HoldsLiteral v l := by
  simp [HoldsClause]

theorem HoldsClause.mono {v : α → Bool} {C D : Clause α} (h : HoldsClause v C) (hCD : C ⊆ D) :
    HoldsClause v D :=
  let ⟨l, hl, hv⟩ := h; ⟨l, hCD hl, hv⟩

theorem Models.mono {v : α → Bool} {S T : Set (Clause α)} (h : Models v T) (hST : S ⊆ T) :
    Models v S :=
  fun C hC => h C (hST hC)

/-- A subset of a satisfiable set is satisfiable. -/
theorem Satisfiable.mono {S T : Set (Clause α)} (h : Satisfiable T) (hST : S ⊆ T) :
    Satisfiable S :=
  let ⟨v, hv⟩ := h; ⟨v, hv.mono hST⟩

/-- A set that contains the empty clause is not satisfiable. -/
theorem not_satisfiable_of_empty_mem {S : Set (Clause α)} (h : ∅ ∈ S) : ¬ Satisfiable S :=
  fun ⟨v, hv⟩ => not_holdsClause_empty v (hv ∅ h)

/-- `S` is unsatisfiable iff it entails the empty clause. -/
theorem entails_empty_iff {S : Set (Clause α)} : Entails S ∅ ↔ ¬ Satisfiable S :=
  ⟨fun h ⟨v, hv⟩ => not_holdsClause_empty v (h v hv), fun h v hv => absurd ⟨v, hv⟩ h⟩

/-- `S` entails `C` iff `S` together with the opposites of the literals of `C` is unsatisfiable. -/
theorem entails_iff {S : Set (Clause α)} {C : Clause α} :
    Entails S C ↔ ¬ Satisfiable (S ∪ {D | ∃ l ∈ C, D = {l.negate}}) := by
  constructor
  · rintro h ⟨v, hv⟩
    obtain ⟨l, hl, hvl⟩ := h v (hv.mono Set.subset_union_left)
    have := hv {l.negate} (.inr ⟨l, hl, rfl⟩)
    rw [holdsClause_singleton, holdsLiteral_negate] at this
    exact this hvl
  · intro h v hv
    by_contra hC
    refine h ⟨v, ?_⟩
    rintro D (hD | ⟨l, hl, rfl⟩)
    · exact hv D hD
    · rw [holdsClause_singleton, holdsLiteral_negate]
      exact fun hvl => hC ⟨l, hl, hvl⟩

/-! ### Taking a literal to be true -/

section

variable [DecidableEq α]

/-- What remains of `S` once `l` is taken to be true: clauses with `l` are dropped, and the opposite
literal is removed from the others. -/
def restrict (l : Literal α) (S : Set (Clause α)) : Set (Clause α) :=
  {D | ∃ C ∈ S, l ∉ C ∧ D = C.erase l.negate}

/-- If `l` is true in a model of `S`, then it is a model of `restrict l S`. -/
theorem Models.restrict {v : α → Bool} {S : Set (Clause α)} {l : Literal α} (h : Models v S)
    (hl : HoldsLiteral v l) : Models v (restrict l S) := by
  rintro _ ⟨C, hC, -, rfl⟩
  obtain ⟨k, hk, hvk⟩ := h C hC
  refine ⟨k, Finset.mem_erase.mpr ⟨?_, hk⟩, hvk⟩
  rintro rfl
  exact holdsLiteral_negate.mp hvk hl

theorem holdsLiteral_update_self (v : α → Bool) (l : Literal α) :
    HoldsLiteral (Function.update v l.1 l.2) l := by
  simp [HoldsLiteral]

theorem holdsLiteral_update_of_ne {v : α → Bool} {l k : Literal α} (h : k.1 ≠ l.1) :
    HoldsLiteral (Function.update v l.1 l.2) k ↔ HoldsLiteral v k := by
  simp [HoldsLiteral, Function.update_of_ne h]

/-- A model of `restrict l S` becomes a model of `S` when `l` is made true. -/
theorem Models.update {v : α → Bool} {S : Set (Clause α)} {l : Literal α}
    (h : Models v (Satisfiability.restrict l S)) :
    Models (Function.update v l.1 l.2) S := by
  intro C hC
  by_cases hl : l ∈ C
  · exact ⟨l, hl, holdsLiteral_update_self v l⟩
  · obtain ⟨k, hk, hvk⟩ := h _ ⟨C, hC, hl, rfl⟩
    rw [Finset.mem_erase] at hk
    refine ⟨k, hk.2, (holdsLiteral_update_of_ne fun he => ?_).mpr hvk⟩
    rcases eq_or_eq_negate he with rfl | rfl
    · exact hl hk.2
    · exact hk.1 rfl

/-- The splitting rule: `S` is satisfiable iff one of the two restrictions is. -/
theorem satisfiable_iff_restrict (l : Literal α) {S : Set (Clause α)} :
    Satisfiable S ↔ Satisfiable (restrict l S) ∨ Satisfiable (restrict l.negate S) := by
  constructor
  · rintro ⟨v, hv⟩
    by_cases hl : HoldsLiteral v l
    · exact .inl ⟨v, hv.restrict hl⟩
    · exact .inr ⟨v, hv.restrict (holdsLiteral_negate.mpr hl)⟩
  · rintro (⟨v, hv⟩ | ⟨v, hv⟩) <;> exact ⟨_, hv.update⟩

end

/-! ### Lists of clauses -/

/-- The input format of the solver: a list of clauses, each a list of literals. -/
abbrev CNF (α : Type u) := List (List (Literal α))

section

variable [DecidableEq α]

/-- The set of clauses given by a list of lists. -/
def ofLists (F : CNF α) : Finset (Clause α) :=
  (F.map List.toFinset).toFinset

theorem mem_ofLists {F : CNF α} {C : Clause α} : C ∈ ofLists F ↔ ∃ D ∈ F, D.toFinset = C := by
  simp [ofLists]

theorem models_ofLists {v : α → Bool} {F : CNF α} :
    Models v ↑(ofLists F) ↔ ∀ C ∈ F, ∃ l ∈ C, HoldsLiteral v l := by
  simp [Models, mem_ofLists, HoldsClause]

/-- Evaluate a list of clauses under a valuation. -/
def eval (v : α → Bool) (F : CNF α) : Bool :=
  F.all fun C => C.any fun l => v l.1 == l.2

omit [DecidableEq α] in
theorem eval_eq_true {v : α → Bool} {F : CNF α} :
    eval v F = true ↔ ∀ C ∈ F, ∃ l ∈ C, HoldsLiteral v l := by
  simp [eval, HoldsLiteral]

/-- The evaluator is correct. -/
theorem eval_iff_models {v : α → Bool} {F : CNF α} :
    eval v F = true ↔ Models v ↑(ofLists F) := by
  rw [eval_eq_true, models_ofLists]

theorem ofLists_subset {F G : CNF α} (h : F ⊆ G) : ofLists F ⊆ ofLists G := fun C hC => by
  rw [mem_ofLists] at hC ⊢
  obtain ⟨D, hD, rfl⟩ := hC
  exact ⟨D, h hD, rfl⟩

/-- The lists of literals of a formula in the format of Lean's standard library. -/
def ofStd (F : Std.Sat.CNF α) : CNF α :=
  F.clauses.toList.map Std.Sat.CNF.Clause.literals

/-- Satisfaction agrees with that of `Std.Sat.CNF`. -/
theorem sat_iff_models {v : α → Bool} {F : Std.Sat.CNF α} :
    F.Sat v ↔ Models v ↑(ofLists (ofStd F)) := by
  rw [models_ofLists, Std.Sat.CNF.sat_iff_all_mem_sat]
  simp only [Std.Sat.CNF.Clause.sat_iff_exists_mem_eq, ofStd, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, Array.mem_toList_iff,
    Std.Sat.CNF.Internal.mem_iff, HoldsLiteral, Std.Sat.CNF.Clause.mem_literals_iff]

/-- Unsatisfiability agrees with that of `Std.Sat.CNF`. -/
theorem unsat_iff_not_satisfiable {F : Std.Sat.CNF α} :
    F.Unsat ↔ ¬ Satisfiable (ofLists (ofStd F) : Set (Clause α)) := by
  simp [Std.Sat.CNF.unsat_iff_not_sat, sat_iff_models, Satisfiable]

end

end Satisfiability
