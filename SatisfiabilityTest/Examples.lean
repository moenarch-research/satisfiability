/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import Satisfiability
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Powerset

/-! Worked examples. Lines that start with `#guard` are evaluated by Lean's interpreter and are not
kernel-checked proofs. Everything else is checked by the kernel. -/

namespace SatisfiabilityTest

open Satisfiability

/-- The positive literal of `x`. -/
abbrev pos {α : Type} (x : α) : Std.Sat.Literal α := (x, true)
/-- The negative literal of `x`. -/
abbrev neg {α : Type} (x : α) : Std.Sat.Literal α := (x, false)

/-! ### The solver -/

/-- `(x ∨ y) ∧ (¬x ∨ z) ∧ (¬y ∨ z) ∧ ¬z` with `x, y, z` as 0, 1, 2 is unsatisfiable. -/
def dilemma : CNF ℕ := [[pos 0, pos 1], [neg 0, pos 2], [neg 1, pos 2], [neg 2]]

example : ¬ Satisfiable (ofLists dilemma : Set (Clause ℕ)) := by decide +kernel

/-- Without the last clause it has a model, and the solver returns one. The literal `z` is found
because `¬z` does not occur. -/
example : dpll (dilemma.take 3) = some [pos 2, pos 0] := by decide +kernel

/-- The model that the solver describes. -/
example : Models (valuation [pos 2, pos 0]) (ofLists (dilemma.take 3) : Set (Clause ℕ)) :=
  models_of_dpll_eq_some (by decide +kernel)

/-- Entailment by the solver: `x ∨ y` and `¬x ∨ z` entail `y ∨ z`, but not `z`. -/
example : Entails ↑(ofLists [[pos 0, pos 1], [neg 0, pos 2]]) [pos 1, pos 2].toFinset ∧
    ¬ Entails ↑(ofLists [[pos 0, pos 1], [neg 0, pos 2]]) [pos 2].toFinset := by decide +kernel

/-- Unit propagation alone refutes `dilemma`. -/
example : (unitPropagation dilemma).1 = [neg 2, neg 0, pos 1] ∧
    [] ∈ (unitPropagation dilemma).2 := by decide +kernel

/-! ### Pigeons -/

/-- Three pigeons do not fit into two holes. The solver finds this out by itself. -/
example : ¬ Satisfiable (ofLists (pigeonhole 3 2) : Set (Clause (Fin 3 × Fin 2))) := by
  decide +kernel

/-- Three pigeons fit into three holes. -/
example : Satisfiable (ofLists (pigeonhole 3 3) : Set (Clause (Fin 3 × Fin 3))) := by
  decide +kernel

/-- `pigeonhole m n` has a clause for each pigeon, and one for each hole and each pair of pigeons.
-/
example : (pigeonhole 3 2).length = 3 + 2 * 3 ∧ (pigeonhole 2 3).length = 2 + 3 * 1 := by
  decide +kernel

/-- The first number counts the pigeons: one pigeon without holes is impossible, one hole without
pigeons is not. -/
example : dpll (pigeonhole 1 0) = none ∧ dpll (pigeonhole 0 1) = some [] := by decide +kernel

#guard (dpll (pigeonhole 4 3)).isNone
#guard (dpll (pigeonhole 5 4)).isNone
#guard (dpll (pigeonhole 5 5)).isSome

/-! ### Colouring graphs -/

/-- The clauses that say that a graph with `n` vertices has a colouring with `k` colours. -/
def colouring (n k : ℕ) (edges : List (Fin n × Fin n)) : CNF (Fin n × Fin k) :=
  (List.finRange n).map (fun x => (List.finRange k).map fun c => pos (x, c)) ++
    edges.flatMap fun e => (List.finRange k).map fun c => [neg (e.1, c), neg (e.2, c)]

/-- A cycle of five vertices needs three colours. -/
def pentagon : List (Fin 5 × Fin 5) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]

example : ¬ Satisfiable (ofLists (colouring 5 2 pentagon) : Set (Clause (Fin 5 × Fin 2))) := by
  decide +kernel

example : Satisfiable (ofLists (colouring 5 3 pentagon) : Set (Clause (Fin 5 × Fin 3))) := by
  decide +kernel

/-! ### Resolution -/

/-- A refutation by hand of `x ∨ y`, `¬x ∨ y`, `¬y`. -/
example : Derivable {{pos 0, pos 1}, {neg 0, pos 1}, {neg 1}} (∅ : Clause ℕ) := by
  have h₁ : Derivable {{pos 0, pos 1}, {neg 0, pos 1}, {neg 1}} ({pos 1} : Clause ℕ) :=
    .resolve (C := {pos 0, pos 1}) (D := {neg 0, pos 1}) (pos 0) (by decide) (by decide)
      (.ax (by simp)) (.ax (by simp))
  exact .resolve (C := {pos 1}) (D := {neg 1}) (pos 1) (by decide) (by decide) h₁ (.ax (by simp))

/-- Resolution does not derive every consequence: `x` entails `x ∨ y`, but only `x` can be derived.
This is why the completeness theorem speaks of a subset of the clause. -/
example : Entails {{pos 0}} ({pos 0, pos 1} : Clause ℕ) ∧
    ¬ Derivable {{pos 0}} ({pos 0, pos 1} : Clause ℕ) := by
  constructor
  · intro v hv
    exact (hv _ rfl).mono (by simp)
  · intro h
    have : ∀ C, Derivable {{pos 0}} C → C = ({pos 0} : Clause ℕ) := by
      intro C hC
      induction hC with
      | ax h => exact h
      | resolve l h₁ h₂ _ _ ih₁ ih₂ =>
        subst ih₁ ih₂
        simp only [Finset.mem_singleton] at h₁ h₂
        exact absurd (h₂.trans h₁.symm) (negate_ne l)
    exact absurd (this _ h) (by decide)

/-! ### Unsatisfiable cores -/

/-- The constraints `x`, `¬x`, `¬x ∨ y` and `¬y`. -/
def constraints : Fin 4 → List (Std.Sat.Literal (Fin 2)) :=
  ![[pos 0], [neg 0], [neg 0, pos 1], [neg 1]]

/-- The constraints with numbers in `s` can be satisfied together. -/
def Jointly (s : Finset (Fin 4)) : Prop :=
  ∃ v : Fin 2 → Bool, ∀ i ∈ s, eval v [constraints i] = true

instance : DecidablePred Jointly := fun s =>
  inferInstanceAs (Decidable (∃ v : Fin 2 → Bool, ∀ i ∈ s, eval v [constraints i] = true))

theorem jointly_anti ⦃s t : Finset (Fin 4)⦄ (h : s ⊆ t) : Jointly t → Jointly s :=
  fun ⟨v, hv⟩ => ⟨v, fun i hi => hv i (h hi)⟩

/-- There are two minimal unsatisfiable subsets. -/
theorem isMUS_constraints (M : Finset (Fin 4)) :
    IsMUS Jointly Finset.univ M ↔ M = {0, 1} ∨ M = {0, 2, 3} := by
  unfold IsMUS Minimal
  revert M
  decide +kernel

/-- There are three minimal correction sets. -/
theorem isMCS_constraints (C : Finset (Fin 4)) :
    IsMCS Jointly Finset.univ C ↔ C = {0} ∨ C = {1, 2} ∨ C = {1, 3} := by
  unfold IsMCS Minimal
  revert C
  decide +kernel

/-- The maximal satisfiable subsets are the complements of the minimal correction sets. -/
theorem isMSS_constraints (M : Finset (Fin 4)) :
    IsMSS Jointly Finset.univ M ↔ M = {1, 2, 3} ∨ M = {0, 3} ∨ M = {0, 2} := by
  unfold IsMSS Maximal
  revert M
  decide +kernel

/-- The duality on this example, by the theorem and by hand: `{0, 1}` meets `{0}`, `{1, 2}` and
`{1, 3}`, and no proper subset does. -/
example : IsMinimalHittingSet {C | IsMCS Jointly Finset.univ C} {0, 1} :=
  (isMUS_iff_isMinimalHittingSet jointly_anti).mp ((isMUS_constraints _).mpr (.inl rfl))

example : (∀ C ∈ [{0}, {1, 2}, ({1, 3} : Finset (Fin 4))], ∃ x ∈ C, x ∈ ({0, 1} : Finset (Fin 4))) ∧
    ∀ H ∈ [∅, {0}, ({1} : Finset (Fin 4))],
      ¬ ∀ C ∈ [{0}, {1, 2}, ({1, 3} : Finset (Fin 4))], ∃ x ∈ C, x ∈ H := by decide +kernel

/-- The extractor drops the clauses that are not needed. -/
example : minimalCore ([[pos 3], [pos 0, pos 1]] ++ dilemma ++ [[neg 0, neg 1]]) = dilemma := by
  decide +kernel

/-! ### Two literals -/

/-- `x ∨ y`, `x ∨ ¬y`, `¬x ∨ z`, `¬x ∨ ¬z`. -/
def binary : CNF ℕ := [[pos 0, pos 1], [pos 0, neg 1], [neg 0, pos 2], [neg 0, neg 2]]

/-- The cycle `x → z → ¬x → y → x` in the implication graph. -/
example : HasCycle (ofLists binary : Set (Clause ℕ)) := by
  have e : ∀ a b, ({a.negate, b} : Clause ℕ) ∈ ofLists binary →
      Path (ofLists binary : Set (Clause ℕ)) a b := fun _ _ h => .single h
  exact ⟨0, (e (pos 0) (pos 2) (by decide)).trans (e (pos 2) (neg 0) (by decide)),
    (e (neg 0) (pos 1) (by decide)).trans (e (pos 1) (pos 0) (by decide))⟩

/-- The theorem gives a cycle from the answer of the solver, and none for satisfiable clauses. -/
example : HasCycle (ofLists binary : Set (Clause ℕ)) ∧
    ¬ HasCycle (ofLists (binary.take 3) : Set (Clause ℕ)) := by
  constructor
  · exact (not_satisfiable_iff_cycle (by decide) (by decide)).mp (by decide +kernel)
  · rw [← not_satisfiable_iff_cycle (by decide) (by decide), not_not]
    decide +kernel

/-! ### Horn clauses -/

/-- `x`, `x → y`, `x ∧ y → z` and `¬z`. -/
def program : CNF ℕ := [[pos 0], [neg 0, pos 1], [neg 0, neg 1, pos 2], [neg 2]]

example : ¬ Satisfiable (ofLists program : Set (Clause ℕ)) := by decide +kernel

/-- Unit propagation finds the least model of the first three clauses. -/
example : (unitPropagation (program.take 3)) = ([pos 0, pos 1, pos 2], []) := by decide +kernel

/-- The two models `x` and `y` of `x ∨ y` have no common part that is a model. So no set of Horn
clauses says the same as `x ∨ y`. -/
example : ¬ ∃ S : Set (Clause (Fin 2)), (∀ C ∈ S, IsHorn C) ∧
    ∀ v, Models v S ↔ v ∈ {v : Fin 2 → Bool | v 0 = true ∨ v 1 = true} := by
  rw [horn_definable_iff]
  intro h
  simpa using h ![true, false] (by simp) ![false, true] (by simp)

/-! ### Formulas of Lean's standard library -/

/-- `x ∧ (¬x ∨ y)` and `x ∧ ¬x` as `Std.Sat.CNF`. -/
example : dpll (ofStd ((Std.Sat.CNF.empty.add (.ofLiterals [pos 0])).add
      (.ofLiterals [neg 0, pos 1]))) = some [pos 0, pos 1] := by decide +kernel

example : ((Std.Sat.CNF.empty.add (.ofLiterals [pos 0])).add
    (.ofLiterals [neg 0]) : Std.Sat.CNF ℕ).Unsat :=
  dpll_ofStd_eq_none_iff.mp (by decide +kernel)

end SatisfiabilityTest
