/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Fintype.Card
public import Satisfiability.Dpll

/-!
# The pigeonhole formulas

`pigeonhole m n` says that `m` pigeons sit in `n` holes, and that no hole has two pigeons. The
variable `(i, j)` means that pigeon `i` sits in hole `j`. `satisfiable_pigeonhole_iff` shows that
the formula is satisfiable iff `m ≤ n`. For `m = n + 1` these formulas are a standard test for
solvers: Haken showed that every refutation by resolution has exponential length. That result is not
proved here.

## References

* A. Haken, *The intractability of resolution*, Theoretical Computer Science 39 (1985)
-/

@[expose] public section

namespace Satisfiability

/-- The clauses that say that `m` pigeons sit in `n` holes, no two in the same hole. -/
def pigeonhole (m n : ℕ) : CNF (Fin m × Fin n) :=
  (List.finRange m).map (fun i => (List.finRange n).map fun j => ((i, j), true)) ++
    (List.finRange n).flatMap fun j => (List.finRange m).flatMap fun i =>
      ((List.finRange m).filter (i < ·)).map fun k => [((i, j), false), ((k, j), false)]

/-- The models of the pigeonhole formula. -/
theorem models_pigeonhole_iff {m n : ℕ} {v : Fin m × Fin n → Bool} :
    Models v ↑(ofLists (pigeonhole m n)) ↔
      (∀ i, ∃ j, v (i, j) = true) ∧ ∀ i k j, i < k → v (i, j) = false ∨ v (k, j) = false := by
  rw [models_ofLists]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i k j hik => ?_⟩
    · obtain ⟨l, hl, hvl⟩ := h ((List.finRange n).map fun j => ((i, j), true))
        (List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i)))
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hl
      exact ⟨j, hvl⟩
    · have := h [((i, j), false), ((k, j), false)] (List.mem_append_right _ (by simp [hik]))
      simpa [HoldsLiteral] using this
  · rintro ⟨h₁, h₂⟩ C hC
    rcases List.mem_append.mp hC with hC | hC
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hC
      obtain ⟨j, hj⟩ := h₁ i
      exact ⟨_, List.mem_map_of_mem (List.mem_finRange j), hj⟩
    · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq] at hC
      obtain ⟨j, i, k, hik, rfl⟩ := hC
      simpa [HoldsLiteral] using h₂ i k j hik

/-- **The pigeonhole principle as a satisfiability problem**: `m` pigeons can sit in `n` holes with
no two in the same hole iff `m ≤ n`. -/
theorem satisfiable_pigeonhole_iff {m n : ℕ} :
    Satisfiable (ofLists (pigeonhole m n) : Set (Clause (Fin m × Fin n))) ↔ m ≤ n := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨h₁, h₂⟩ := models_pigeonhole_iff.mp hv
    choose f hf using h₁
    have hinj : Function.Injective f := by
      intro i k hik
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := h₂ i k (f i) h
        rw [hf i, hik, hf k] at this
        simp at this
      · have := h₂ k i (f k) h
        rw [hf k, ← hik, hf i] at this
        simp at this
    simpa using Fintype.card_le_of_injective f hinj
  · intro h
    refine ⟨fun p => decide (Fin.castLE h p.1 = p.2), models_pigeonhole_iff.mpr
      ⟨fun i => ⟨Fin.castLE h i, by simp⟩, fun i k j hik => ?_⟩⟩
    by_contra! hv
    simp only [ne_eq, Bool.not_eq_false, decide_eq_true_eq] at hv
    exact hik.ne (Fin.castLE_injective h (hv.1.trans hv.2.symm))

/-- The solver answers `none` for `m` pigeons and `n` holes iff there are more pigeons than holes.
-/
theorem dpll_pigeonhole_eq_none_iff {m n : ℕ} : dpll (pigeonhole m n) = none ↔ n < m := by
  rw [dpll_eq_none_iff, satisfiable_pigeonhole_iff, not_le]

end Satisfiability
