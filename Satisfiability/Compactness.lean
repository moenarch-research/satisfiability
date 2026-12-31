/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions
public import Satisfiability.Basic

/-!
# The compactness theorem

A set of clauses is satisfiable iff each of its finite subsets is. The set of clauses and the set of
variables may be infinite. The proof uses that the space of all valuations is compact, by
Tychonoff's theorem, and that each clause has a closed set of models.

## References

* U. Schöning, *Logic for Computer Scientists*, Birkhäuser (1989)
-/

@[expose] public section

namespace Satisfiability

universe u

variable {α : Type u} {S : Set (Clause α)}

/-- The valuations that make a clause true are a closed set in the product topology. -/
theorem isClosed_holdsClause (C : Clause α) : IsClosed {v : α → Bool | HoldsClause v C} := by
  have h : {v : α → Bool | HoldsClause v C} =
      ⋃ l ∈ C, (fun v : α → Bool => v l.1) ⁻¹' {l.2} := by
    ext v
    simp [HoldsClause, HoldsLiteral]
  rw [h]
  exact C.finite_toSet.isClosed_biUnion fun l _ =>
    (isClosed_discrete _).preimage (continuous_apply l.1)

/-- **The compactness theorem**: a set of clauses is satisfiable iff its finite subsets are. -/
theorem satisfiable_iff_finite :
    Satisfiable S ↔ ∀ T : Finset (Clause α), ↑T ⊆ S → Satisfiable (T : Set (Clause α)) := by
  classical
  refine ⟨fun h T hT => h.mono hT, fun h => ?_⟩
  obtain ⟨v, hv⟩ := CompactSpace.iInter_nonempty
    (t := fun C : S => {v : α → Bool | HoldsClause v C.1}) (fun C => isClosed_holdsClause C.1)
    fun T => by
      obtain ⟨v, hv⟩ := h (T.image Subtype.val) (by simp)
      exact ⟨v, Set.mem_iInter₂.mpr fun C hC => hv C.1 (by simp [hC])⟩
  exact ⟨v, fun C hC => Set.mem_iInter.mp hv ⟨C, hC⟩⟩

/-- An unsatisfiable set of clauses has a finite unsatisfiable subset. -/
theorem exists_finite_unsatisfiable (h : ¬ Satisfiable S) :
    ∃ T : Finset (Clause α), ↑T ⊆ S ∧ ¬ Satisfiable (T : Set (Clause α)) := by
  rw [satisfiable_iff_finite] at h
  push Not at h
  exact h

end Satisfiability
