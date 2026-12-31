/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Satisfiability.Compactness

/-!
# Resolution

From `C ∪ {l}` and `D ∪ {¬l}` the resolution rule infers `C ∪ D`.

* `Derivable.entails`: resolution is sound.
* `not_satisfiable_iff_derivable`: a set of clauses is unsatisfiable iff the empty clause can be
  derived from it (Robinson, for the propositional case).
* `entails_iff_exists_derivable`: a clause that is not a tautology is entailed iff one of its
  subsets can be derived (Lee).

Both completeness theorems hold for infinite sets of clauses too, by compactness.

## References

* J. A. Robinson, *A machine-oriented logic based on the resolution principle*, Journal of the ACM
  12 (1965)
* C.-T. Lee, *A completeness theorem and a computer program for finding theorems derivable from
  given axioms*, dissertation, University of California, Berkeley (1967)
* U. Schöning, *Logic for Computer Scientists*, Birkhäuser (1989)
-/

@[expose] public section

namespace Satisfiability

universe u

variable {α : Type u} [DecidableEq α] {S T : Set (Clause α)} {C D : Clause α} {l k : Literal α}

/-- The resolvent of `C` and `D` on the literal `l`. -/
def resolvent (l : Literal α) (C D : Clause α) : Clause α :=
  C.erase l ∪ D.erase l.negate

/-- The clauses that can be derived from `S` by resolution. -/
inductive Derivable (S : Set (Clause α)) : Clause α → Prop
  /-- The members of `S` are given. -/
  | ax {C : Clause α} : C ∈ S → Derivable S C
  /-- The resolution rule. -/
  | resolve {C D : Clause α} (l : Literal α) : l ∈ C → l.negate ∈ D → Derivable S C →
      Derivable S D → Derivable S (resolvent l C D)

/-- The resolvent is true if both clauses are. -/
theorem holdsClause_resolvent {v : α → Bool} (hC : HoldsClause v C) (hD : HoldsClause v D) :
    HoldsClause v (resolvent l C D) := by
  obtain ⟨a, ha, hva⟩ := hC
  obtain ⟨b, hb, hvb⟩ := hD
  by_cases hal : a = l
  · subst hal
    refine ⟨b, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, hb⟩), hvb⟩
    rintro rfl
    exact holdsLiteral_negate.mp hvb hva
  · exact ⟨a, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hal, ha⟩), hva⟩

/-- **Resolution is sound.** -/
theorem Derivable.entails (h : Derivable S C) : Entails S C := by
  intro v hv
  induction h with
  | ax h => exact hv _ h
  | resolve l _ _ _ _ ih₁ ih₂ => exact holdsClause_resolvent ih₁ ih₂

/-- More clauses derive more. -/
theorem Derivable.mono (h : Derivable S C) (hST : S ⊆ T) : Derivable T C := by
  induction h with
  | ax h => exact .ax (hST h)
  | resolve l h₁ h₂ _ _ ih₁ ih₂ => exact .resolve l h₁ h₂ ih₁ ih₂

/-- The variable of `l` does not occur in clauses derived from `restrict l S`. -/
theorem Derivable.notMem_of_restrict (h : Derivable (restrict l S) C) :
    l ∉ C ∧ l.negate ∉ C := by
  induction h with
  | ax h =>
    obtain ⟨D, -, hl, rfl⟩ := h
    simp [hl]
  | resolve k _ _ _ _ ih₁ ih₂ =>
    simp only [resolvent, Finset.mem_union, Finset.mem_erase, not_or, not_and]
    exact ⟨⟨fun _ => ih₁.1, fun _ => ih₂.1⟩, ⟨fun _ => ih₁.2, fun _ => ih₂.2⟩⟩

/-- A derivation from `restrict l S` can be carried out in `S`. The opposite of `l` may then be left
over in the result. -/
theorem Derivable.lift (h : Derivable (restrict l S) C) :
    Derivable S C ∨ Derivable S (insert l.negate C) := by
  induction h with
  | ax h =>
    obtain ⟨D, hD, -, rfl⟩ := h
    by_cases hl : l.negate ∈ D
    · exact .inr (by rw [Finset.insert_erase hl]; exact .ax hD)
    · exact .inl (by rw [Finset.erase_eq_of_notMem hl]; exact .ax hD)
  | @resolve C D k h₁ h₂ hC hD ih₁ ih₂ =>
    have hk : l.negate ≠ k := fun he => hC.notMem_of_restrict.2 (he ▸ h₁)
    have hk' : l.negate ≠ k.negate := fun he => hD.notMem_of_restrict.2 (he ▸ h₂)
    rcases ih₁ with ih₁ | ih₁ <;> rcases ih₂ with ih₂ | ih₂
    · exact .inl (.resolve k h₁ h₂ ih₁ ih₂)
    · refine .inr ?_
      have := Derivable.resolve k h₁ (Finset.mem_insert_of_mem h₂) ih₁ ih₂
      rwa [resolvent, Finset.erase_insert_of_ne hk', Finset.union_insert] at this
    · refine .inr ?_
      have := Derivable.resolve k (Finset.mem_insert_of_mem h₁) h₂ ih₁ ih₂
      rwa [resolvent, Finset.erase_insert_of_ne hk, Finset.insert_union] at this
    · refine .inr ?_
      have := Derivable.resolve k (Finset.mem_insert_of_mem h₁) (Finset.mem_insert_of_mem h₂) ih₁
        ih₂
      rwa [resolvent, Finset.erase_insert_of_ne hk, Finset.erase_insert_of_ne hk',
        Finset.insert_union, Finset.union_insert, Finset.insert_idem] at this

/-- Refutation completeness for clauses with variables from a finite set, by induction on this
set. -/
theorem derivable_empty_of_variables (V : Finset α) (hV : ∀ C ∈ S, ∀ l ∈ C, l.1 ∈ V)
    (hS : ¬ Satisfiable S) : Derivable S ∅ := by
  induction V using Finset.induction_on generalizing S with
  | empty =>
    by_contra h
    refine hS ⟨fun _ => false, fun C hC => ?_⟩
    rcases C.eq_empty_or_nonempty with rfl | ⟨l, hl⟩
    · exact absurd (.ax hC) h
    · exact absurd (hV C hC l hl) (Finset.notMem_empty _)
  | insert x V hx ih =>
    have key : ∀ b, Derivable S ∅ ∨ Derivable S {Literal.negate (x, b)} := by
      intro b
      refine (ih (S := restrict (x, b) S) ?_ fun ⟨v, hv⟩ => hS ⟨_, hv.update⟩).lift
      rintro _ ⟨C, hC, hl, rfl⟩ k hk
      rw [Finset.mem_erase] at hk
      refine (Finset.mem_insert.mp (hV C hC k hk.2)).resolve_left fun he => ?_
      rcases eq_or_eq_negate (l := k) (k := (x, b)) he with rfl | rfl
      · exact hl hk.2
      · exact hk.1 rfl
    rcases key true with h | h₁
    · exact h
    rcases key false with h | h₂
    · exact h
    simpa [resolvent, Literal.negate] using
      h₂.resolve (x, true) (by simp [Literal.negate]) (by simp) h₁

/-- **Resolution is refutation-complete**: a set of clauses is unsatisfiable iff the empty clause
can be derived from it. -/
theorem not_satisfiable_iff_derivable : ¬ Satisfiable S ↔ Derivable S ∅ := by
  refine ⟨fun h => ?_, fun h => entails_empty_iff.mp h.entails⟩
  obtain ⟨T, hT, h⟩ := exists_finite_unsatisfiable h
  refine (derivable_empty_of_variables (T.biUnion fun C => C.image Prod.fst) ?_ h).mono hT
  intro C hC l hl
  exact Finset.mem_biUnion.mpr ⟨C, hC, Finset.mem_image_of_mem _ hl⟩

/-- **Completeness for consequences**: a clause without a pair of opposite literals is entailed iff
one of its subsets can be derived. -/
theorem entails_iff_exists_derivable (hC : ∀ l ∈ C, l.negate ∉ C) :
    Entails S C ↔ ∃ D ⊆ C, Derivable S D := by
  refine ⟨fun h => ?_, fun ⟨D, hD, h⟩ v hv => (h.entails v hv).mono hD⟩
  induction C using Finset.induction_on generalizing S with
  | empty =>
    exact ⟨∅, subset_rfl, not_satisfiable_iff_derivable.mp (entails_empty_iff.mp h)⟩
  | insert l C hl ih =>
    have hl' : l.negate ∉ C := fun h' =>
      hC l (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem h')
    obtain ⟨D, hD, hder⟩ := ih (S := restrict l.negate S)
      (fun k hk hk' => hC k (Finset.mem_insert_of_mem hk) (Finset.mem_insert_of_mem hk'))
      fun v hv => by
        obtain ⟨k, hk, hvk⟩ := h _ hv.update
        have hne : k ≠ l := by
          rintro rfl
          exact holdsLiteral_negate.mp (holdsLiteral_update_self v k.negate) hvk
        have hkC := (Finset.mem_insert.mp hk).resolve_left hne
        refine ⟨k, hkC, (holdsLiteral_update_of_ne fun he => ?_).mp hvk⟩
        rcases eq_or_eq_negate he with rfl | he
        · exact hl' hkC
        · exact hne (by simpa using he)
    rcases hder.lift with h' | h'
    · exact ⟨D, hD.trans (Finset.subset_insert _ _), h'⟩
    · exact ⟨insert l D, Finset.insert_subset_insert _ hD, by simpa using h'⟩

end Satisfiability
