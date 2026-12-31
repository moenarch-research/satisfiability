/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Minimal
public import Mathlib.Order.Preorder.Finite
public import Satisfiability.Dpll

/-!
# Unsatisfiable cores, correction sets and hitting sets

Let `F` be a finite set of constraints and let `P s` say that the constraints in `s` can be
satisfied together. The only property of `P` that is used is that it passes to subsets.

* A minimal unsatisfiable subset (MUS) of `F` cannot be satisfied, but each of its proper subsets
  can.
* A maximal satisfiable subset (MSS) of `F` can be satisfied, but no larger subset of `F` can.
* A minimal correction set (MCS) is minimal among the sets whose removal makes `F` satisfiable. Its
  complement is an MSS, see `isMCS_iff`.

The main theorem is the hitting set duality. The MCSes are the minimal hitting sets of the MUSes
(`isMCS_iff_isMinimalHittingSet`). This is a theorem of Reiter on diagnoses, which correspond to
MCSes, and conflict sets, which correspond to unsatisfiable subsets. The MUSes are the minimal
hitting sets of the MCSes (`isMUS_iff_isMinimalHittingSet`). Liffiton and Sakallah use this to
compute them.

`minimalCore` computes a MUS of a list of clauses by leaving out one clause after the other and
asking the solver each time. `isMUS_minimalCore` proves it correct.

## References

* R. Reiter, *A theory of diagnosis from first principles*, Artificial Intelligence 32 (1987)
* M. H. Liffiton and K. A. Sakallah, *Algorithms for computing minimal unsatisfiable subsets of
  constraints*, Journal of Automated Reasoning 40 (2008)
-/

@[expose] public section

namespace Satisfiability

open Std.Sat (Literal)

universe u

section Duality

variable {κ : Type u} {P : Finset κ → Prop} {F M C H s : Finset κ}

/-- `M` is a minimal unsatisfiable subset of `F`. -/
def IsMUS (P : Finset κ → Prop) (F M : Finset κ) : Prop :=
  Minimal (fun s => s ⊆ F ∧ ¬ P s) M

/-- `M` is a maximal satisfiable subset of `F`. -/
def IsMSS (P : Finset κ → Prop) (F M : Finset κ) : Prop :=
  Maximal (fun s => s ⊆ F ∧ P s) M

/-- `C` is a minimal correction set of `F`: a minimal subset whose removal makes `F` satisfiable. -/
def IsMCS [DecidableEq κ] (P : Finset κ → Prop) (F C : Finset κ) : Prop :=
  Minimal (fun s => s ⊆ F ∧ P (F \ s)) C

/-- `H` is a hitting set of a family of sets if it meets every member. -/
def IsHittingSet (𝓗 : Set (Finset κ)) (H : Finset κ) : Prop :=
  ∀ s ∈ 𝓗, ∃ x ∈ s, x ∈ H

/-- A hitting set is minimal if no proper subset is a hitting set. -/
def IsMinimalHittingSet (𝓗 : Set (Finset κ)) (H : Finset κ) : Prop :=
  Minimal (IsHittingSet 𝓗) H

/-- Every unsatisfiable subset contains a minimal one. -/
theorem exists_isMUS_subset (hs : s ⊆ F) (h : ¬ P s) : ∃ M ⊆ s, IsMUS P F M := by
  have hfin : {t | t ⊆ F ∧ ¬ P t}.Finite :=
    F.powerset.finite_toSet.subset fun t ht => Finset.mem_coe.mpr (Finset.mem_powerset.mpr ht.1)
  exact hfin.exists_le_minimal ⟨hs, h⟩

/-- Every satisfiable subset is contained in a maximal one. -/
theorem exists_isMSS_superset (hs : s ⊆ F) (h : P s) : ∃ M, s ⊆ M ∧ IsMSS P F M := by
  have hfin : {t | t ⊆ F ∧ P t}.Finite :=
    F.powerset.finite_toSet.subset fun t ht => Finset.mem_coe.mpr (Finset.mem_powerset.mpr ht.1)
  exact hfin.exists_le_maximal ⟨hs, h⟩

variable [DecidableEq κ]

/-- The minimal correction sets are the complements of the maximal satisfiable subsets. -/
theorem isMCS_iff : IsMCS P F C ↔ C ⊆ F ∧ IsMSS P F (F \ C) := by
  constructor
  · intro h
    refine ⟨h.prop.1, ⟨Finset.sdiff_subset, h.prop.2⟩, fun t ht hle => ?_⟩
    have := h.le_of_le (y := F \ t) ⟨Finset.sdiff_subset, by
      simpa [Finset.sdiff_sdiff_eq_self ht.1] using ht.2⟩
      ((Finset.sdiff_subset_sdiff subset_rfl hle).trans (Finset.sdiff_sdiff_eq_self h.prop.1).le)
    intro x hx
    rw [Finset.mem_sdiff]
    exact ⟨ht.1 hx, fun hxC => (Finset.mem_sdiff.mp (this hxC)).2 hx⟩
  · rintro ⟨hC, h⟩
    refine ⟨⟨hC, h.prop.2⟩, fun t ht hle x hx => ?_⟩
    by_contra hxt
    have := h.le_of_ge (y := F \ t) ⟨Finset.sdiff_subset, ht.2⟩
      (Finset.sdiff_subset_sdiff subset_rfl hle)
    exact (Finset.mem_sdiff.mp (this (Finset.mem_sdiff.mpr ⟨hC hx, hxt⟩))).2 hx

/-- A set meets every minimal correction set iff its part in `F` is unsatisfiable. -/
theorem isHittingSet_isMCS_iff (hP : ∀ ⦃s t⦄, s ⊆ t → P t → P s) :
    IsHittingSet {C | IsMCS P F C} H ↔ ¬ P (H ∩ F) := by
  constructor
  · intro h hH
    obtain ⟨M, hHM, hM⟩ := exists_isMSS_superset Finset.inter_subset_right hH
    have hMF : F \ (F \ M) = M := Finset.sdiff_sdiff_eq_self hM.prop.1
    obtain ⟨x, hx, hxH⟩ := h (F \ M) (isMCS_iff.mpr ⟨Finset.sdiff_subset, by rwa [hMF]⟩)
    rw [Finset.mem_sdiff] at hx
    exact hx.2 (hHM (Finset.mem_inter.mpr ⟨hxH, hx.1⟩))
  · intro h C hC
    by_contra! hdis
    refine h (hP (fun x hx => ?_) (Minimal.prop (P := fun s => s ⊆ F ∧ P (F \ s)) hC).2)
    rw [Finset.mem_inter] at hx
    exact Finset.mem_sdiff.mpr ⟨hx.2, fun hxC => hdis x hxC hx.1⟩

/-- A set meets every minimal unsatisfiable subset iff its removal makes `F` satisfiable. -/
theorem isHittingSet_isMUS_iff (hP : ∀ ⦃s t⦄, s ⊆ t → P t → P s) :
    IsHittingSet {M | IsMUS P F M} H ↔ P (F \ H) := by
  constructor
  · intro h
    by_contra hH
    obtain ⟨M, hMH, hM⟩ := exists_isMUS_subset Finset.sdiff_subset hH
    obtain ⟨x, hx, hxH⟩ := h M hM
    exact (Finset.mem_sdiff.mp (hMH hx)).2 hxH
  · intro h M hM
    by_contra! hdis
    have hM' := Minimal.prop (P := fun s => s ⊆ F ∧ ¬ P s) hM
    exact hM'.2 (hP (fun x hx => Finset.mem_sdiff.mpr ⟨hM'.1 hx, hdis x hx⟩) h)

/-- **Hitting set duality, first half**: the minimal unsatisfiable subsets are the minimal hitting
sets of the minimal correction sets. -/
theorem isMUS_iff_isMinimalHittingSet (hP : ∀ ⦃s t⦄, s ⊆ t → P t → P s) :
    IsMUS P F M ↔ IsMinimalHittingSet {C | IsMCS P F C} M := by
  have key : IsHittingSet {C | IsMCS P F C} = fun s => ¬ P (s ∩ F) :=
    funext fun _ => propext (isHittingSet_isMCS_iff hP)
  rw [IsMinimalHittingSet, key, IsMUS]
  constructor
  · intro h
    refine ⟨by simpa [Finset.inter_eq_left.mpr h.prop.1] using h.prop.2, fun t ht hle => ?_⟩
    exact (h.le_of_le ⟨Finset.inter_subset_right, ht⟩ (Finset.inter_subset_left.trans hle)).trans
      Finset.inter_subset_left
  · intro h
    have hMF : M ⊆ F := (h.le_of_le (y := M ∩ F) (by simpa using h.prop)
      Finset.inter_subset_left).trans Finset.inter_subset_right
    refine ⟨⟨hMF, by simpa [Finset.inter_eq_left.mpr hMF] using h.prop⟩, fun t ht hle => ?_⟩
    exact h.le_of_le (y := t) (by simpa [Finset.inter_eq_left.mpr ht.1] using ht.2) hle

/-- **Hitting set duality, second half**: the minimal correction sets are the minimal hitting sets
of the minimal unsatisfiable subsets. -/
theorem isMCS_iff_isMinimalHittingSet (hP : ∀ ⦃s t⦄, s ⊆ t → P t → P s) :
    IsMCS P F C ↔ IsMinimalHittingSet {M | IsMUS P F M} C := by
  have key : IsHittingSet {M | IsMUS P F M} = fun s => P (F \ s) :=
    funext fun _ => propext (isHittingSet_isMUS_iff hP)
  rw [IsMinimalHittingSet, key, IsMCS]
  constructor
  · intro h
    refine ⟨h.prop.2, fun t ht hle => ?_⟩
    exact h.le_of_le ⟨hle.trans h.prop.1, ht⟩ hle
  · intro h
    have hCF : C ⊆ F := (h.le_of_le (y := C ∩ F) (by simpa using h.prop)
      Finset.inter_subset_left).trans Finset.inter_subset_right
    exact ⟨⟨hCF, h.prop⟩, fun t ht hle => h.le_of_le ht.2 hle⟩

end Duality

/-! ### Clauses -/

/-- The property "satisfiable" of finite sets of clauses passes to subsets, so the duality theorems
apply to it. -/
theorem satisfiable_anti {α : Type u} ⦃s t : Finset (Clause α)⦄ (h : s ⊆ t)
    (ht : Satisfiable (t : Set (Clause α))) : Satisfiable (s : Set (Clause α)) :=
  ht.mono (Finset.coe_subset.mpr h)

/-! ### Extracting a minimal core -/

/-- Go through a list and drop each member that is not needed for `unsat`. The members of `kept`
were needed before. -/
def shrink {κ : Type u} (unsat : List κ → Bool) (kept : List κ) : List κ → List κ
  | [] => kept
  | x :: xs => if unsat (kept ++ xs) then shrink unsat kept xs else shrink unsat (kept ++ [x]) xs

/-- What `shrink` returns is a part of the input that is still unsatisfiable, and it becomes
satisfiable when any of its members is taken away. -/
theorem shrink_spec {κ : Type u} [DecidableEq κ] {unsat : List κ → Bool}
    (hmono : ∀ {s t : List κ}, s ⊆ t → unsat s = true → unsat t = true) {kept xs : List κ}
    (h : unsat (kept ++ xs) = true)
    (hkept : ∀ x ∈ kept, unsat ((kept ++ xs).filter (· ≠ x)) = false) :
    shrink unsat kept xs ⊆ kept ++ xs ∧ unsat (shrink unsat kept xs) = true ∧
      ∀ x ∈ shrink unsat kept xs, unsat ((shrink unsat kept xs).filter (· ≠ x)) = false := by
  have hanti : ∀ {s t : List κ}, s ⊆ t → unsat t = false → unsat s = false := fun hst ht =>
    Bool.eq_false_iff.mpr fun hs => Bool.eq_false_iff.mp ht (hmono hst hs)
  induction xs generalizing kept with
  | nil =>
    rw [List.append_nil] at h hkept ⊢
    exact ⟨List.Subset.refl _, h, hkept⟩
  | cons x xs ih =>
    have hsub : kept ++ xs ⊆ kept ++ x :: xs := by
      intro y hy
      simp only [List.mem_append, List.mem_cons] at hy ⊢
      tauto
    rw [shrink]
    split
    · rename_i hx
      obtain ⟨h₁, h₂, h₃⟩ := ih hx fun y hy => hanti (fun z hz => by
        rw [List.mem_filter] at hz ⊢
        exact ⟨hsub hz.1, hz.2⟩) (hkept y hy)
      exact ⟨h₁.trans hsub, h₂, h₃⟩
    · rename_i hx
      have he : kept ++ [x] ++ xs = kept ++ x :: xs := by simp
      rw [← he] at h hkept ⊢
      refine ih h fun y hy => ?_
      rcases List.mem_append.mp hy with hy | hy
      · exact hkept y hy
      · obtain rfl := List.mem_singleton.mp hy
        refine hanti (fun z hz => ?_) (Bool.eq_false_iff.mpr hx)
        simp only [List.mem_filter, List.mem_append, List.mem_singleton, decide_eq_true_eq] at hz ⊢
        tauto

section

variable {α : Type u} [DecidableEq α]

/-- A minimal unsatisfiable part of a list of clauses, found with at most one call of the solver for
each clause. It is only meant for unsatisfiable input. -/
def minimalCore (F : CNF α) : CNF α :=
  shrink (fun G => (dpll G).isNone) [] F

/-- **Correctness of the extraction**: for an unsatisfiable list of clauses the result is a minimal
unsatisfiable subset. -/
theorem isMUS_minimalCore {F : CNF α} (hF : ¬ Satisfiable (ofLists F : Set (Clause α))) :
    IsMUS (fun s => Satisfiable (s : Set (Clause α))) (ofLists F) (ofLists (minimalCore F)) := by
  have hiff : ∀ G : CNF α, (dpll G).isNone = true ↔ ¬ Satisfiable (ofLists G : Set (Clause α)) :=
    fun G => by rw [Option.isNone_iff_eq_none, dpll_eq_none_iff]
  obtain ⟨h₁, h₂, h₃⟩ := shrink_spec (unsat := fun G : CNF α => (dpll G).isNone)
    (fun {s t} hst hs => (hiff t).mpr fun ht =>
      (hiff s).mp hs (satisfiable_anti (ofLists_subset hst) ht))
    (kept := []) (xs := F) ((hiff F).mpr hF) (by simp)
  refine ⟨⟨ofLists_subset h₁, (hiff _).mp h₂⟩, fun s hs hle => ?_⟩
  intro C hC
  by_contra hCs
  obtain ⟨x, hx, rfl⟩ := mem_ofLists.mp hC
  refine hs.2 (satisfiable_anti (t := ofLists ((minimalCore F).filter (· ≠ x))) ?_ ?_)
  · intro D hD
    obtain ⟨y, hy, rfl⟩ := mem_ofLists.mp (hle hD)
    refine mem_ofLists.mpr ⟨y, List.mem_filter.mpr ⟨hy, ?_⟩, rfl⟩
    simp only [ne_eq, decide_eq_true_eq]
    rintro rfl
    exact hCs hD
  · by_contra hsat
    exact absurd ((hiff _).mpr hsat) (Bool.eq_false_iff.mp (h₃ x hx))

end

end Satisfiability
