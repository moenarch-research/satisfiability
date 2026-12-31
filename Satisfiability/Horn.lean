/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Preorder.Finite
public import Satisfiability.Dpll

/-!
# Horn clauses

A Horn clause has at most one positive literal.

* `models_and`: the models of a set of Horn clauses are closed under conjunction of valuations.
* `models_leastModel`: a satisfiable set of Horn clauses has a least model.
* `horn_definable_iff`: for finitely many variables, a set of valuations is the set of models of a
  set of Horn clauses iff it is closed under conjunction.
* `satisfiable_iff_nil_notMem`: unit propagation alone decides whether a list of Horn clauses is
  satisfiable.

McKinsey and Horn proved the closure property for classes of first-order sentences. Horn's paper
also treats the propositional case.

## References

* J. C. C. McKinsey, *The decision problem for some classes of sentences without quantifiers*,
  Journal of Symbolic Logic 8 (1943)
* A. Horn, *On sentences which are true of direct unions of algebras*, Journal of Symbolic Logic 16
  (1951)
* W. F. Dowling and J. H. Gallier, *Linear-time algorithms for testing the satisfiability of
  propositional Horn formulae*, Journal of Logic Programming 1 (1984)
-/

@[expose] public section

namespace Satisfiability

universe u

variable {α : Type u}

/-- A Horn clause has at most one positive literal. -/
def IsHorn (C : Clause α) : Prop :=
  ∀ x y, (x, true) ∈ C → (y, true) ∈ C → x = y

variable {S : Set (Clause α)}

/-- The models of a set of Horn clauses are closed under conjunction. -/
theorem models_and (hS : ∀ C ∈ S, IsHorn C) {v w : α → Bool} (hv : Models v S) (hw : Models w S) :
    Models (fun x => v x && w x) S := by
  intro C hC
  obtain ⟨⟨x, a⟩, hx, hvx⟩ := hv C hC
  obtain ⟨⟨y, b⟩, hy, hwy⟩ := hw C hC
  simp only [HoldsLiteral] at hvx hwy
  cases a with
  | false => exact ⟨_, hx, by simp [HoldsLiteral, hvx]⟩
  | true =>
    cases b with
    | false => exact ⟨_, hy, by simp [HoldsLiteral, hwy]⟩
    | true =>
      obtain rfl := hS C hC x y hx hy
      exact ⟨_, hx, by simp [HoldsLiteral, hvx, hwy]⟩

/-- The valuation that makes a variable true iff all models of `S` do. -/
noncomputable def leastModel (S : Set (Clause α)) : α → Bool :=
  open Classical in fun x => decide (∀ v, Models v S → v x = true)

/-- **A satisfiable set of Horn clauses has a least model.** -/
theorem models_leastModel (hS : ∀ C ∈ S, IsHorn C) (h : Satisfiable S) :
    Models (leastModel S) S := by
  intro C hC
  by_contra hfalse
  have hneg : ∀ y, (y, false) ∈ C → ∀ v, Models v S → v y = true := by
    intro y hy
    by_contra hy'
    exact hfalse ⟨_, hy, by simpa [HoldsLiteral, leastModel] using hy'⟩
  -- Some model of `S` makes the positive literal of `C` false, if there is one.
  obtain ⟨v, hv, hpos⟩ : ∃ v, Models v S ∧ ∀ x, (x, true) ∈ C → v x = false := by
    by_cases hx : ∃ x, (x, true) ∈ C
    · obtain ⟨x, hx⟩ := hx
      have hx' : ¬ ∀ v, Models v S → v x = true := fun hx' =>
        hfalse ⟨_, hx, by simpa [HoldsLiteral, leastModel] using hx'⟩
      push Not at hx'
      obtain ⟨v, hv, hvx⟩ := hx'
      exact ⟨v, hv, fun y hy => by rw [hS C hC y x hy hx]; simpa using hvx⟩
    · obtain ⟨v, hv⟩ := h
      exact ⟨v, hv, fun x hx' => absurd ⟨x, hx'⟩ hx⟩
  obtain ⟨⟨x, b⟩, hx, hvx⟩ := hv C hC
  simp only [HoldsLiteral] at hvx
  cases b with
  | true => simp [hpos x hx] at hvx
  | false => simp [hneg x hx v hv] at hvx

/-- Every model makes the variables true that the least model makes true. -/
theorem leastModel_le {v : α → Bool} (hv : Models v S) : leastModel S ≤ v := fun x => by
  by_cases h : ∀ v, Models v S → v x = true
  · rw [h v hv]; exact Bool.le_true _
  · simp only [leastModel, h, decide_false]; exact Bool.false_le _

/-- **The definability theorem for Horn clauses**: for finitely many variables, a set of valuations
is the set of models of a set of Horn clauses iff it is closed under conjunction. The empty set is
included, as the empty clause is a Horn clause. For infinitely many variables the direction from
right to left fails. -/
theorem horn_definable_iff [Finite α] {K : Set (α → Bool)} :
    (∃ S : Set (Clause α), (∀ C ∈ S, IsHorn C) ∧ ∀ v, Models v S ↔ v ∈ K) ↔
      ∀ v ∈ K, ∀ w ∈ K, (fun x => v x && w x) ∈ K := by
  classical
  constructor
  · rintro ⟨S, hS, hK⟩ v hv w hw
    exact (hK _).mp (models_and hS ((hK v).mpr hv) ((hK w).mpr hw))
  intro hK
  refine ⟨{C | IsHorn C ∧ ∀ v ∈ K, HoldsClause v C}, fun C hC => hC.1, fun v =>
    ⟨fun hv => ?_, fun hv C hC => hC.2 v hv⟩⟩
  have := Fintype.ofFinite α
  -- The clause "not all variables of `v` are true" and its extensions by one positive literal.
  let N : Clause α := (Finset.univ.filter (v · = true)).image fun x => (x, false)
  have hN : ∀ l : Literal α, l ∈ N ↔ v l.1 = true ∧ l.2 = false := by
    rintro ⟨x, b⟩
    simp only [N, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    exact ⟨fun ⟨y, h, h₁, h₂⟩ => ⟨h₁ ▸ h, h₂.symm⟩, fun ⟨h₁, h₂⟩ => ⟨x, h₁, rfl, h₂.symm⟩⟩
  have hvN : ¬ HoldsClause v N := by
    rintro ⟨l, hl, hvl⟩
    obtain ⟨h₁, h₂⟩ := (hN l).mp hl
    simp only [HoldsLiteral, h₁, h₂] at hvl
    exact absurd hvl (by simp)
  have hwN : ∀ w, ¬ HoldsClause w N ↔ v ≤ w := by
    intro w
    constructor
    · intro h x
      cases hx : v x with
      | false => exact Bool.false_le _
      | true =>
        cases hw : w x with
        | true => exact le_rfl
        | false => exact absurd ⟨(x, false), (hN _).mpr ⟨hx, rfl⟩, hw⟩ h
    · rintro h ⟨l, hl, hwl⟩
      obtain ⟨h₁, h₂⟩ := (hN l).mp hl
      have := h l.1
      rw [h₁] at this
      rw [HoldsLiteral, h₂] at hwl
      change w l.1 = false at hwl
      rw [hwl] at this
      exact absurd this (by simp)
  -- The members of `K` above `v`, and a minimal one.
  have hne : {w | w ∈ K ∧ v ≤ w}.Nonempty := by
    by_contra hempty
    refine hvN (hv N ⟨fun x y hx _ => absurd ((hN _).mp hx).2 (by simp), fun w hw => ?_⟩)
    by_contra h
    exact hempty ⟨w, hw, (hwN w).mp h⟩
  obtain ⟨w, hw⟩ := (Set.toFinite {w | w ∈ K ∧ v ≤ w}).exists_minimal hne
  suffices h : v = w by rw [h]; exact hw.prop.1
  refine le_antisymm hw.prop.2 fun y => ?_
  by_contra hy
  have hvy : v y = false := by
    by_contra h
    simp only [Bool.not_eq_false] at h
    exact hy (h ▸ Bool.le_true _)
  have hwy : w y = true := by
    by_contra h
    simp only [Bool.not_eq_true] at h
    exact hy (h ▸ Bool.false_le _)
  have hC := hv (insert (y, true) N) ⟨fun x z hx hz => ?_, fun u hu => ?_⟩
  · obtain ⟨l, hl, hvl⟩ := hC
    rcases Finset.mem_insert.mp hl with rfl | hl
    · rw [HoldsLiteral, hvy] at hvl
      exact absurd hvl (by simp)
    · exact hvN ⟨l, hl, hvl⟩
  · have key : ∀ x, ((x, true) : Literal α) ∈ insert (y, true) N → x = y := fun x hx => by
      rcases Finset.mem_insert.mp hx with h | h
      · exact congrArg Prod.fst h
      · exact absurd ((hN _).mp h).2 (by simp)
    rw [key x hx, key z hz]
  · by_contra hfalse
    have hvu : v ≤ u := (hwN u).mp fun h => hfalse (h.mono (Finset.subset_insert _ _))
    have huy : u y = false := by
      by_contra h
      simp only [Bool.not_eq_false] at h
      exact hfalse ⟨_, Finset.mem_insert_self _ _, h⟩
    have hle := hw.le_of_le (y := fun x => w x && u x)
      ⟨hK w hw.prop.1 u hu, fun x => le_inf (hw.prop.2 x) (hvu x)⟩ (fun x => inf_le_left) y
    simp only [hwy, huy, Bool.and_false] at hle
    exact absurd hle (by simp)

/-! ### Unit propagation for Horn clauses -/

section

variable [DecidableEq α]

/-- Horn clauses stay Horn clauses if a literal is taken to be true. -/
theorem isHorn_assign {F : CNF α} {l : Literal α} (hF : ∀ C ∈ F, IsHorn C.toFinset) :
    ∀ C ∈ assign l F, IsHorn C.toFinset := by
  intro C hC x y hx hy
  obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hC
  simp only [List.mem_toFinset, List.mem_filter] at hx hy
  exact hF D (List.mem_filter.mp hD).1 x y (by simpa using hx.1) (by simpa using hy.1)

/-- Unit propagation turns Horn clauses into Horn clauses. -/
theorem isHorn_unitPropagation {F : CNF α} (hF : ∀ C ∈ F, IsHorn C.toFinset) :
    ∀ C ∈ (unitPropagation F).2, IsHorn C.toFinset := by
  unfold unitPropagation
  generalize size F = n
  induction n generalizing F with
  | zero => exact hF
  | succ n ih =>
    rw [propagate]
    split
    · exact hF
    · exact ih (isHorn_assign hF)

/-- Horn clauses that are neither empty nor units are true if all variables are false. -/
theorem models_false_of_isHorn {F : CNF α} (hF : ∀ C ∈ F, IsHorn C.toFinset) (hnil : [] ∉ F)
    (hunit : ∀ C ∈ F, C.toFinset.card ≠ 1) :
    Models (fun _ => false) (ofLists F : Set (Clause α)) := by
  rw [models_ofLists]
  intro C hC
  by_contra! hfalse
  have hpos : ∀ l ∈ C, l.2 = true := fun l hl => by
    have := hfalse l hl
    simp only [HoldsLiteral] at this
    revert this
    cases l.2 <;> simp
  obtain ⟨l, C', rfl⟩ := List.exists_cons_of_ne_nil fun h => hnil (h ▸ hC)
  refine hunit _ hC (Finset.card_eq_one.mpr ⟨l, Finset.ext fun k => ?_⟩)
  rw [Finset.mem_singleton]
  refine ⟨fun hk => ?_, fun hk => by simp [hk]⟩
  have hk' := hpos k (List.mem_toFinset.mp hk)
  have hl' := hpos l (by simp)
  exact Prod.ext (hF _ hC k.1 l.1 (by rw [← hk']; exact hk) (by rw [← hl']; simp))
    (hk'.trans hl'.symm)

/-- **Unit propagation decides Horn clauses**: a list of Horn clauses is satisfiable iff unit
propagation does not lead to the empty clause. No clause may repeat a literal, since a clause such
as `x ∨ x` is not recognised as a unit. -/
theorem satisfiable_iff_nil_notMem {F : CNF α} (hF : ∀ C ∈ F, IsHorn C.toFinset)
    (hnodup : ∀ C ∈ F, C.Nodup) :
    Satisfiable (ofLists F : Set (Clause α)) ↔ [] ∉ (unitPropagation F).2 := by
  have hnodup' : ∀ C ∈ (unitPropagation F).2, C.Nodup := by
    clear hF
    unfold unitPropagation
    generalize size F = n
    induction n generalizing F with
    | zero => exact hnodup
    | succ n ih =>
      rw [propagate]
      split
      · exact hnodup
      · refine ih fun C hC => ?_
        obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hC
        exact (hnodup D (List.mem_filter.mp hD).1).filter _
  rw [← satisfiable_unitPropagation]
  refine ⟨fun h hnil => ?_, fun h => ⟨_, models_false_of_isHorn (isHorn_unitPropagation hF) h ?_⟩⟩
  · exact not_satisfiable_of_empty_mem (Finset.mem_coe.mpr (mem_ofLists.mpr ⟨[], hnil, rfl⟩)) h
  · intro C hC hcard
    rw [List.toFinset_card_of_nodup (hnodup' C hC), List.length_eq_one_iff] at hcard
    obtain ⟨l, rfl⟩ := hcard
    exact singleton_notMem_unitPropagation hC

end

end Satisfiability
