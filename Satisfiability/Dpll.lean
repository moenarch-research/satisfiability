/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Satisfiability.Basic

/-!
# Unit propagation and a DPLL solver

The procedure of Davis, Logemann and Loveland as an executable function on lists of clauses. It
answers with a model or with the statement that there is none, and both answers are proved correct.

* `assign`: take a literal to be true. This is `restrict` for lists.
* `unitPropagation`: make the literals of clauses with a single literal true, until there are none.
* `dpll`: unit propagation, elimination of literals whose opposite does not occur, and splitting.
* `models_of_dpll_eq_some`: a model that is found is a model.
* `dpll_eq_none_iff`: the answer is `none` iff there is no model.

The functions recurse on a bound for the number of steps, the number of literal occurrences. The
theorems show that the bound is never reached before the answer is known.
The solver makes `Satisfiable` and `Entails` decidable for lists of clauses, so `decide` can be
used.

## References

* M. Davis and H. Putnam, *A computing procedure for quantification theory*, Journal of the ACM 7
  (1960)
* M. Davis, G. Logemann and D. Loveland, *A machine program for theorem-proving*, Communications of
  the ACM 5 (1962)
-/

@[expose] public section

namespace Satisfiability

universe u

variable {α : Type u} [DecidableEq α] {F : CNF α} {l : Literal α} {v : α → Bool}

/-! ### Assigning a literal -/

/-- Take `l` to be true: drop the clauses with `l`, and remove the opposite literal from the
others. -/
def assign (l : Literal α) (F : CNF α) : CNF α :=
  (F.filter (l ∉ ·)).map (·.filter (· ≠ l.negate))

/-- `assign` does for lists what `restrict` does for sets of clauses. -/
theorem ofLists_assign : (ofLists (assign l F) : Set (Clause α)) = restrict l ↑(ofLists F) := by
  ext C
  simp only [assign, restrict, Finset.mem_coe, mem_ofLists, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨D, ⟨hD, hl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨D, hD, rfl⟩, by simpa using hl, by ext k; simp [and_comm]⟩
  · rintro ⟨_, ⟨D, hD, rfl⟩, hl, rfl⟩
    exact ⟨_, ⟨D, ⟨hD, by simpa using hl⟩, rfl⟩, by ext k; simp [and_comm]⟩

/-- The number of literal occurrences. -/
def size (F : CNF α) : ℕ :=
  (F.map List.length).sum

/-- Assigning a variable that occurs makes the formula smaller. -/
theorem size_assign_lt {C : List (Literal α)} (hC : C ∈ F) (hl : l ∈ C ∨ l.negate ∈ C) :
    size (assign l F) < size F := by
  have hle : ∀ F : CNF α, size (assign l F) ≤ size F := by
    intro F
    induction F with
    | nil => exact le_rfl
    | cons D F ih =>
      by_cases hD : l ∈ D
      · simp only [assign, size, hD, not_true_eq_false, decide_false, Bool.false_eq_true,
          not_false_eq_true, List.filter_cons_of_neg, List.map_cons, List.sum_cons] at ih ⊢
        omega
      · have := List.length_filter_le (· ≠ l.negate) D
        simp only [assign, size, hD, not_false_eq_true, decide_true, List.filter_cons_of_pos,
          List.map_cons, List.sum_cons] at ih this ⊢
        omega
  induction F with
  | nil => simp at hC
  | cons D F ih =>
    have hF := hle F
    by_cases hD : l ∈ D
    · have := List.length_pos_of_mem hD
      simp only [assign, size, hD, not_true_eq_false, decide_false, Bool.false_eq_true,
        not_false_eq_true, List.filter_cons_of_neg, List.map_cons, List.sum_cons] at hF ⊢
      omega
    · have hlen := List.length_filter_le (· ≠ l.negate) D
      rcases List.mem_cons.mp hC with rfl | hC
      · have : (C.filter (· ≠ l.negate)).length < C.length :=
          List.length_filter_lt_length_iff_exists.mpr
            ⟨l.negate, hl.resolve_left hD, by simp⟩
        simp only [assign, size, hD, not_false_eq_true, decide_true, List.filter_cons_of_pos,
          List.map_cons, List.sum_cons] at hF this ⊢
        omega
      · have := ih hC
        simp only [assign, size, hD, not_false_eq_true, decide_true, List.filter_cons_of_pos,
          List.map_cons, List.sum_cons] at this hlen ⊢
        omega

omit [DecidableEq α] in
/-- A formula without literals is empty or contains the empty clause. -/
theorem eq_nil_or_nil_mem_of_size (h : size F = 0) : F = [] ∨ [] ∈ F := by
  cases F with
  | nil => exact .inl rfl
  | cons C F =>
    simp only [size, List.map_cons, List.sum_cons, Nat.add_eq_zero_iff,
      List.length_eq_zero_iff] at h
    exact .inr (h.1 ▸ List.mem_cons_self)

/-! ### Unit propagation -/

/-- The literal of the first clause that has just one. -/
def findUnit (F : CNF α) : Option (Literal α) :=
  F.findSome? fun
    | [l] => some l
    | _ => none

omit [DecidableEq α] in
/-- A literal found by `findUnit` is a clause of the list. -/
theorem mem_of_findUnit (h : findUnit F = some l) : [l] ∈ F := by
  obtain ⟨C, hC, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · simp_all
  · simp at h

omit [DecidableEq α] in
/-- `findUnit` finds nothing iff there is no clause with exactly one literal. -/
theorem findUnit_eq_none : findUnit F = none ↔ ∀ l, [l] ∉ F := by
  rw [findUnit, List.findSome?_eq_none_iff]
  constructor
  · intro h l hl
    simpa using h _ hl
  · intro h C hC
    split
    · exact absurd hC (h _)
    · rfl

/-- Unit propagation with at most `n` steps. -/
def propagate : ℕ → CNF α → List (Literal α) × CNF α
  | 0, F => ([], F)
  | n + 1, F => match findUnit F with
    | none => ([], F)
    | some l => (l :: (propagate n (assign l F)).1, (propagate n (assign l F)).2)

/-- Unit propagation: the literals that were made true, and the clauses that remain. -/
def unitPropagation (F : CNF α) : List (Literal α) × CNF α :=
  propagate (size F) F

/-- A model makes the literal of every unit clause true. -/
theorem holdsLiteral_of_unit_mem (h : [l] ∈ F) (hv : Models v ↑(ofLists F)) :
    HoldsLiteral v l := by
  simpa using models_ofLists.mp hv _ h

/-- The literals found by unit propagation are entailed. -/
theorem entails_of_mem_unitPropagation (hl : l ∈ (unitPropagation F).1) :
    Entails ↑(ofLists F) {l} := by
  intro v hv
  rw [holdsClause_singleton]
  unfold unitPropagation at hl
  generalize size F = n at hl
  induction n generalizing F with
  | zero => simp [propagate] at hl
  | succ n ih =>
    rw [propagate] at hl
    split at hl
    · simp at hl
    · rename_i k hk
      have hvk := holdsLiteral_of_unit_mem (mem_of_findUnit hk) hv
      rcases List.mem_cons.mp hl with rfl | hl
      · exact hvk
      · refine ih ?_ hl
        rw [ofLists_assign]
        exact hv.restrict hvk

/-- Unit propagation preserves satisfiability. -/
theorem satisfiable_unitPropagation :
    Satisfiable (ofLists (unitPropagation F).2 : Set (Clause α)) ↔
      Satisfiable (ofLists F : Set (Clause α)) := by
  unfold unitPropagation
  generalize size F = n
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [propagate]
    split
    · rfl
    · rename_i k hk
      rw [ih, ofLists_assign]
      exact ⟨fun ⟨v, hv⟩ => ⟨_, hv.update⟩, fun ⟨v, hv⟩ =>
        ⟨v, hv.restrict (holdsLiteral_of_unit_mem (mem_of_findUnit hk) hv)⟩⟩

/-- After unit propagation no clause with a single literal is left. -/
theorem singleton_notMem_unitPropagation : [l] ∉ (unitPropagation F).2 := by
  refine findUnit_eq_none.mp ?_ l
  suffices h : ∀ n, size F ≤ n → findUnit (propagate n F).2 = none from h _ le_rfl
  intro n hn
  induction n generalizing F with
  | zero =>
    refine findUnit_eq_none.mpr fun l hl => ?_
    have : size (assign l F) < size F := size_assign_lt hl (.inl (by simp))
    omega
  | succ n ih =>
    rw [propagate]
    split
    · assumption
    · rename_i k hk
      have := size_assign_lt (l := k) (mem_of_findUnit hk) (.inl (by simp))
      exact ih (by omega)

/-! ### The solver -/

/-- A literal that occurs while its opposite does not. -/
def findPure (F : CNF α) : Option (Literal α) :=
  F.flatten.find? (·.negate ∉ F.flatten)

/-- The solver with at most `n` nested steps. The result is a list of literals to make true. -/
def dpllAux : ℕ → CNF α → Option (List (Literal α))
  | 0, F => if F = [] then some [] else none
  | n + 1, F =>
    if F = [] then some []
    else if [] ∈ F then none
    else match findUnit F <|> findPure F with
      | some l => (dpllAux n (assign l F)).map (l :: ·)
      | none => match F.flatten.head? with
        | none => none
        | some l => match dpllAux n (assign l F) with
          | some M => some (l :: M)
          | none => (dpllAux n (assign l.negate F)).map (l.negate :: ·)

/-- The valuation that makes the literals of a list true and is false elsewhere. If a variable
occurs twice, the first literal counts. -/
def valuation : List (Literal α) → α → Bool
  | [], _ => false
  | l :: M, x => if x = l.1 then l.2 else valuation M x

/-- The DPLL solver. It returns a list of literals that describes a model, or `none`. -/
def dpll (F : CNF α) : Option (List (Literal α)) :=
  dpllAux (size F) F

theorem valuation_cons (l : Literal α) (M : List (Literal α)) :
    valuation (l :: M) = Function.update (valuation M) l.1 l.2 := by
  ext x
  by_cases h : x = l.1
  · subst h; simp [valuation]
  · simp [valuation, h]

theorem models_valuation_cons {M : List (Literal α)}
    (h : Models (valuation M) ↑(ofLists (assign l F))) :
    Models (valuation (l :: M)) ↑(ofLists F) := by
  rw [valuation_cons]
  rw [ofLists_assign] at h
  exact h.update

/-- What the search returns is a model, for every bound. -/
theorem models_of_dpllAux {n : ℕ} {M : List (Literal α)} (h : dpllAux n F = some M) :
    Models (valuation M) ↑(ofLists F) := by
  induction n generalizing F M with
  | zero =>
    rw [dpllAux] at h
    split at h
    · subst F; simp [ofLists, Models]
    · simp at h
  | succ n ih =>
    rw [dpllAux] at h
    split at h
    · subst F; simp [ofLists, Models]
    split at h
    · simp at h
    split at h
    · obtain ⟨N, hN, rfl⟩ := Option.map_eq_some_iff.mp h
      exact models_valuation_cons (ih hN)
    split at h
    · simp at h
    split at h
    · rename_i N hN
      obtain rfl := Option.some.inj h
      exact models_valuation_cons (ih hN)
    · obtain ⟨N, hN, rfl⟩ := Option.map_eq_some_iff.mp h
      exact models_valuation_cons (ih hN)

/-- **Soundness of the solver**: the valuation it returns is a model. -/
theorem models_of_dpll_eq_some {M : List (Literal α)} (h : dpll F = some M) :
    Models (valuation M) ↑(ofLists F) :=
  models_of_dpllAux h

/-- A literal whose opposite does not occur can be made true. -/
theorem models_update_of_negate_notMem (hl : l.negate ∉ F.flatten) (hv : Models v ↑(ofLists F)) :
    Models (Function.update v l.1 l.2) ↑(ofLists F) := by
  rw [models_ofLists] at hv ⊢
  intro C hC
  obtain ⟨k, hk, hvk⟩ := hv C hC
  refine ⟨k, hk, ?_⟩
  by_cases he : k.1 = l.1
  · rcases eq_or_eq_negate he with rfl | rfl
    · exact holdsLiteral_update_self v _
    · exact absurd (List.mem_flatten.mpr ⟨C, hC, hk⟩) hl
  · exact (holdsLiteral_update_of_ne he).mpr hvk

/-- If the bound is at least the size, then the search finds a model of satisfiable clauses. -/
theorem isSome_dpllAux {n : ℕ} (hn : size F ≤ n)
    (hF : Satisfiable (ofLists F : Set (Clause α))) : (dpllAux n F).isSome := by
  have hnil : ∀ {G : CNF α}, Satisfiable (ofLists G : Set (Clause α)) → [] ∉ G := fun hG h =>
    not_satisfiable_of_empty_mem (Finset.mem_coe.mpr (mem_ofLists.mpr ⟨[], h, rfl⟩)) hG
  have hlt : ∀ {G : CNF α} {l : Literal α}, l ∈ G.flatten →
      size (assign l G) < size G ∧ size (assign l.negate G) < size G := by
    intro G l h
    obtain ⟨C, hC, hl⟩ := List.mem_flatten.mp h
    exact ⟨size_assign_lt hC (.inl hl), size_assign_lt hC (.inr (by simpa using hl))⟩
  induction n generalizing F with
  | zero =>
    rcases eq_nil_or_nil_mem_of_size (Nat.le_zero.mp hn) with rfl | h
    · rfl
    · exact absurd h (hnil hF)
  | succ n ih =>
    have step : ∀ {l : Literal α}, l ∈ F.flatten → ∀ {v}, Models v ↑(ofLists F) →
        HoldsLiteral v l → (dpllAux n (assign l F)).isSome := by
      intro l hl v hv hvl
      refine ih (by have := (hlt hl).1; omega) ⟨v, ?_⟩
      rw [ofLists_assign]
      exact hv.restrict hvl
    obtain ⟨v, hv⟩ := hF
    rw [dpllAux]
    split
    · rfl
    split
    · rename_i h
      exact absurd h (hnil ⟨v, hv⟩)
    split
    · rename_i l hl
      rw [Option.isSome_map]
      have hl : findUnit F = some l ∨ findPure F = some l := by
        cases hu : findUnit F with
        | none => exact .inr (by simpa [hu] using hl)
        | some k => exact .inl (by simpa [hu] using hl)
      rcases hl with hl | hl
      · have hmem := mem_of_findUnit hl
        exact step (List.mem_flatten.mpr ⟨_, hmem, by simp⟩) hv (holdsLiteral_of_unit_mem hmem hv)
      · have hpure := List.find?_some hl
        exact step (List.mem_of_find?_eq_some hl)
          (models_update_of_negate_notMem (by simpa using hpure) hv) (holdsLiteral_update_self v _)
    split
    · rename_i hne hnil' _ _ _ h
      rw [List.head?_eq_none_iff, List.flatten_eq_nil_iff] at h
      obtain ⟨C, F', rfl⟩ := List.exists_cons_of_ne_nil hne
      exact absurd (h C (by simp) ▸ List.mem_cons_self) hnil'
    · rename_i l hl
      have hmem := List.mem_of_mem_head? hl
      split
      · rfl
      · rename_i hnone
        rw [Option.isSome_map]
        by_cases hvl : HoldsLiteral v l
        · simpa [hnone] using step hmem hv hvl
        · refine ih (by have := (hlt hmem).2; omega) ⟨v, ?_⟩
          rw [ofLists_assign]
          exact hv.restrict (holdsLiteral_negate.mpr hvl)

/-- **Correctness of the solver**: it answers with a list of literals iff there is a model. -/
theorem isSome_dpll_iff :
    (dpll F).isSome ↔ Satisfiable (ofLists F : Set (Clause α)) := by
  refine ⟨fun h => ?_, isSome_dpllAux le_rfl⟩
  obtain ⟨M, hM⟩ := Option.isSome_iff_exists.mp h
  exact ⟨_, models_of_dpll_eq_some hM⟩

/-- The solver answers `none` iff there is no model. -/
theorem dpll_eq_none_iff :
    dpll F = none ↔ ¬ Satisfiable (ofLists F : Set (Clause α)) := by
  rw [← isSome_dpll_iff, Option.not_isSome_iff_eq_none]

instance (F : CNF α) : Decidable (Satisfiable (ofLists F : Set (Clause α))) :=
  decidable_of_iff _ isSome_dpll_iff

/-- Entailment is decided by calling the solver with the opposites of the literals of the clause. -/
theorem entails_iff_dpll {C : List (Literal α)} :
    Entails ↑(ofLists F) C.toFinset ↔ dpll (F ++ C.map ([·.negate])) = none := by
  rw [entails_iff, dpll_eq_none_iff]
  refine not_congr (exists_congr fun v => ?_)
  have h : ((ofLists F : Set (Clause α)) ∪ {D | ∃ l ∈ C.toFinset, D = {l.negate}}) =
      ofLists (F ++ C.map ([·.negate])) := by
    ext D
    simp only [Set.mem_union, Finset.mem_coe, mem_ofLists, Set.mem_ofPred_eq, List.mem_append,
      List.mem_map, List.mem_toFinset]
    constructor
    · rintro (⟨E, hE, rfl⟩ | ⟨l, hl, rfl⟩)
      · exact ⟨E, .inl hE, rfl⟩
      · exact ⟨_, .inr ⟨l, hl, rfl⟩, rfl⟩
    · rintro ⟨E, hE | ⟨l, hl, rfl⟩, rfl⟩
      · exact .inl ⟨E, hE, rfl⟩
      · exact .inr ⟨l, hl, rfl⟩
  rw [h]

instance (F : CNF α) (C : List (Literal α)) : Decidable (Entails ↑(ofLists F) C.toFinset) :=
  decidable_of_iff _ entails_iff_dpll.symm

end Satisfiability
