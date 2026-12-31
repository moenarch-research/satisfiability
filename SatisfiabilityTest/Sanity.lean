/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import Satisfiability
import Mathlib.Data.Fin.VecNotation

/-! Sanity checks: every central definition has an instance and a non-instance, the hypotheses of
the main theorems can be met, and those that look superfluous are not. -/

namespace SatisfiabilityTest

open Satisfiability

/-! ### Semantics -/

example : HoldsClause (fun x : ℕ => x == 0) {(0, true), (1, true)} := ⟨(0, true), by simp, rfl⟩
example : ¬ HoldsClause (fun x : ℕ => x == 0) {(0, false), (1, true)} := by
  simp [HoldsClause, HoldsLiteral]

/-- The empty set of clauses is satisfiable, the set of the empty clause is not. -/
example : Satisfiable (∅ : Set (Clause ℕ)) ∧ ¬ Satisfiable ({∅} : Set (Clause ℕ)) :=
  ⟨⟨fun _ => true, by simp [Models]⟩, not_satisfiable_of_empty_mem rfl⟩

/-- A clause with opposite literals is always true. -/
example (v : ℕ → Bool) : HoldsClause v {(0, true), (0, false)} := by
  cases h : v 0
  · exact ⟨(0, false), by simp, h⟩
  · exact ⟨(0, true), by simp, h⟩

/-- `restrict` keeps clauses without the variable, shortens those with the opposite literal and
drops the others. -/
example : restrict (0, true) {{(0, true), (1, true)}, {(0, false), (1, true)}, {(2, true)}} =
    ({{(1, true)}, {(2, true)}} : Set (Clause ℕ)) := by
  have h₁ : (0, true) ∉ ({(0, false), (1, true)} : Clause ℕ) := by decide
  have h₂ : (0, true) ∉ ({(2, true)} : Clause ℕ) := by decide
  have e₁ : ({(0, false), (1, true)} : Clause ℕ).erase (Literal.negate (0, true)) =
    {(1, true)} := by decide
  have e₂ : ({(2, true)} : Clause ℕ).erase (Literal.negate (0, true)) = {(2, true)} := by
    decide
  ext D
  constructor
  · rintro ⟨C, rfl | rfl | rfl, hl, rfl⟩
    · exact absurd (by decide) hl
    · exact .inl e₁
    · exact .inr e₂
  · rintro (rfl | rfl)
    · exact ⟨_, .inr (.inl rfl), h₁, e₁.symm⟩
    · exact ⟨_, .inr (.inr rfl), h₂, e₂.symm⟩

/-- `assign` does the same for lists. -/
example : assign (0, true) [[(0, true), (1, true)], [(0, false), (1, true)], [(2, true)]] =
    ([[(1, true)], [(2, true)]] : CNF ℕ) := by decide

/-! ### The parts of the solver -/

/-- The size counts the literals with repetitions, and not the clauses. -/
example : size ([[(0, true), (1, true)], [], [(0, true)]] : CNF ℕ) = 3 ∧
    size ([[], []] : CNF ℕ) = 0 := by decide

/-- The first clause with exactly one literal. -/
example : findUnit ([[(0, true), (1, true)], [(2, false)], [(3, true)]] : CNF ℕ) = some (2, false) ∧
    findUnit ([[(0, true), (1, true)], []] : CNF ℕ) = none := by decide

/-- A literal is pure if its opposite does not occur. In the first formula `0` occurs with both
signs and `1` only negatively. -/
example : findPure ([[(0, true), (1, false)], [(0, false), (1, false)]] : CNF ℕ) =
      some (1, false) ∧
    findPure ([[(0, true), (1, false)], [(0, false), (1, true)]] : CNF ℕ) = none := by decide

/-- The number bounds the steps of the propagation. Here three are possible, each because of the one
before. -/
example : let F : CNF ℕ := [[(0, false), (1, true)], [(1, false), (2, true)], [(0, true)]]
    propagate 0 F = ([], F) ∧
    propagate 1 F = ([(0, true)], [[(1, true)], [(1, false), (2, true)]]) ∧
    propagate 3 F = ([(0, true), (1, true), (2, true)], []) ∧ propagate 9 F = propagate 3 F := by
  decide

/-- With too small a bound the search says `none` without a reason. The size is always enough. -/
example : let F : CNF ℕ := [[(0, true), (1, true)], [(0, false), (1, false)]]
    dpllAux 0 F = none ∧ dpllAux 1 F = none ∧ (dpllAux (size F) F).isSome ∧
    dpllAux 0 ([] : CNF ℕ) = some [] := by decide +kernel

/-- The first literal for a variable counts, and variables without a literal are false. -/
example : let v := valuation [((0 : ℕ), true), (1, false), (0, false), (2, true)]
    [v 0, v 1, v 2, v 3] = [true, false, true, false] := by decide

/-! ### Compactness and resolution for infinite sets -/

/-- The clauses `x₀`, `¬xₙ ∨ xₙ₊₁` for all `n`, and `¬x₅`. -/
def ladder : Set (Clause ℕ) :=
  {{(0, true)}, {(5, false)}} ∪ Set.range fun n => {(n, false), (n + 1, true)}

/-- An infinite unsatisfiable set, so the completeness theorem is used beyond finite sets. -/
example : Derivable ladder ∅ := by
  refine not_satisfiable_iff_derivable.mp fun ⟨v, hv⟩ => ?_
  have h : ∀ n, v n = true := by
    intro n
    induction n with
    | zero => simpa [HoldsClause, HoldsLiteral] using hv {(0, true)} (.inl (.inl rfl))
    | succ n ih =>
      have := hv {(n, false), (n + 1, true)} (.inr ⟨n, rfl⟩)
      simpa [HoldsClause, HoldsLiteral, ih] using this
  have := hv {(5, false)} (.inl (.inr rfl))
  simp [HoldsClause, HoldsLiteral, h 5] at this

/-- Nothing can be derived from a satisfiable set that is false in its models. -/
example : ¬ Derivable {{(0, true)}} (∅ : Clause ℕ) := fun h =>
  not_satisfiable_iff_derivable.mpr h
    ⟨fun _ => true, by simp [Models, HoldsClause, HoldsLiteral]⟩

/-- `entails_iff_exists_derivable` needs a clause without opposite literals: a tautology follows
from nothing, but nothing can be derived from nothing. -/
example : Entails ∅ ({(0, true), (0, false)} : Clause ℕ) ∧
    ¬ ∃ D ⊆ ({(0, true), (0, false)} : Clause ℕ), Derivable ∅ D := by
  constructor
  · intro v _
    cases h : v 0
    · exact ⟨(0, false), by simp, h⟩
    · exact ⟨(0, true), by simp, h⟩
  · rintro ⟨D, -, h⟩
    induction h with
    | ax h => exact h
    | resolve _ _ _ _ _ ih _ => exact ih

/-- The resolution rule removes `x` from one clause and `¬x` from the other, and nothing else. -/
example : resolvent (0, true) {(0, true), (1, true)} {(0, false), (1, true)} =
      ({(1, true)} : Clause ℕ) ∧
    resolvent (0, true) {(0, true), (1, true)} {(0, false), (1, false)} =
      ({(1, true), (1, false)} : Clause ℕ) := by decide

/-- Two variables cannot be resolved away in one step: `x ∨ y` and `¬x ∨ ¬y` are satisfiable, so
the empty clause cannot be derived from them. -/
example : ¬ Derivable {{(0, true), (1, true)}, {(0, false), (1, false)}} (∅ : Clause ℕ) := fun h =>
  not_satisfiable_iff_derivable.mpr h
    ⟨fun x => x == 0, by simp [Models, HoldsClause, HoldsLiteral]⟩

/-! ### Cores, correction sets and hitting sets -/

/-- If `F` is satisfiable, it has no minimal unsatisfiable subset, and the empty set is its only
minimal correction set. -/
example {κ : Type} [DecidableEq κ] (F : Finset κ) :
    (∀ M, ¬ IsMUS (fun _ => True) F M) ∧ ∀ C, IsMCS (fun _ => True) F C ↔ C = ∅ := by
  refine ⟨fun M hM => hM.prop.2 trivial, fun C => ⟨fun h => ?_, ?_⟩⟩
  · exact Finset.subset_empty.mp
      (h.le_of_le ⟨Finset.empty_subset _, trivial⟩ (Finset.empty_subset _))
  · rintro rfl
    exact ⟨⟨Finset.empty_subset _, trivial⟩, fun _ _ _ => Finset.empty_subset _⟩

/-- The duality needs a property that passes to subsets. Let exactly the sets with an even number of
elements count as satisfiable. Then `{0}` is a minimal "unsatisfiable" subset of `{0, 1}`. But `∅`
is a minimal correction set, so the correction sets have no hitting set. -/
example : let P : Finset (Fin 2) → Prop := fun s => s.card % 2 = 0
    IsMUS P {0, 1} {0} ∧ ¬ IsMinimalHittingSet {C | IsMCS P {0, 1} C} {0} := by
  intro P
  constructor
  · unfold IsMUS Minimal
    decide +kernel
  · intro h
    have : IsMCS P {0, 1} ∅ := by
      unfold IsMCS Minimal
      decide +kernel
    obtain ⟨x, hx, -⟩ := h.prop ∅ this
    exact Finset.notMem_empty x hx

/-- A hitting set meets every set of the family. Nothing is needed for the empty family, and nothing
helps against the empty set. -/
example : let 𝓗 : Set (Finset ℕ) := {{0, 1}, {1, 2}}
    IsHittingSet 𝓗 {1} ∧ IsHittingSet 𝓗 {0, 2} ∧ ¬ IsHittingSet 𝓗 {0} ∧
    IsHittingSet (∅ : Set (Finset ℕ)) ∅ ∧ ∀ H, ¬ IsHittingSet ({∅} : Set (Finset ℕ)) H := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [IsHittingSet]

/-- The set `{0, 2}` is a minimal hitting set although `{1}` is smaller. The set `{0, 1}` is a
hitting set and not minimal. -/
example : let 𝓗 : Set (Finset ℕ) := {{0, 1}, {1, 2}}
    IsMinimalHittingSet 𝓗 {0, 2} ∧ ¬ IsMinimalHittingSet 𝓗 {0, 1} := by
  constructor
  · refine ⟨by simp [IsHittingSet], fun H hH _ x hx => ?_⟩
    simp only [IsHittingSet, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left] at hH hx
    have h1 : (1 : ℕ) ∉ H := fun h => absurd (‹H ≤ _› h) (by decide)
    rcases hx with rfl | rfl
    · exact hH.1.resolve_right h1
    · exact hH.2.resolve_left h1
  · intro h
    exact absurd (h.le_of_le (y := {1}) (by simp [IsHittingSet]) (by simp) (by simp : 0 ∈ _))
      (by decide)

/-- The extractor for an abstract property, here to contain `1` and `2`. An element is dropped if
the rest still has the property. What is in the second argument is kept. -/
example : let both : List ℕ → Bool := fun s => s.contains 1 && s.contains 2
    shrink both [] [3, 1, 2, 1] = [2, 1] ∧ shrink both [3] [1, 2] = [3, 1, 2] ∧
    shrink both [] [1, 3] = [1, 3] := by decide

/-- The extractor needs unsatisfiable input. On satisfiable input it returns the whole list. -/
example : minimalCore ([[(0, true)], [(1, true)]] : CNF ℕ) = [[(0, true)], [(1, true)]] := by
  decide +kernel

/-! ### Two literals -/

/-- The bound on the number of literals is needed: all eight clauses with three literals on three
variables are unsatisfiable together, but have no edges in the implication graph. -/
example : let S : Set (Clause (Fin 3)) := Set.range fun s : Fin 3 → Bool =>
      Finset.univ.image fun x => (x, s x)
    ¬ Satisfiable S ∧ ¬ HasCycle S := by
  intro S
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨l, hl, hvl⟩ := hv _ ⟨fun x => !v x, rfl⟩
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hl
    simp [HoldsLiteral] at hvl
  · have hedge : ∀ a b, ¬ Edge S a b := by
      rintro a b ⟨s, hs⟩
      have h₁ : (Finset.univ.image fun x => (x, s x) : Clause (Fin 3)).card = 3 := by
        rw [Finset.card_image_of_injective _ fun x y h => congrArg Prod.fst h]
        rfl
      have h₂ := Finset.card_le_two (a := a.negate) (b := b)
      simp only at hs
      rw [← hs, h₁] at h₂
      omega
    rintro ⟨x, h, -⟩
    rcases Relation.ReflTransGen.cases_head h with h | ⟨b, h, -⟩
    · simp at h
    · exact hedge _ _ h

/-- The empty clause has to be excluded. -/
example : ¬ Satisfiable ({∅} : Set (Clause ℕ)) ∧ ¬ HasCycle ({∅} : Set (Clause ℕ)) := by
  refine ⟨not_satisfiable_of_empty_mem rfl, ?_⟩
  rintro ⟨x, h, -⟩
  rcases Relation.ReflTransGen.cases_head h with h | ⟨b, h, -⟩
  · simp at h
  · exact absurd (h ▸ Finset.insert_nonempty _ _) Finset.not_nonempty_empty

/-- A pair of opposite units is a cycle. -/
example : HasCycle ({{(0, true)}, {(0, false)}} : Set (Clause ℕ)) :=
  (not_satisfiable_iff_cycle (by simp) (by simp)).mp fun ⟨v, hv⟩ => by
    have h₁ := hv {(0, true)} (.inl rfl)
    have h₂ := hv {(0, false)} (.inr rfl)
    simp only [holdsClause_singleton, HoldsLiteral] at h₁ h₂
    simp [h₁] at h₂

/-! ### Horn clauses -/

example : IsHorn ({(0, false), (1, false), (2, true)} : Clause ℕ) := by
  intro x y hx hy
  simp at hx hy
  rw [hx, hy]

example : IsHorn (∅ : Clause ℕ) ∧ ¬ IsHorn ({(0, true), (1, true)} : Clause ℕ) :=
  ⟨fun x y h => by simp at h, fun h => by simpa using h 0 1 (by simp) (by simp)⟩

/-- For Horn clauses that are satisfiable, `leastModel` is the least model. -/
example {S : Set (Clause ℕ)} (hS : ∀ C ∈ S, IsHorn C) (h : Satisfiable S) :
    IsLeast {v | Models v S} (leastModel S) :=
  ⟨models_leastModel hS h, fun _ => leastModel_le⟩

/-- The clauses `x₀`, `x₀ → x₁` and `x₂ → x₃`. -/
def facts : Set (Clause ℕ) := {{(0, true)}, {(0, false), (1, true)}, {(2, false), (3, true)}}

/-- The least model makes `x₀` and `x₁` true, and nothing else. -/
example : leastModel facts = fun x => decide (x < 2) := by
  have horn : ∀ C ∈ facts, IsHorn C := by
    rintro C (rfl | rfl | rfl) x y hx hy <;> simp at hx hy <;> rw [hx, hy]
  have model : Models (fun x => decide (x < 2)) facts := by
    rintro C (rfl | rfl | rfl) <;> decide
  refine le_antisymm (leastModel_le model) fun x => ?_
  have h := models_leastModel horn ⟨_, model⟩
  have h₀ : leastModel facts 0 = true := by
    simpa [HoldsLiteral] using h {(0, true)} (.inl rfl)
  have h₁ : leastModel facts 1 = true := by
    simpa [HoldsClause, HoldsLiteral, h₀] using h {(0, false), (1, true)} (.inr (.inl rfl))
  match x with
  | 0 => exact h₀.ge
  | 1 => exact h₁.ge
  | n + 2 => exact (decide_eq_false (by omega : ¬ n + 2 < 2)).trans_le (Bool.false_le _)

/-- The name fits only for Horn clauses that are satisfiable. For `x₀ ∨ x₁` no variable is true in
all models, so everything is false, and this is no model. Without a model everything is true. -/
example : let S : Set (Clause ℕ) := {{(0, true), (1, true)}}
    leastModel S = (fun _ => false) ∧ ¬ Models (leastModel S) S ∧
    leastModel ({∅} : Set (Clause ℕ)) = fun _ => true := by
  intro S
  have h : leastModel S = fun _ => false := by
    refine le_antisymm (fun x => ?_) fun x => Bool.false_le _
    have hv (a : ℕ) (ha : a = 0 ∨ a = 1) : Models (fun y => decide (y = a)) S := by
      rcases ha with rfl | rfl <;> simp [S, Models, HoldsClause, HoldsLiteral]
    have h₀ := leastModel_le (hv 0 (.inl rfl)) x
    have h₁ := leastModel_le (hv 1 (.inr rfl)) x
    by_cases hx : x = 0
    · subst hx; exact h₁
    · simpa [hx] using h₀
  refine ⟨h, ?_, ?_⟩
  · rw [h]; simp [S, Models, HoldsClause, HoldsLiteral]
  · funext x
    simp only [leastModel, decide_eq_true_eq]
    exact fun v hv => absurd (hv ∅ rfl) (not_holdsClause_empty v)

/-- `horn_definable_iff` needs finitely many variables. The valuations that make only finitely many
variables true are closed under conjunction. But every set of clauses that holds in all of them also
holds if all variables are true. -/
example : let K : Set (ℕ → Bool) := {v | {x | v x = true}.Finite}
    (∀ v ∈ K, ∀ w ∈ K, (fun x => v x && w x) ∈ K) ∧
      ¬ ∃ S : Set (Clause ℕ), ∀ v, Models v S ↔ v ∈ K := by
  intro K
  refine ⟨fun v hv w _ => hv.subset fun x hx => ?_, fun ⟨S, hS⟩ => ?_⟩
  · simp only [Set.mem_ofPred_eq, Bool.and_eq_true] at hx
    exact hx.1
  · have hall : (fun _ => true) ∈ K := (hS _).mp fun C hC => by
      have hu : (fun x => decide (x ∈ C.image Prod.fst)) ∈ K :=
        (C.image Prod.fst).finite_toSet.subset fun x hx => by simpa using hx
      obtain ⟨l, hl, hul⟩ := (hS _).mpr hu C hC
      have hmem : l.1 ∈ C.image Prod.fst := Finset.mem_image_of_mem _ hl
      exact ⟨l, hl, by simpa only [HoldsLiteral, hmem, decide_true] using hul⟩
    exact Set.infinite_univ (hall.subset fun x _ => rfl)

/-- The empty set of valuations is defined by a set of Horn clauses too, as the empty clause is a
Horn clause. -/
example : ∃ S : Set (Clause (Fin 2)), (∀ C ∈ S, IsHorn C) ∧
    ∀ v, Models v S ↔ v ∈ (∅ : Set (Fin 2 → Bool)) :=
  horn_definable_iff.mpr (by simp)

/-- `satisfiable_iff_nil_notMem` needs Horn clauses. Unit propagation does nothing to these four
clauses, although they are unsatisfiable. -/
example : let F : CNF ℕ := [[(0, true), (1, true)], [(0, true), (1, false)],
      [(0, false), (1, true)], [(0, false), (1, false)]]
    ¬ Satisfiable (ofLists F : Set (Clause ℕ)) ∧ [] ∉ (unitPropagation F).2 := by decide +kernel

/-- It also needs clauses without repeated literals. -/
example : let F : CNF ℕ := [[(0, true), (0, true)], [(0, false), (0, false)]]
    ¬ Satisfiable (ofLists F : Set (Clause ℕ)) ∧ [] ∉ (unitPropagation F).2 := by decide +kernel

end SatisfiabilityTest
