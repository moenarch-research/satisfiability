/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import Satisfiability
import Mathlib.Data.Fin.VecNotation

/-! Exhaustive checks on small formulas.

The solver is compared with the evaluation of all valuations, on all sets of clauses without
opposite literals over two variables, and on all sets of clauses with exactly two literals over
three variables. The first check is run by Lean's kernel. The checks with `#guard` are evaluated by
Lean's interpreter and are not kernel-checked proofs. -/

namespace SatisfiabilityTest

open Satisfiability

/-- All valuations of two variables. -/
def valuations₂ : List (Fin 2 → Bool) :=
  [![false, false], ![false, true], ![true, false], ![true, true]]

/-- All valuations of three variables. -/
def valuations₃ : List (Fin 3 → Bool) :=
  [false, true].flatMap fun a => [false, true].flatMap fun b => [![a, b, false], ![a, b, true]]

/-- The nine clauses over two variables without opposite literals. -/
def clauses₂ : CNF (Fin 2) :=
  [[], [(1, false)], [(1, true)], [(0, false)], [(0, false), (1, false)], [(0, false), (1, true)],
    [(0, true)], [(0, true), (1, false)], [(0, true), (1, true)]]

/-- The twelve clauses with two different variables out of three. -/
def clauses₃ : CNF (Fin 3) :=
  [((0 : Fin 3), (1 : Fin 3)), (0, 2), (1, 2)].flatMap fun p =>
    [false, true].flatMap fun a => [[(p.1, a), (p.2, false)], [(p.1, a), (p.2, true)]]

/-- The answer of the solver is right: a returned model is a model, and `none` means that no
valuation of the list is one. -/
def Correct {n : ℕ} (vs : List (Fin n → Bool)) (F : CNF (Fin n)) : Bool :=
  match dpll F with
  | some M => eval (valuation M) F
  | none => vs.all fun v => !eval v F

/-- The core returned for unsatisfiable clauses is unsatisfiable, and loses this property if any
clause is taken away. -/
def CoreCorrect {n : ℕ} (vs : List (Fin n → Bool)) (F : CNF (Fin n)) : Bool :=
  (dpll F).isSome ||
    ((vs.all fun v => !eval v (minimalCore F)) &&
      (List.range (minimalCore F).length).all fun i =>
        vs.any fun v => eval v ((minimalCore F).eraseIdx i))

/-! ### Two variables, checked by the kernel -/

example : clauses₂.sublists.length = 512 := by decide +kernel

example : clauses₂.sublists.all (Correct valuations₂) = true := by decide +kernel

example : clauses₂.sublists.all (CoreCorrect valuations₂) = true := by decide +kernel

/-- For Horn clauses, unit propagation gives the same answer as the solver. -/
example : (clauses₂.filter (· ≠ [(0, true), (1, true)])).sublists.all (fun F =>
    decide ([] ∉ (unitPropagation F).2) = (dpll F).isSome) = true := by decide +kernel

/-! ### Three variables, evaluated

A separate program counted the satisfiable sets: 95 out of 512 for two variables, and 2397 out of
4096 for three. -/

#guard clauses₃.sublists.length = 4096
#guard clauses₃.sublists.all (Correct valuations₃)
#guard clauses₃.sublists.all (CoreCorrect valuations₃)
#guard clauses₂.sublists.countP (fun F => (dpll F).isSome) = 95
#guard clauses₃.sublists.countP (fun F => (dpll F).isSome) = 2397

end SatisfiabilityTest
