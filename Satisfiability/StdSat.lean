/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Satisfiability.Dpll
public import Std.Sat.CNF

/-!
# Formulas of Lean's standard library

Lean's standard library has formulas in conjunctive normal form, `Std.Sat.CNF`, for the tactic
`bv_decide`. This file translates them, and proves that satisfaction means the same there and here.
No other file depends on that part of the standard library, which is internal and changes often.
-/

@[expose] public section

namespace Satisfiability

universe u

variable {α : Type u} [DecidableEq α]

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

/-- The solver decides satisfiability for formulas of Lean's standard library. -/
theorem dpll_ofStd_eq_none_iff {F : Std.Sat.CNF α} : dpll (ofStd F) = none ↔ F.Unsat := by
  rw [dpll_eq_none_iff, unsat_iff_not_satisfiable]

end Satisfiability
