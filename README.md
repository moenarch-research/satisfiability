# satisfiability

[![CI](https://github.com/moenarch-research/satisfiability/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/satisfiability/actions/workflows/ci.yml)

Propositional satisfiability: a verified DPLL solver, resolution, minimal unsatisfiable cores, Horn formulas and 2-SAT, in Lean 4 on top of Mathlib.

**[Tour with examples](https://moenarch-research.github.io/satisfiability/)** · [all definitions and theorems](https://moenarch-research.github.io/satisfiability/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`Satisfiability.Basic`](Satisfiability/Basic.lean) | literals, clauses, satisfiability and entailment |
| [`Satisfiability.Dpll`](Satisfiability/Dpll.lean) | unit propagation and pure literals; a DPLL solver that returns a model or `none`, with proofs of both answers; satisfiability and entailment become usable with `decide` |
| [`Satisfiability.Compactness`](Satisfiability/Compactness.lean) | a set of clauses is satisfiable iff its finite subsets are |
| [`Satisfiability.Resolution`](Satisfiability/Resolution.lean) | resolution is sound and refutation-complete, for finite and infinite sets of clauses; every clause that follows contains one that can be derived, unless it has opposite literals |
| [`Satisfiability.Core`](Satisfiability/Core.lean) | minimal unsatisfiable subsets, maximal satisfiable subsets and minimal correction sets; the hitting set duality; a function that shrinks an unsatisfiable list of clauses to a minimal one |
| [`Satisfiability.Horn`](Satisfiability/Horn.lean) | the least model of a set of Horn clauses; the sets of valuations that Horn clauses define are those closed under conjunction; unit propagation decides Horn formulas |
| [`Satisfiability.TwoSat`](Satisfiability/TwoSat.lean) | clauses with at most two literals are unsatisfiable iff the implication graph has a cycle through a variable and its negation |
| [`Satisfiability.StdSat`](Satisfiability/StdSat.lean) | translation of the formulas of Lean’s standard library, `Std.Sat.CNF`; satisfaction means the same |
| [`Satisfiability.Pigeonhole`](Satisfiability/Pigeonhole.lean) | the pigeonhole formulas and when they are satisfiable |

For example:

```lean
theorem dpll_eq_none_iff :
    dpll F = none ↔ ¬ Satisfiable (ofLists F : Set (Clause α))

theorem models_of_dpll_eq_some {M : List (Literal α)} (h : dpll F = some M) :
    Models (valuation M) ↑(ofLists F)

theorem not_satisfiable_iff_derivable : ¬ Satisfiable S ↔ Derivable S ∅

theorem isMUS_iff_isMinimalHittingSet (hP : ∀ ⦃s t⦄, s ⊆ t → P t → P s) :
    IsMUS P F M ↔ IsMinimalHittingSet {C | IsMCS P F C} M
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "Satisfiability"
git = "https://github.com/moenarch-research/satisfiability"
rev = "v0.2.0"
```

Then `import Satisfiability`, or a single module. Version 0.2.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

The solver is a plain DPLL procedure: unit propagation, elimination of pure literals, and splitting on the first literal of the formula. It has no clause learning, no watched literals and no heuristics, and it is meant for small formulas. Lean’s `bv_decide` is the tool for large ones. There is no reader for DIMACS files.

Formulas are in conjunctive normal form. The translation of arbitrary formulas to clauses is not covered.

Nothing is proved about running times or about the length of proofs. In particular, the lower bound of Haken for resolution proofs of the pigeonhole formulas is not formalised.

The theorem on 2-SAT characterises unsatisfiability by a cycle. A linear-time algorithm that finds the cycle is not given.

The hitting set duality is proved for every property of finite sets that passes to subsets. An algorithm that lists all minimal unsatisfiable subsets is not given.

## Related work

* Lean itself contains `bv_decide`, which calls a fast external solver and checks its certificate with a verified checker. `Satisfiability.StdSat` translates the formulas that it uses.
* [cslib-community/cslib-frontier](https://github.com/cslib-community/cslib-frontier) has a DPLL solver that returns a model or a certificate, a linear-time algorithm for 2-SAT, Horn formulas, and much on the length of resolution proofs, including Haken’s lower bound for the pigeonhole formulas.
* [siddhartha-gadgil/Saturn](https://github.com/siddhartha-gadgil/Saturn) has a solver that returns a solution or a resolution tree. [karankashyap04/verified-sat-solver](https://github.com/karankashyap04/verified-sat-solver) and [TwoFX/lean-dpll](https://github.com/TwoFX/lean-dpll) (for Lean 3) are further DPLL solvers.
* [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) has soundness and completeness of resolution for finitely many variables. [google-deepmind/formal-papers-2026](https://github.com/google-deepmind/formal-papers-2026) has the hitting set duality for sets of clauses.

Here completeness of resolution and compactness are proved for infinite sets of clauses as well, and the hitting set duality for every property that passes to subsets. A verified extraction of a minimal core is included.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

The tests compare the solver with the evaluation of all valuations. They do this for all 512 sets of clauses without opposite literals over two variables, including the empty clause, and for all 4096 sets of clauses with exactly two literals over three variables. The first group is checked by Lean’s kernel. The second group uses `#guard`, so it is evaluated and not checked by the kernel. The numbers of satisfiable sets agree with those of a separate program.

## References

* A. Biere, M. Heule, H. van Maaren and T. Walsh (eds.), *Handbook of Satisfiability*, IOS Press (2009)
* U. Schöning, *Logic for Computer Scientists*, Birkhäuser (1989)
* M. Davis and H. Putnam, *A computing procedure for quantification theory*, Journal of the ACM 7 (1960)
* M. Davis, G. Logemann and D. Loveland, *A machine program for theorem-proving*, Communications of the ACM 5 (1962)
* J. A. Robinson, *A machine-oriented logic based on the resolution principle*, Journal of the ACM 12 (1965)
* C.-T. Lee, *A completeness theorem and a computer program for finding theorems derivable from given axioms*, dissertation, University of California, Berkeley (1967)
* R. Reiter, *A theory of diagnosis from first principles*, Artificial Intelligence 32 (1987)
* M. H. Liffiton and K. A. Sakallah, *Algorithms for computing minimal unsatisfiable subsets of constraints*, Journal of Automated Reasoning 40 (2008)
* J. C. C. McKinsey, *The decision problem for some classes of sentences without quantifiers*, Journal of Symbolic Logic 8 (1943)
* A. Horn, *On sentences which are true of direct unions of algebras*, Journal of Symbolic Logic 16 (1951)
* W. F. Dowling and J. H. Gallier, *Linear-time algorithms for testing the satisfiability of propositional Horn formulae*, Journal of Logic Programming 1 (1984)
* M. R. Krom, *The decision problem for a class of first-order formulas in which all disjunctions are binary*, Zeitschrift für mathematische Logik und Grundlagen der Mathematik 13 (1967)
* B. Aspvall, M. F. Plass and R. E. Tarjan, *A linear-time algorithm for testing the truth of certain quantified Boolean formulas*, Information Processing Letters 8 (1979)
* A. Haken, *The intractability of resolution*, Theoretical Computer Science 39 (1985)

## Origin

Written for moenarch-research.

## Licence

[Apache 2.0](LICENSE)
