/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import Satisfiability

/-!
# Who comes to dinner?

You plan a dinner and there are wishes:

1. Dora or Emil should come, because one of them brings the dessert.
2. If Dora comes, Fritz has to come too: he drives her.
3. If Emil comes, Fritz has to come too, for the same reason.
4. Fritz and Greta have quarrelled. They cannot both come.
5. Greta must come. It is her birthday.
6. If Greta comes, Henry comes too.

Can all wishes be fulfilled? One could try every guest list. With five people there are 32, and each
further person doubles the number. Timetables, circuits and product configurations lead to the same
kind of question with thousands of yes-or-no decisions. This is the problem of **satisfiability**.

The usual form for it is a list of **clauses**. A clause says that at least one of several things is
the case, each of the form "`x` comes" or "`x` does not come". "If Dora comes, Fritz comes" becomes
"Dora does not come, or Fritz comes".
-/

namespace SatisfiabilityTest.Tour

open Satisfiability

inductive Guest | dora | emil | fritz | greta | henry
  deriving DecidableEq, Repr

open Guest

abbrev yes (x : Guest) : Std.Sat.Literal Guest := (x, true)
abbrev no (x : Guest) : Std.Sat.Literal Guest := (x, false)

/-- The six wishes, in the order of the list. -/
def wishes : CNF Guest :=
  [[yes dora, yes emil], [no dora, yes fritz], [no emil, yes fritz],
    [no fritz, no greta], [yes greta], [no greta, yes henry]]

/-!
# A program that is right in both cases

The library contains a small solver, `dpll`. It follows what is forced: Greta must come, so Fritz
must stay at home, so Dora and Emil must too. If a person occurs only as "comes" or only as "does
not come", this is decided at once. When nothing else is left, the solver tries one possibility and,
if that fails, the other one. The answer is a list of decisions, or `none`.
-/

/-- All six wishes together: there is no guest list. -/
example : dpll wishes = none := by decide +kernel

/-- Without the birthday wish there is one. Fritz and Dora come, and Greta does not. -/
example : dpll (wishes.eraseIdx 4) = some [no greta, yes fritz, yes dora] := by
  decide +kernel

/-!
Two theorems say that the answers can be trusted, for every list of clauses. If the solver returns a
list, it describes a solution, in which everybody who is not mentioned stays at home. The answer is
`none` exactly if there is no solution.
-/

example {α : Type} [DecidableEq α] {F : CNF α} {M : List (Std.Sat.Literal α)}
    (h : dpll F = some M) : Models (valuation M) (ofLists F : Set (Clause α)) :=
  models_of_dpll_eq_some h

example {α : Type} [DecidableEq α] {F : CNF α} :
    dpll F = none ↔ ¬ Satisfiable (ofLists F : Set (Clause α)) :=
  dpll_eq_none_iff

/-!
# A "no" with reasons

A guest list can be checked by anybody. But how do you explain that there is none? There is a single
rule of reasoning that is enough, called **resolution**. From "`A` or `x`" and "`B` or not `x`" it
infers "`A` or `B`". One applies it again and again, until nothing is left but the empty clause,
which cannot be true.

In the figure, D stands for "Dora comes", `¬` for "not" and `∨` for "or".

```figure
a (0,0) "D ∨ E"
b (1,0) "¬D ∨ F"
ab (0.5,1) "E ∨ F"
c (1.5,1) "¬E ∨ F"
abc (1,2) "F"
d (2,2) "¬F ∨ ¬G"
e (1.5,3) "¬G"
f (2.5,3) "G"
n (2,4) "nothing left" .mark
a -> ab
b -> ab
ab -> abc
c -> abc
abc -> e
d -> e
e -> n
f -> n
caption: Four steps of resolution show that the first five wishes contradict each other. The clauses
without an incoming arrow are the wishes 1 to 5, from left to right.
```

For every set of clauses without a solution there is such a derivation. This is true even for
infinitely many clauses.
-/

example {α : Type} [DecidableEq α] {S : Set (Clause α)} :
    ¬ Satisfiable S ↔ Derivable S ∅ :=
  not_satisfiable_iff_derivable

/-!
# Which wishes are to blame?

Henry has nothing to do with the problem. The first five wishes contradict each other, and if one
drops any one of them, the rest can be fulfilled. Such a set is a **minimal unsatisfiable core**.
`minimalCore` finds one:
-/

example : minimalCore wishes = wishes.take 5 := by decide +kernel

/-- Dropping one of the five wishes is enough, whichever it is. -/
example : ∀ i < 5, (dpll (wishes.eraseIdx i)).isSome := by decide +kernel

/-!
In general a problem can have several cores, and then one has to give up something from each. There
is an exact relation between the cores and the **corrections**, the smallest sets of wishes whose
removal makes the rest possible. (Here "smallest" means that no part of the set is enough.)

* A core is a smallest set that shares a wish with every correction.
* A correction is a smallest set that shares a wish with every core.

So from all corrections one gets all cores, and the other way round. The theorem holds for every
property `P` of finite sets that passes to subsets, as "can be fulfilled" does:
-/

example {κ : Type} [DecidableEq κ] {P : Finset κ → Prop} {F M : Finset κ}
    (hP : ∀ ⦃s t⦄, s ⊆ t → P t → P s) :
    IsMUS P F M ↔ IsMinimalHittingSet {C | IsMCS P F C} M :=
  isMUS_iff_isMinimalHittingSet hP

/-!
# Short clauses lead round in a circle

No wish on our list names more than two people. For such lists the contradiction has a special
form. Read each clause as an arrow: "not Dora, or Fritz" says that Dora leads to Fritz, and also
that without Fritz there is no Dora. Follow the arrows from Greta:

```figure
g (0,0) "Greta" .accent
nf (1,0) "no Fritz"
nd (2,0) "no Dora"
e (2,1) "Emil"
f (1,1) "Fritz"
ng (0,1) "no Greta" .accent
g -> nf
nf -> nd
nd -> e
e -> f
f -> ng
ng -> g
caption: Greta leads to her own absence, and since she must come, her absence leads back to Greta.
```

If a circle goes through a statement and its opposite, there is no solution. The theorem says that
this is the only way to fail, if no clause is empty and none has more than two parts.
-/

example {α : Type} [DecidableEq α] {S : Set (Clause α)} (hne : ∅ ∉ S)
    (hS : ∀ C ∈ S, C.card ≤ 2) : ¬ Satisfiable S ↔ HasCycle S :=
  not_satisfiable_iff_cycle hne hS

/-!
With three parts per clause no such simple criterion is known.

# Ten guests on nine chairs

That ten guests do not fit on nine chairs is clear to every child. Written as clauses, it becomes a
hard problem: "guest 1 sits on chair 1 or on chair 2 or …", and "guests 1 and 2 do not both sit on
chair 1", and so on. A solver sees only the clauses and does not know that it could count.

A proof can count. So the library answers the question for all numbers of guests and chairs at once,
and then says what the solver would answer, without running it.
-/

example {m n : ℕ} :
    Satisfiable (ofLists (pigeonhole m n) : Set (Clause (Fin m × Fin n))) ↔ m ≤ n :=
  satisfiable_pigeonhole_iff

example : dpll (pigeonhole 10 9) = none := dpll_pigeonhole_eq_none_iff.mpr (by decide)

/-!
In 1985 Haken proved that resolution needs a number of steps here that grows exponentially with the
number of chairs. That theorem is not part of this library.
-/

end SatisfiabilityTest.Tour
