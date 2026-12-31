# Changelog

## 0.2.0

* The library has its own `Literal` and `Literal.negate`. Until now they came from `Std.Sat`, an internal part of Lean's standard library that moves in Lean 4.38. A literal is still a pair of a variable and a truth value, so `(x, true)` works as before.
* The translation of `Std.Sat.CNF` is in a module of its own, `Satisfiability.StdSat`.
* Tests for every definition, and docstrings for the theorems.

## 0.1.0

First version.
