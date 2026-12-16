/-
`Set.partialDensity` and `Set.lowerDensity` below are copied verbatim from
google-deepmind/formal-conjectures, commit 54914c8e4fcb429392af49d784274db329ae9feb,
`FormalConjecturesForMathlib/Data/Set/Density.lean`, and `Erdos893.f` from
`FormalConjectures/ErdosProblems/893.lean` at the same commit
(Copyright 2025 The Formal Conjectures Authors, Apache License 2.0).
-/
module

public import Mathlib

/-!
# Large doubling ratios in Erdős Problem #893 have positive lower density: statement

Let `τ(m)` be the number of divisors of `m` and `f(n) = τ(2¹ - 1) + τ(2² - 1) + ⋯ + τ(2ⁿ - 1)`.
Erdős Problem #893 asks whether `f(2n)/f(n) → ∞`. Kovač and Luca (arXiv:2506.04883) proved that
`f(2n)/f(n)` is unbounded. S. Venkat (*Divisors of Mersenne numbers under doubling*,
hexagonmath.org 2611.00366, Theorem B) proved more:

* `Erdos893MersenneDensity.erdos_893_variants_lower_density`: for every real `R`, the set of `n`
  with `f(2n) ≥ R · f(n)` has positive lower natural density.

## Conventions

* `Erdos893.f` is the definition of google-deepmind/formal-conjectures,
  `FormalConjectures/ErdosProblems/893.lean` (commit 54914c8e), with `σ 0` for `τ`.
  `Set.lowerDensity S` is the definition of `FormalConjecturesForMathlib/Data/Set/Density.lean`
  at the same commit: with the default `A = Set.univ`, the `liminf` over `b → ∞` of
  `#(S ∩ [0, b)) / b`, through the abbreviation `Set.partialDensity`. The definitions are restated
  here in the same source form because a Challenge may import only Mathlib. Comparator checks that
  they are the same terms as the copies used by the proof.
* `f 0 = 0`, so `n = 0` is always in the set; one point does not change a density. For `n ≥ 1`,
  `f n ≥ 1`, so the condition is exactly `f(2n)/f(n) ≥ R`, with no division. For `R ≤ 0` the set
  is all of ℕ, so the content is for large `R`.
* The theorem implies the proposition of formal-conjectures' `Erdos893.erdos_893.variants.unbounded`
  (`f(2n)/f(n)` is unbounded). It does not imply the open `Erdos893.erdos_893`
  (`f(2n)/f(n) → ∞`).
* Written with `∀` in place of the named binder, the type is the body of the proposition
  `Erdos893MersenneDensity.statement` in `Erdos893MersenneDensity/Statement.lean`, which the proof
  development proves.
-/

@[expose] public section

open Filter

namespace Set

/--
Given a set `S` and an element `b` in an order `β`, where all intervals bounded above are finite,
we define the partial density of `S` (relative to a set `A`) to be the proportion of elements in
`{x ∈ A | x < b}` that lie in `S ∩ A`.

This definition was inspired from https://github.com/b-mehta/unit-fractions
-/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/--
Given a set `S` in an order `β`, where all intervals bounded above are finite, we define the lower
density of `S` (relative to a set `A`) to be the liminf of the partial densities of `S`
(relative to `A`) for `b → ∞`.
-/
noncomputable def lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.liminf fun (b : β) ↦ S.partialDensity A b

end Set

open Finset
open scoped ArithmeticFunction.sigma

namespace Erdos893

/--
Definition of function $f(n) := \sum_{1\leq k\leq n}\tau(2^k-1)$.
Here $\tau$ is the divisor counting function, which is `σ 0` in mathlib.
-/
def f (n : ℕ) : ℕ :=  ∑ k ∈ Finset.Icc 1 n, σ 0 (2^k - 1)

end Erdos893

namespace Erdos893MersenneDensity

open Erdos893

/-- **Venkat, Theorem B.** For every real `R`, the set of `n` with `f(2n) ≥ R · f(n)` has
positive lower natural density. -/
theorem erdos_893_variants_lower_density (R : ℝ) :
    0 < Set.lowerDensity {n : ℕ | R * (f n : ℝ) ≤ (f (2 * n) : ℝ)} := by
  sorry

end Erdos893MersenneDensity
