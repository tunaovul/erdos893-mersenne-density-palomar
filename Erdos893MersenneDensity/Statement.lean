/-
`Set.partialDensity`, `Set.partialDensity_le_one` and `Set.lowerDensity` below are copied
verbatim from google-deepmind/formal-conjectures, commit
54914c8e4fcb429392af49d784274db329ae9feb, `FormalConjecturesForMathlib/Data/Set/Density.lean`,
and `Erdos893.f` from `FormalConjectures/ErdosProblems/893.lean` at the same commit
(Copyright 2025 The Formal Conjectures Authors, Apache License 2.0).
-/
module

public import Mathlib

/-!
# Large doubling ratios in Erdős #893 have positive lower density: statement

Let `f(n) = ∑_{1 ≤ k ≤ n} τ(2^k - 1)`, where `τ` counts divisors. For every real `R`, the set of
`n` with `f(2n) ≥ R · f(n)` has positive lower natural density. This is strictly stronger than
formal-conjectures' `erdos_893.variants.unbounded` (Kovač–Luca: `f(2n)/f(n)` is unbounded).

The mathematics is Theorem B of S. Venkat, *Divisors of Mersenne numbers under doubling*,
hexagonmath.org 2611.00366 (2026-11-12), building on V. Kovač and F. Luca, *On the number of
divisors of Mersenne numbers*, arXiv:2506.04883.

The definitions are copied from formal-conjectures because this development imports Mathlib
only. `Set.lowerDensity S` (default `A = Set.univ`) is the `liminf` over `b → ∞` of
`#(S ∩ [0, b)) / b`.

Edge cases: `f 0 = 0`, so `n = 0` is always in the set (one point does not change a density).
For `R ≤ 0` the set is all of ℕ and the statement is trivially true; the content is for large
`R`. For `n ≥ 1`, `f n ≥ 1`, so the condition is exactly `f(2n)/f(n) ≥ R`.
-/

@[expose] public section

open Filter

open scoped Topology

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

theorem partialDensity_le_one {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : S.partialDensity A b ≤ 1 := by
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact mod_cast Set.ncard_le_ncard <| Set.inter_subset_inter_left _ inter_subset_right

/--
Given a set `S` in an order `β`, where all intervals bounded above are finite, we define the lower
density of `S` (relative to a set `A`) to be the liminf of the partial densities of `S`
(relative to `A`) for `b → ∞`.
-/
noncomputable def lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.liminf fun (b : β) ↦ S.partialDensity A b

end Set

open Filter Finset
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

/-- For every real `R`, the `n` with `f(2n) ≥ R f(n)` have positive lower natural density. -/
def statement : Prop :=
  ∀ R : ℝ, 0 < Set.lowerDensity {n : ℕ | R * (f n : ℝ) ≤ (f (2 * n) : ℝ)}

end Erdos893MersenneDensity
