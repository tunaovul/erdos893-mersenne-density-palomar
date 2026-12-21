# Large doubling ratios for divisors of Mersenne numbers have positive density (Erdős #893) in Lean 4: Palomar entry

A [Palomar](https://palomar-registry.org/) submission of a complete Lean 4 / Mathlib proof of
S. Venkat's theorem on [Erdős problem #893](https://www.erdosproblems.com/893). Let $\tau(m)$ be
the number of divisors of $m$ and

$$f(n) = \tau(2^1 - 1) + \tau(2^2 - 1) + \dots + \tau(2^n - 1).$$

The problem asks whether $f(2n)/f(n) \to \infty$. It is open, and this entry does not answer it.
V. Kovač and F. Luca proved that $f(2n)/f(n)$ is unbounded. Venkat proved that for every $C$ the
$n$ with $f(2n) > C f(n)$ have positive lower density. The mathematics is Venkat's. As far as we
know, this is its first Lean proof.

Submissions go through the form at https://submit.palomar-registry.org/.

## The statement

For every real $R$, the set of $n$ with $f(2n) \ge R\thinspace  f(n)$ has positive lower natural density.
`Challenge.lean` imports Mathlib only:

```lean
theorem Erdos893MersenneDensity.erdos_893_variants_lower_density (R : ℝ) :
    0 < Set.lowerDensity {n : ℕ | R * (f n : ℝ) ≤ (f (2 * n) : ℝ)}
```

Here `f` is `Erdos893.f` (`f n = ∑ k ∈ Finset.Icc 1 n, σ 0 (2^k - 1)`) from
`FormalConjectures/ErdosProblems/893.lean`, and `Set.lowerDensity` (with the abbreviation
`Set.partialDensity`) is the lower density of `FormalConjecturesForMathlib/Data/Set/Density.lean`,
both from [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
at commit `54914c8e4fcb429392af49d784274db329ae9feb`, copied in the same source form. With its
default `A = Set.univ`, `Set.lowerDensity S` is the `liminf` over $b \to \infty$ of
$\#(S \cap [0, b))/b$.

$f(0) = 0$, so $n = 0$ is always in the set, which does not change a density. For $n \ge 1$,
$f(n) \ge 1$, so the condition is exactly $f(2n)/f(n) \ge R$. For $R \le 0$ the set is all of ℕ.
The theorem implies the proposition of formal-conjectures' `erdos_893.variants.unbounded` and does
not imply the open `erdos_893`. Venkat's theorem also gives an explicit lower bound for the
density, which is not formalized here.

## Layout

- `Challenge.lean`: the definitions and the statement above, with `sorry`.
- `Solution.lean`: the same theorem, proved by `Erdos893MersenneDensity.proof`.
- `Erdos893MersenneDensity/Statement.lean`: the copied definitions and
  `Erdos893MersenneDensity.statement`.
- `Erdos893MersenneDensity/Bang2.lean`: Bang's theorem for base 2, from
  [SimonZakaria/erdos-893-lean](https://github.com/SimonZakaria/erdos-893-lean) (Apache-2.0).
- `Erdos893MersenneDensity/Proof.lean`: the proof (about 260 lines).
- `comparator.json`, `formalization.yaml`: Palomar metadata.

## The proof

Write $w(k) = \tau(2^k - 1)$.

1. Bang's theorem for base 2 (`Bang2.exists_primitive_prime`). For $m \ge 2$, $m \ne 6$, the
   number $2^m - 1$ has a primitive prime divisor $p_m$: it divides $2^m - 1$ and no
   $2^l - 1$ with $1 \le l < m$.
2. `key`. If $j \mid N$ and $S$ is a set of divisors $d$ of $N$ with $d \nmid j$, $d \ge 2$,
   $d \ne 6$, then the primes $p_d$ are distinct and coprime to $2^j - 1$, so
   $2^{|S|} w(j) \le w(N)$.
3. `w_mul`, `f_mul`. Taking $S = \lbrace j m' : m' \mid m,\ m' \ne 1\rbrace  \setminus \lbrace 6\rbrace$ gives
   $2^{\tau(m)} w(j) \le 4\thinspace  w(mj)$, and summing over $k = mj$ gives
   $2^{\tau(m)} f(x) \le 4 f(mx)$.
4. `f_chain`. With $m = 6^i \le 2^{3i}$ and $\tau(6^i) = (i + 1)^2$,
   $2^{(i+1)^2} f(n) \le 4 f(2^{3i} n)$.
5. `exists_good`. Let $K = 3(3\rho + 2)$. Every $n \ge 1$ has some $t < K$ with
   $2^\rho f(2^t n) \le f(2^{t+1} n)$. Otherwise $f(2^K n) < 2^{\rho K} f(n)$, which contradicts
   step 4.
6. `proof`. Choose $\rho$ with $2^\rho > R$. The map $n \mapsto 2^{t(n)} n$ sends
   $[1, b/2^K]$ into the set of good $n$ below $b$, and each fibre has at most $K$ elements.
   So for $b \ge 2^K$ the proportion of good $n$ below $b$ is at least $1/(K\thinspace  2^{K+1})$.

This repository is a port of [erdos893-mersenne-density-lean](https://github.com/tunaovul/erdos893-mersenne-density-lean) (Lean v4.33.1, built
against formal-conjectures) to Lean v4.35.0, Mathlib `v4.35.0` alone, and the module system. The
mathematical argument is unchanged. The changes are:

- `Erdos893.f`, `Set.partialDensity`, `Set.partialDensity_le_one` and `Set.lowerDensity` are
  copied into `Erdos893MersenneDensity/Statement.lean` instead of being imported from
  formal-conjectures, and `Statement.lean` imports Mathlib.
- The namespace is `Erdos893MersenneDensity`.
- Module headers: every file starts with `module`, uses `public import`, and opens
  `@[expose] public section`. The text of the proof is otherwise unchanged. It builds on Mathlib
  `v4.35.0` without edits.

## Checking

```text
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh     # Linux with bubblewrap, as in Palomar's CI
```

`lake comparator` accepts the solution with Lean's kernel and the bundled nanoda and con-ron
kernels, and the theorem uses exactly `propext`, `Classical.choice` and `Quot.sound`.

## What is known, and what is new here

- V. Kovač and F. Luca, *On the number of divisors of Mersenne numbers*,
  [arXiv:2506.04883](https://arxiv.org/abs/2506.04883): $f(2n)/f(n)$ is unbounded.
- S. Venkat, *Divisors of Mersenne numbers under doubling*, hexagonmath.org 2611.00366
  (2026-11-12), [doi:10.5281/zenodo.24148392](https://doi.org/10.5281/zenodo.24148392). It
  proves the multiplier inequality $f(mn) \ge 2^{\tau(m) - 2} f(n)$ and, as its Theorem B, the
  positive lower density of $\lbrace n : f(2n) > C f(n)\rbrace$, with an explicit constant. This entry formalizes that
  theorem. The preprint describes itself as primarily AI-generated.
- Lean proofs of the unbounded variant exist, among them
  [SimonZakaria/erdos-893-lean](https://github.com/SimonZakaria/erdos-893-lean), whose proof of
  Bang's theorem for base 2 this entry reuses.

A literature search on 2026-12-16 (arXiv, OpenAlex, hexagonmath.org, GitHub code, repositories
and issues, the erdosproblems.com forum) found no Lean proof of the density statement. Earlier
references and corrections are welcome.

## Provenance and AI use

An AI agent (Claude Fable 5.2) re-derived the multiplier inequality and the density argument from
a one-page brief on #893. A separate referee session then found Venkat's preprint, which already
contains both, so no new mathematics is claimed. Two AI agents (Claude Fable 5.2) wrote Lean
proofs in parallel, one given only the locked statement and one given the brief, in about 15 and
20 minutes. This entry contains the second. Claude Opus 5.5 made this port. All agents ran in
Claude Code, inside a research harness with a locked statement, kernel-checked verification and
standard axioms only. No human wrote the mathematics or the Lean proof. The human maintainer chose
the problem and approved the formal statement before any proving. See `formalization.yaml` for
details.

## References

- A. S. Bang, *Taltheoretiske Undersøgelser*, Tidsskrift for Mathematik (5) 4 (1886), 70–80,
  130–137.
- V. Kovač and F. Luca, *On the number of divisors of Mersenne numbers*, arXiv:2506.04883 (2025).
- S. Venkat, *Divisors of Mersenne numbers under doubling*, hexagonmath.org 2611.00366 (2026),
  doi:10.5281/zenodo.24148392.
- [Erdős problem #893](https://www.erdosproblems.com/893)

## Licence

Apache-2.0 (`LICENSE`). `Erdos893MersenneDensity/Bang2.lean` is ported from
[SimonZakaria/erdos-893-lean](https://github.com/SimonZakaria/erdos-893-lean) at commit
`8f372359` (Apache-2.0, copyright 2026 Zakaria Simon; licence text in
`Erdos893MersenneDensity/Bang2.LICENSE`), and its header lists the changes. The definitions
`Erdos893.f`, `Set.partialDensity` and `Set.lowerDensity` are copied from formal-conjectures
(Apache-2.0, copyright The Formal Conjectures Authors).
