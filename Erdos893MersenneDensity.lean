module

public import Erdos893MersenneDensity.Statement
public import Erdos893MersenneDensity.Proof

/-!
# Large doubling ratios in Erdős #893 have positive lower density

`Erdos893MersenneDensity.statement`: with `f(n) = ∑_{1 ≤ k ≤ n} τ(2^k - 1)`, for every real `R`
the set of `n` with `f(2n) ≥ R · f(n)` has positive lower natural density.
`Erdos893MersenneDensity.proof` in `Erdos893MersenneDensity/Proof.lean` is its proof.
-/
