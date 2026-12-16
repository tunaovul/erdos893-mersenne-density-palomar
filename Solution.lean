module

public import Erdos893MersenneDensity

/-!
# Large doubling ratios in Erdős #893 have positive lower density: proof

The proof development is in `Erdos893MersenneDensity/`, and `Erdos893MersenneDensity/Proof.lean`
proves `Erdos893MersenneDensity.proof : Erdos893MersenneDensity.statement`. The type of
`Erdos893MersenneDensity.erdos_893_variants_lower_density` below is the body of
`Erdos893MersenneDensity.statement` (`Erdos893MersenneDensity/Statement.lean`), with a named
binder in place of `∀`, so the proof is that theorem. `Set.partialDensity`, `Set.lowerDensity`
and `Erdos893.f`, copied from formal-conjectures, are in `Erdos893MersenneDensity/Statement.lean`.

Comparator checks that `Erdos893MersenneDensity.erdos_893_variants_lower_density` has the same
type here as in `Challenge.lean`, that the definitions it uses agree, and that the proof uses only
`propext`, `Classical.choice` and `Quot.sound`.
-/

public section

open Erdos893

namespace Erdos893MersenneDensity

/-- **Venkat, Theorem B.** See `Challenge.lean`. -/
theorem erdos_893_variants_lower_density (R : ℝ) :
    0 < Set.lowerDensity {n : ℕ | R * (f n : ℝ) ≤ (f (2 * n) : ℝ)} :=
  proof R

end Erdos893MersenneDensity
