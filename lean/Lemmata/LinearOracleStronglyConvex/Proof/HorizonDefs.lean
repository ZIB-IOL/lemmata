module

public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Definitions for `prop:horizon` (Appendix `app:horizon`): the rate of `thm:lower`
and the dyadic mixture of a horizon-indexed family of distributions. -/

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
open MeasureTheory

/-- Mixture weights `p j = 6/(π²(j+1)²)` of `prop:horizon`. -/
noncomputable def horizonWeight (j : ℕ) : ℝ := 6 / (Real.pi ^ 2 * ((j : ℝ) + 1) ^ 2)

/-- The rate `c₀ L min{D²/(T+1)², (1-αD/2)³/(α²(T+1)⁴)}` of `thm:lower` at horizon `T`. -/
noncomputable def lowerRate (c₀ L α D : ℝ) (T : ℕ) : ℝ :=
  c₀ * L * min (D ^ 2 / ((T : ℝ) + 1) ^ 2) ((1 - α * D / 2) ^ 3 / (α ^ 2 * ((T : ℝ) + 1) ^ 4))

/-- The dyadic mixture `P = ∑_j p_j 𝒟_{2^j}` of a horizon-indexed family `𝒟`. -/
noncomputable def horizonMixture {I : Type*} [MeasurableSpace I] (𝒟 : ℕ → Measure I) :
    Measure I :=
  Measure.sum fun j => ENNReal.ofReal (horizonWeight j) • 𝒟 (2 ^ j)

end Lemmata.LinearOracleStronglyConvex.Proof
