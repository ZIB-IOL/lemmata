module

public import Lemmata.RollingBallRegret.MinimaxStatement
public import Mathlib.Topology.MetricSpace.Bounded

/-! The quantitative oracle lower bound used in the addendum. One uniform
finite distribution is chosen before the learner, and each seed law is
independent of the instance. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Minimax
open MeasureTheory Finset

noncomputable def hardnessScale (D r : ℝ) (T m : ℕ) :=
  ((23/100:ℝ)/Real.sqrt 5)*(D-2*r)*(m*(T-1)+1 : ℕ)^(-(1/4:ℝ))

noncomputable def hardnessBound (D L r : ℝ) (T m : ℕ) :=
  let s := hardnessScale D r T m
  L*T/(2*Real.sqrt 2)*min s (s^2/r)

/-- The diameter is attained and the body contains no ball of radius
larger than the declared rolling radius. -/
def ExactGeometry {n T : ℕ} {D L r : ℝ} (e : Instance n T D L r) : Prop :=
  Metric.diam e.body.carrier = D ∧
  ∀ (v : Space n) (R : ℝ), 0 ≤ R →
    (∀ b : Space n, ‖b‖ ≤ R → v+b ∈ e.body.carrier) → R ≤ r

/-- A stronger finite-family form of the oracle-dependent input. For every
learner there is a fixed instance attaining the lower bound in expectation. -/
def OracleHardness : Prop :=
  ∀ (T m : ℕ), 0 < T → 0 < m → ∀ D L r : ℝ, 0 < L → 0 < r → 2*r < D →
    ∃ (n N : ℕ), 0 < n ∧ 0 < N ∧ ∃ e : Fin N → Instance n T D L r,
      (∀ i, ExactGeometry (e i) ∧ ∀ t < T, ‖(e i).gradient t‖ = L) ∧
      ∀ (S : Type) (ms : MeasurableSpace S) (μ : @Measure S ms) [IsProbabilityMeasure μ]
        (A : @RandomStrategy S ms n m), A.Feasible μ T D L r →
        (N:ℝ)*hardnessBound D L r T m ≤ ∑ i, expected μ A (e i) ∧
        ∃ i, hardnessBound D L r T m ≤ expected μ A (e i)

end Lemmata.RollingBallRegret.Minimax
