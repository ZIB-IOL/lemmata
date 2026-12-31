module

public import Lemmata.RollingBallRegret.Statement

/-!
# Statement: geometric corrections (explicit algorithm, constant 72)

The geometric algorithm makes certified plays against
every body and fixed oracle consistent with the observed replies, at most `m`
calls per round, adaptive convex losses with subgradients bounded by `L`.
-/

@[expose] public section
namespace Lemmata.RollingBallRegret

/-- Theorem 1 of the geometric-corrections note: the regret bound
`72 L [D√T + min{Δ T^{3/4} m^{-1/4}, (Δ²/r)√(T/m)}]`, `Δ = D - 2r`. -/
def GeometricBound : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (a : Space n) (D L r : ℝ), 0 < L → 0 < r → 2 * r ≤ D →
    ∀ T m : ℕ, 0 < T → 0 < m →
      ∃ A : Strategy (Space n) m,
        A.Certified a D r ∧ A.Guarantees a D L r T (72 * rate D L r T m)

end Lemmata.RollingBallRegret
