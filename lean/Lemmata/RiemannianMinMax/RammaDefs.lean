module

public import Lemmata.RiemannianMinMax.AbsoluteDefs

@[expose] public section

namespace Lemmata.RiemannianMinMax

open Lemmata.Riemannian Lemmata.RiemannianAcceleration

variable {M N : Type*} [MetricSpace M] [MetricSpace N]

/-- The proximal payoff for the outer envelope. The center need not be feasible. -/
noncomputable def primalProxPayoff (f : M → N → ℝ) (γ : ℝ) (c : M) (x : M) (y : N) : ℝ :=
  f x y + dist x c ^ 2 / (2 * γ)

/-- The innermost payoff, with an additional proximal penalty for maximizing. -/
noncomputable def nestedProxPayoff (f : M → N → ℝ) (γ η : ℝ) (c : M) (d : N) (x : M) (y : N) : ℝ :=
  primalProxPayoff f γ c x y - dist y d ^ 2 / (2 * η)

variable {T : M → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  [GeodesicSpace M T]

/-- The acceleration weights and geometry, before recording the accuracy of the
subproblem outputs. The two levels of RAMMA share this relation. -/
def IsRiemaconSCFrame (X : Set M) (γ μ D ξ : ℝ) (N : ℕ) (x y : ℕ → M) (w : ∀ k, T (y k)) : Prop :=
  x 0 ∈ X ∧ w 0 = 0 ∧ ∀ k < N,
    let K := riemaconSCCondition γ μ
    let c := riemaconSCGrowth ξ K
    logMap (y k) (x (k + 1)) = (ξ * c / (1 + ξ * c)) • radialClip D (w k) ∧
      w (k + 1) = moveDual (x (k + 1)) (y (k + 1)) (riemaconSCMirror K c
        (moveDual (y k) (x (k + 1)) (radialClip D (w k))) (logMap (x (k + 1)) (y (k + 1))))

end Lemmata.RiemannianMinMax
