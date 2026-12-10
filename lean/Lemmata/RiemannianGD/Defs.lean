module

public import Lemmata.Riemannian.Main

@[expose] public section

/-!
# Riemannian gradient descent: the algorithm, and the Moreau envelope

A run of Riemannian gradient descent is a sequence of points in which each step leaves the
current point in the direction of the negative gradient: `logMap (x t) (x (t + 1))` is
`-η • grad (x t)`. On a space with an exponential map this is
`x (t + 1) = expMap (x t) (-η • grad (x t))`.

The Moreau envelope of a function is the value of its proximal problem, as a function of the
point.
-/

namespace Lemmata.RiemannianGD

open Lemmata.Riemannian

universe u v

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- **Riemannian gradient descent.** The sequence `x` is a run of gradient descent with step
size `η` for the field `grad` if `logMap (x t) (x (t + 1)) = -η • grad (x t)` for all `t`. For a
field of subgradients this is the subgradient method. -/
def IsRGDRun (grad : ∀ x, T x) (η : ℝ) (x : ℕ → M) : Prop :=
  ∀ t, logMap (x t) (x (t + 1)) = -(η • grad (x t))

omit [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] in
/-- **The Moreau envelope** of `f` on `X` with parameter `η`: the infimum over `z ∈ X` of
`f(z) + d(z, x)² / (2η)`. If `x` has a proximal point, the infimum is attained there. -/
noncomputable def moreauEnvelope (X : Set M) (f : M → ℝ) (η : ℝ) (x : M) : ℝ :=
  ⨅ z : X, (f z + dist (z : M) x ^ 2 / (2 * η))

end Lemmata.RiemannianGD
