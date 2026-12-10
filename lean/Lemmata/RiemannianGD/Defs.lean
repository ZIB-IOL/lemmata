module

public import Lemmata.Riemannian.Main

@[expose] public section

/-!
# Riemannian gradient descent: the algorithm

A run of Riemannian gradient descent is a sequence of points in which each step leaves the
current point in the direction of the negative gradient: `logMap (x t) (x (t + 1))` is
`-η • grad (x t)`. On a space with an exponential map this is
`x (t + 1) = expMap (x t) (-η • grad (x t))`.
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

end Lemmata.RiemannianGD
