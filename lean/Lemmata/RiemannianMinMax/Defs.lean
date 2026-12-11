module

public import Lemmata.Riemannian.Main

@[expose] public section

/-! # Values and best responses for a min-max problem -/

namespace Lemmata.RiemannianMinMax

variable {M N : Type*}

/-- `u` minimizes the first-variable slice at `y` on `X`, and belongs to `X`. -/
def IsMinResponse (X : Set M) (f : M → N → ℝ) (y : N) (u : M) : Prop :=
  u ∈ X ∧ ∀ x ∈ X, f u y ≤ f x y

/-- `v` maximizes the second-variable slice at `x` on `Y`, and belongs to `Y`. -/
def IsMaxResponse (Y : Set N) (f : M → N → ℝ) (x : M) (v : N) : Prop :=
  v ∈ Y ∧ ∀ y ∈ Y, f x y ≤ f x v

/-- The upper value `sup_{b ∈ Y} f(x,b)`. Value bounds use a nonempty, bounded-above image
or a maximizing witness. -/
noncomputable def upperValue (Y : Set N) (f : M → N → ℝ) (x : M) : ℝ := sSup (f x '' Y)

/-- The lower value `inf_{a ∈ X} f(a,y)`. Value bounds use a nonempty, bounded-below image
or a minimizing witness. -/
noncomputable def lowerValue (X : Set M) (f : M → N → ℝ) (y : N) : ℝ :=
  sInf ((fun a => f a y) '' X)

/-- The duality gap is the upper value at `x` minus the lower value at `y`. -/
noncomputable def dualityGap (X : Set M) (Y : Set N) (f : M → N → ℝ) (x : M) (y : N) : ℝ :=
  upperValue Y f x - lowerValue X f y

section Projected

open Lemmata.Riemannian

variable [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- One step from `x` uses an unconstrained gradient trial `z`, then projects onto `X`. -/
def IsPRGDStep (X : Set M) (g : ∀ x, T x) (η : ℝ) (x z y : M) : Prop :=
  logMap x z = -(η • g x) ∧ IsProjection X z y

/-- A projected-gradient run up to round `N` records the feasible sequence and its trials. -/
def IsPRGDRun (X : Set M) (g : ∀ x, T x) (η : ℝ) (N : ℕ) (x z : ℕ → M) : Prop :=
  x 0 ∈ X ∧ ∀ k < N, IsPRGDStep X g η (x k) (z k) (x (k + 1))

/-- The comparison fraction `min{1, η μ/ζ_R}`. The gap contracts by one minus this fraction. -/
noncomputable def prgdFraction (κ R η μ : ℝ) : ℝ := min 1 (η * μ / zeta κ R)

end Projected
end Lemmata.RiemannianMinMax
