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

end Lemmata.RiemannianMinMax
