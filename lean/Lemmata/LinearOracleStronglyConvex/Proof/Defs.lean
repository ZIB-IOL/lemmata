module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! Definitions shared by the statement-only challenge and the proofs.
`Supports` uses maximization, i.e. the manuscript's `LMO (-p)`. -/
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `S` is `α`-strongly convex in the ball convention of the paper (Definition 2.1): for
`x, z ∈ S` and `θ ∈ [0, 1]`, the closed ball of radius `(α/2) θ(1-θ) ‖x - z‖²` around
`(1-θ) x + θ z` lies in `S`. For convex sets this is `(α/2, 2)`-uniform convexity
(`uc_two_iff_curved`). -/
def Curved (S : Set E) (α : ℝ) : Prop :=
  ∀ x ∈ S, ∀ z ∈ S, ∀ θ ∈ Set.Icc (0:ℝ) 1,
    Metric.closedBall ((1-θ) • x + θ • z) (α/2*θ*(1-θ)*‖x-z‖^2) ⊆ S

/-- `x` is a support point of `S` in direction `n`: a point of `S` that maximizes `⟪n, ·⟫`
over `S`, i.e. a linear minimizer in direction `-n`. -/
def Supports (S : Set E) (n x : E) : Prop := x ∈ S ∧ ∀ z ∈ S, ⟪n,z⟫_ℝ ≤ ⟪n,x⟫_ℝ

/-- The quadratic model `f(x) + ⟪g(x), z - x⟫ + (L/2) ‖z - x‖²` of `f` at `x` with gradient map
`g`. `f z ≤ model f g L x z` is the upper bound from `L`-smoothness, and
`model f g μ x z ≤ f z` is `μ`-strong convexity in first-order form. -/
noncomputable def model (f : E → ℝ) (g : E → E) (L : ℝ) (x z : E) : ℝ :=
  f x + ⟪g x,z-x⟫_ℝ + L/2*‖z-x‖^2

/-- The projection objective `q_y(x) = ‖x - y‖²/2`. -/
noncomputable def qval (y x : E) : ℝ := ‖x-y‖^2 / 2

/-- Weighted Minkowski average used to construct the lifted set before scaling. -/
def mixSet (η : ℝ) (S P : Set E) : Set E :=
  {z | ∃ x ∈ S, ∃ y ∈ P, z = η • x + (1-η) • y}

/-- Water-level left side on the horizontal block, in the variable `v = 1/ℓ²`. -/
noncomputable def water {d : ℕ} (p w : Fin d → ℝ) (a v : ℝ) : ℝ :=
  ∑ i, max (p i ^ 2 * v - a^2 * w i ^ 2) 0
end Lemmata.LinearOracleStronglyConvex.Proof
