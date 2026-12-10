module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Convex.Hull

@[expose] public section

/-! The exact fully-corrective Frank–Wolfe (FCFW) run of `thm:fcfw`: every atom is kept and the
correction step minimizes `f` exactly over the convex hull of the active set
(Lacoste-Julien and Jaggi 2015, Algorithms 3–4). Lemmata's `IsFCFWRun` (entry 2611.00017) is
stated for a finite vertex set; this is the same notion for an arbitrary feasible set `S`. -/
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace

/-- An exact fully-corrective Frank–Wolfe run on `S` for `f` with gradient map `g`: the active
set starts at `{x 0}`, each step adds an exact linear minimizer `s` of `⟪g (x t), ·⟫` over `S`, and
`x (t+1)` minimizes `f` over the convex hull of the new active set. -/
def IsExactFCFWRun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Set E) (f : E → ℝ) (g : E → E) (x : ℕ → E) (A : ℕ → Set E) : Prop :=
  A 0 = {x 0} ∧ ∀ t, ∃ s ∈ S, (∀ z ∈ S, ⟪g (x t), s⟫_ℝ ≤ ⟪g (x t), z⟫_ℝ) ∧
    A (t+1) = insert s (A t) ∧ x (t+1) ∈ convexHull ℝ (A (t+1)) ∧
    ∀ y ∈ convexHull ℝ (A (t+1)), f (x (t+1)) ≤ f y

end Lemmata.LinearOracleStronglyConvex.Proof
