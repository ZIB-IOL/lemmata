module

public import Lemmata.LinearOracleStronglyConvex.Proof.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Tactic

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The paper assumes a Lipschitz gradient, not an independently supplied upper model. -/
theorem smooth_model (f : E → ℝ) (g : E → E) (hg : ∀ x, HasGradientAt f (g x) x)
    {L : ℝ} (hLip : ∀ x z, ‖g x-g z‖ ≤ L*‖x-z‖) (x z : E) : f z ≤ model f g L x z := by
  let d := z-x; let path := AffineMap.lineMap (k:=ℝ) x z
  let F := fun t : ℝ => t*⟪g x,d⟫_ℝ+(L/2*‖d‖^2)*t^2-f (path t)
  let G := fun t : ℝ => ⟪g x,d⟫_ℝ+(L/2*‖d‖^2)*(2*t)-⟪g (path t),d⟫_ℝ
  have hd (t : ℝ) : HasDerivAt F (G t) t := by
    have hp : HasDerivAt path d t := AffineMap.hasDerivAt_lineMap
    have hc : HasDerivAt (fun t => f (path t)) ⟪g (path t),d⟫_ℝ t := by
      simpa [Function.comp_def] using (hg (path t)).hasFDerivAt.comp_hasDerivAt (x:=t) hp
    have h := ((((hasDerivAt_id t).mul_const ⟪g x,d⟫_ℝ).add
      (((hasDerivAt_id t).pow 2).const_mul (L/2*‖d‖^2))).sub hc)
    simpa [F,G,Pi.sub_def,Pi.add_def] using h
  have hmono : MonotoneOn F (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t ht; rw [(hd t).deriv]; dsimp only [G]
    have ht₀ := (interior_subset ht).1
    have hx : path t-x=t • d := by dsimp [path,d,AffineMap.lineMap_apply]; module
    have hl := hLip (path t) x; rw [hx,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht₀] at hl
    have hCS := real_inner_le_norm (g (path t)-g x) d
    rw [inner_sub_left] at hCS
    nlinarith only [hCS,mul_le_mul_of_nonneg_right hl (norm_nonneg d)]
  have hend := hmono (show (0:ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩) zero_le_one
  simp [F,path] at hend; unfold model; change f z ≤ f x+⟪g x,d⟫_ℝ+L/2*‖d‖^2; linarith only [hend]
end Lemmata.LinearOracleStronglyConvex.Proof
