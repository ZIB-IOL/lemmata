module

public import Lemmata.ThreeSpaceColorBounds.Spheres.LocalProjection

/-! Correlation preservation under projection and the planar correction for a complementary block. -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Spheres
open Metric Set Filter
open Lemmata.ThreeSpaceColoring.Transfer.OAI.EuclideanFiveColor.ContinuousVectors
open scoped Topology InnerProductSpace
noncomputable section

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SeminormedAddCommGroup G] (U : Multiplicative G →* unitary (H →L[ℂ] H))

/-- A linear observation which tends to zero on small translates vanishes on the continuous projection. -/
theorem projection_observation_zero (v : H) (L : H →L[ℝ] ℂ)
    (h : Tendsto (fun a => L (op U a v)) (𝓝 0) (𝓝 0)) : L ((space U).starProjection v) = 0 := by
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε hε
  obtain ⟨r,hr,hsmall⟩ := Metric.mem_nhds_iff.mp (Metric.tendsto_nhds.mp h ε hε)
  have sub : localOrbitHull U v r ⊆ L ⁻¹' closedBall 0 ε := by
    apply closedConvexHull_min _ ((convex_closedBall _ _).linear_preimage L.toLinearMap) (isClosed_closedBall.preimage L.continuous)
    rintro _ ⟨a,ha,rfl⟩
    change dist (L (op U a v)) 0 ≤ ε
    exact le_of_lt (show dist (L (op U a v)) 0 < ε from hsmall ha)
  exact mem_closedBall_zero_iff.mp (sub (projection_in_local_hull U v hr))

/-- A commuting translation whose nearby coefficients vanish in the limit retains zero correlation after projection. -/
theorem projected_correlation_zero (v : H) (Y : unitary (H →L[ℂ] H))
    (comm : ∀ a w, (Y : H →L[ℂ] H) (op U a w) = op U a ((Y : H →L[ℂ] H) w))
    (h : Tendsto (fun a => ⟪v,(Y : H →L[ℂ] H) (op U a v)⟫_ℂ) (𝓝 0) (𝓝 0)) :
    ⟪(space U).starProjection v,(Y : H →L[ℂ] H) ((space U).starProjection v)⟫_ℂ = 0 := by
  let p := (space U).starProjection v
  have hz : ⟪v,(Y : H →L[ℂ] H) p⟫_ℂ = 0 :=
    projection_observation_zero U v (((innerSL ℂ v).comp Y.val).restrictScalars ℝ) h
  have hy : (Y : H →L[ℂ] H) p ∈ space U :=
    Lemmata.ThreeSpaceColoring.Transfer.OAI.HN3.comm_mem_space U _ comm ((space U).starProjection_apply_mem v)
  have horth := (Submodule.mem_orthogonal' _ _).mp ((space U).sub_starProjection_mem_orthogonal v) _ hy
  change ⟪v-p,(Y : H →L[ℂ] H) p⟫_ℂ = 0 at horth
  rw [inner_sub_left,hz,zero_sub,neg_eq_zero] at horth
  exact horth

/-- The factor compensating for a small translation in all complementary coordinates. -/
def correctedPlane {d : ℕ} (z : ℂ) (y b : E d) : ℂ :=
  Real.sqrt ((1-‖y+b‖^2)/(1-‖y‖^2)) • z

theorem correctedPlane_tendsto {d : ℕ} (z : ℂ) (y : E d) (hy : ‖y‖ < 1) :
    Tendsto (correctedPlane z y) (𝓝 0) (𝓝 z) := by
  have hden : 0 < 1-‖y‖^2 := by nlinarith [norm_nonneg y, mul_pos (sub_pos.mpr hy) (show 0<1+‖y‖ by positivity)]
  have hc : Continuous (correctedPlane z y) := by unfold correctedPlane; fun_prop
  simpa [correctedPlane,hden.ne'] using hc.continuousAt (x := 0) |>.tendsto

theorem correctedPlane_unit {d : ℕ} {z : ℂ} {y b : E d} (hz : z ≠ 0)
    (hunit : ‖z‖^2 + ‖y‖^2 = 1) (hb : ‖y+b‖ < 1) :
    correctedPlane z y b ≠ 0 ∧ ‖correctedPlane z y b‖^2 + ‖y+b‖^2 = 1 := by
  have hy : 0 < 1-‖y‖^2 := by nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hz)]
  have ht : 0 < 1-‖y+b‖^2 := by nlinarith [mul_pos (sub_pos.mpr hb) (show 0 < 1+‖y+b‖ by positivity)]
  have hp := Real.sqrt_pos.mpr (div_pos ht hy)
  refine ⟨smul_ne_zero hp.ne' hz, ?_⟩
  rw [correctedPlane,norm_smul,Real.norm_of_nonneg hp.le,mul_pow,Real.sq_sqrt (div_pos ht hy).le]
  rw [show ‖z‖^2 = 1-‖y‖^2 by linarith, div_mul_cancel₀ _ hy.ne']
  ring

end
end Lemmata.ThreeSpaceColorBounds.Spheres
