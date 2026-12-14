module

public import Lemmata.LinearOracleStronglyConvex.Proof.DualOptimum
public import Mathlib.Tactic

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inball controls the angle of each actual halfspace optimum, uniformly in the target. -/
theorem opt_angle {S : Set E} {atom : E → E} (ho : SupportOracle S atom)
    {y c u p : E} {ℓ r D h : ℝ} (hu : ‖u‖=1) (hy : y-c=ℓ • u) (hr : 0 < r) (hh : 0 < h)
    (hball : Metric.closedBall c r ⊆ S) (hD : ∀ v ∈ S, ‖v-c‖ ≤ D)
    (he : p=halfProj u h (y-atom p)) : ‖p‖ ≤ D/r*⟪u,p⟫_ℝ := by
  let v := atom p; let b := ⟪u,p⟫_ℝ; let δ := max (h-⟪u,y-v⟫_ℝ) 0
  have hmem : p ∈ halfSet u h := he ▸ half_proj_mem hu h (y-atom p)
  have hb : 0 < b := hh.trans_le hmem
  have hbn : b ≤ ‖p‖ := by simpa [b,hu] using real_inner_le_norm u p
  have hn := hb.trans_le hbn
  let n := ‖p‖⁻¹ • p
  have hunit : ‖n‖=1 := by simp [n,norm_smul,hn.ne']
  have hk : c+r • n ∈ S := by
    apply hball; rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,hunit,
      Real.norm_eq_abs,abs_of_nonneg hr.le,mul_one]
  have hs := (ho p).2 _ hk
  have hid : ⟪p,n⟫_ℝ=‖p‖ := by
    dsimp [n]; rw [real_inner_smul_right,real_inner_self_eq_norm_sq]; field_simp
  rw [inner_add_right,real_inner_smul_right,hid] at hs
  change ⟪p,c⟫_ℝ+r*‖p‖ ≤ ⟪p,v⟫_ℝ at hs
  change p=y-v+δ • u at he
  have hv : v-c=(ℓ+δ) • u-p := by rw [he,add_smul,← hy]; abel
  have k₁ : r*‖p‖ ≤ (ℓ+δ)*b-‖p‖^2 := by
    have he' : r*‖p‖ ≤ ⟪p,v-c⟫_ℝ := by rw [inner_sub_right]; linarith
    rwa [hv,inner_sub_right, real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_comm u p] at he'
  have k₂ := (real_inner_le_norm u (v-c)).trans (by simpa [hu] using hD v (ho p).1)
  rw [hv,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu,one_pow,mul_one] at k₂
  change ℓ+δ-b ≤ D at k₂
  have hg := mul_le_mul_of_nonneg_right (by linarith only [k₂] : ℓ+δ ≤ D+b) hb.le
  have hb2 := (sq_le_sq₀ hb.le hn.le).2 hbn
  change ‖p‖ ≤ D/r*b
  rw [div_mul_eq_mul_div, le_div_iff₀ hr]; nlinarith only [k₁,hg,hb2]

/-- Warm-start transport between `Q_(2h)` and `Q_h` (eq:movement). -/
theorem opt_movement {S : Set E} {atom : E → E} (ho : SupportOracle S atom) {y c u p q : E}
    {ℓ r D h : ℝ} (hu : ‖u‖=1) (hy : y-c=ℓ • u) (hr : 0 < r) (hh : 0 < h) (hD₀ : 0 ≤ D)
    (hball : Metric.closedBall c r ⊆ S) (hD : ∀ v ∈ S, ‖v-c‖ ≤ D)
    (hp : p=halfProj u h (y-atom p)) (hq : q=halfProj u (2*h) (y-atom q)) :
    ‖q-p‖ ≤ 4*(D/r)*h := by
  have hq₂ : q ∈ halfSet u (2*h) := hq ▸ half_proj_mem hu _ _
  have hq₁ : q ∈ halfSet u h := (by linarith only [hh] : h ≤ 2*h).trans (show 2*h ≤ ⟪u,q⟫_ℝ from hq₂)
  by_cases ht : p ∈ halfSet u (2*h)
  · have h₁ := dual_growth ho hu hp q hq₁
    have h₂ := dual_growth ho hu hq p ht
    rw [norm_sub_rev p q] at h₂
    have hz : ‖q-p‖=0 := by nlinarith only [h₁,h₂,sq_nonneg ‖q-p‖,norm_nonneg (q-p)]
    rw [hz]; positivity
  have hqp : ⟪u,q⟫_ℝ = 2*h := by
    by_cases hfree : y-atom q ∈ halfSet u (2*h)
    · have he : q=y-atom q := hq.trans (half_proj_of_mem hfree)
      have hfix : q=halfProj u h (y-atom q) := he.trans (half_proj_of_mem (he ▸ hq₁)).symm
      exact (ht ((dual_opt_unique ho hu hp hfix).symm ▸ hq₂)).elim
    · exact (congrArg (fun z => ⟪u,z⟫_ℝ) hq).trans (half_proj_active hu hfree)
  have hbp : ⟪u,p⟫_ℝ ≤ 2*h := (lt_of_not_ge ht).le
  have h₁ := opt_angle ho hu hy hr hh hball hD hp
  have h₂ := opt_angle ho hu hy hr (show 0 < 2*h by positivity) hball hD hq
  rw [hqp] at h₂
  have hsum := norm_sub_le q p
  nlinarith only [hsum,h₁,h₂,mul_le_mul_of_nonneg_left hbp (div_nonneg hD₀ hr.le)]
end Lemmata.LinearOracleStronglyConvex.Proof
