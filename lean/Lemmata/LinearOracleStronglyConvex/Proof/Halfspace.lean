module

public import Lemmata.LinearOracleStronglyConvex.Proof.SolverDefs
public import Lemmata.LinearOracleStronglyConvex.Proof.Geometry
public import Mathlib.Tactic

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma quad_expand (v p t : E) :
    ‖t-v‖^2 = ‖p-v‖^2 + 2*⟪p-v,t-p⟫_ℝ + ‖t-p‖^2 := by
  rw [← norm_add_sq_real, show (p-v)+(t-p) = t-v by abel]

lemma half_convex (u : E) (h : ℝ) : Convex ℝ (halfSet u h) := by
  intro x hx z hz a b ha hb hab
  change h ≤ ⟪u,_⟫_ℝ
  simp only [inner_add_right,real_inner_smul_right]
  change h ≤ ⟪u,x⟫_ℝ at hx; change h ≤ ⟪u,z⟫_ℝ at hz
  nlinarith only [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hz hb,
    congrArg (· * h) hab]

lemma half_proj_mem {u : E} (hu : ‖u‖=1) (h : ℝ) (v : E) : halfProj u h v ∈ halfSet u h := by
  change h ≤ ⟪u,_⟫_ℝ
  simp only [halfProj,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu,one_pow,mul_one]
  linarith [le_max_left (h-⟪u,v⟫_ℝ) 0]

lemma half_proj_of_mem {u v : E} {h : ℝ} (hv : v ∈ halfSet u h) : halfProj u h v = v := by
  change h ≤ ⟪u,v⟫_ℝ at hv
  simp [halfProj,max_eq_right (sub_nonpos.mpr hv)]

lemma half_proj_active {u v : E} {h : ℝ} (hu : ‖u‖=1) (hv : v ∉ halfSet u h) :
    ⟪u,halfProj u h v⟫_ℝ = h := by
  have hd : 0 ≤ h-⟪u,v⟫_ℝ := sub_nonneg.mpr (lt_of_not_ge hv).le
  simp [halfProj,max_eq_left hd,inner_add_right,real_inner_smul_right,hu]

lemma half_proj_vi {u : E} (hu : ‖u‖=1) (h : ℝ) (v t : E) (ht : t ∈ halfSet u h) :
    0 ≤ ⟪halfProj u h v-v,t-halfProj u h v⟫_ℝ := by
  by_cases hv : v ∈ halfSet u h
  · simp [half_proj_of_mem hv]
  have he : halfProj u h v-v = max (h-⟪u,v⟫_ℝ) 0 • u := by unfold halfProj; abel
  rw [he,real_inner_smul_left,inner_sub_right,half_proj_active hu hv]
  exact mul_nonneg (le_max_right ..) (sub_nonneg.mpr ht)

lemma half_proj_growth {u : E} (hu : ‖u‖=1) (h : ℝ) (v t : E) (ht : t ∈ halfSet u h) :
    ‖halfProj u h v-v‖^2 + ‖t-halfProj u h v‖^2 ≤ ‖t-v‖^2 := by
  rw [quad_expand v (halfProj u h v) t]; linarith [half_proj_vi hu h v t ht]

lemma half_proj_lip {u : E} (hu : ‖u‖=1) (h : ℝ) (v t : E) :
    ‖halfProj u h v-halfProj u h t‖ ≤ ‖v-t‖ := by
  let p := halfProj u h v; let q := halfProj u h t
  have hp := half_proj_vi hu h v q (half_proj_mem hu h t)
  have hq := half_proj_vi hu h t p (half_proj_mem hu h v)
  change 0 ≤ ⟪p-v,q-p⟫_ℝ at hp; change 0 ≤ ⟪q-t,p-q⟫_ℝ at hq
  rw [← neg_sub p q,inner_neg_right] at hp
  have he : v-t = (p-q)+(q-t)-(p-v) := by abel
  have hs := real_inner_le_norm (v-t) (p-q)
  rw [he,inner_sub_left,inner_add_left,real_inner_self_eq_norm_sq,← he] at hs
  by_cases hz : p=q
  · change ‖p-q‖ ≤ _; simp [hz]
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  exact (mul_le_mul_iff_left₀ hn).mp (by nlinarith only [hs,hp,hq] : ‖p-q‖*‖p-q‖ ≤ ‖v-t‖*‖p-q‖)

lemma atom_le_dual {S : Set E} {atom : E → E} (ho : SupportOracle S atom) (y p : E) {s : E} (hs : s ∈ S) :
    atomModel y p s ≤ dualValue atom y p := by
  have hv := (ho p).2 s hs
  simp only [atomModel,dualValue,inner_sub_left]
  rw [real_inner_comm p s, real_inner_comm p (atom p)]; linarith only [hv]

lemma atom_expand (y p t s : E) : atomModel y t s = atomModel y p s +
    ⟪p+s-y,t-p⟫_ℝ + ‖t-p‖^2/2 := by
  have he := quad_expand (0:E) p t
  simp only [sub_zero] at he
  simp only [atomModel,inner_sub_left,inner_add_left,inner_sub_right] at *
  nlinarith only [he]

lemma atom_square (y p s : E) : atomModel y p s = ‖p-(y-s)‖^2/2 - qval y s := by
  rw [norm_sub_sq_real]; unfold atomModel qval
  rw [norm_sub_rev s y,← neg_sub y s,inner_neg_left,real_inner_comm (y-s) p]; ring

/-- Curvature gives the smooth upper model directly, with no differentiability or
smoothness premise on the abstract support oracle. -/
theorem half_dual_upper {S : Set E} {atom : E → E} {α h : ℝ} (ha : 0 < α) (hb : 0 < h)
    (hs : Curved S α) (ho : SupportOracle S atom) {u : E} (hu : ‖u‖=1)
    (y p t : E) (hp : p ∈ halfSet u h) :
    dualValue atom y t ≤ dualValue atom y p + ⟪p+atom p-y,t-p⟫_ℝ +
      (1+α⁻¹/h)/2*‖t-p‖^2 := by
  have hn : h ≤ ‖p‖ := (show h ≤ ⟪u,p⟫_ℝ from hp).trans (by simpa [hu] using real_inner_le_norm u p)
  have hn' := hb.trans_le hn
  have hunit : ‖‖p‖⁻¹ • p‖ = 1 := by simp [norm_smul,hn'.ne']
  have hv : Supports S (‖p‖⁻¹ • p) (atom p) := by
    refine ⟨(ho p).1, fun z hz => ?_⟩
    simp only [real_inner_smul_left]; gcongr; exact (ho p).2 z hz
  have hcap := support_inequality ha hs hunit hv (ho t).1
  rw [real_inner_smul_left] at hcap
  have hcap' := mul_le_mul_of_nonneg_left hcap hn'.le
  rw [← mul_assoc ‖p‖ ‖p‖⁻¹,mul_inv_cancel₀ hn'.ne',one_mul,norm_sub_rev] at hcap'
  let d := atom t-atom p
  have hcap'' : α*h/2*‖d‖^2 ≤ -⟪p,d⟫_ℝ := by
    dsimp [d]; rw [← inner_neg_right,neg_sub]
    nlinarith only [hcap', mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hn)) (sq_nonneg ‖atom t-atom p‖)]
  have hsum : atomModel y t (atom t) = atomModel y t (atom p) + ⟪t-p,d⟫_ℝ + ⟪p,d⟫_ℝ := by
    dsimp [atomModel,d]; simp only [inner_sub_left,inner_sub_right]
    rw [real_inner_comm t (atom t),real_inner_comm t (atom p)]; ring
  change atomModel y t (atom t) ≤ _
  rw [hsum,atom_expand y p t (atom p)]; unfold dualValue
  have hCS := real_inner_le_norm (t-p) d
  have hY : ‖t-p‖*‖d‖ - α*h/2*‖d‖^2 ≤ α⁻¹/h/2*‖t-p‖^2 := by
    field_simp [ha.ne',hb.ne']; nlinarith only [sq_nonneg (‖t-p‖-α*h*‖d‖)]
  linarith only [hcap'',hCS,hY]
end Lemmata.LinearOracleStronglyConvex.Proof
