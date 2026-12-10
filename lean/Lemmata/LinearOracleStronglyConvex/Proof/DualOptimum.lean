module

public import Lemmata.LinearOracleStronglyConvex.Proof.Halfspace
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma dual_growth {S : Set E} {atom : E → E} (ho : SupportOracle S atom) {u p y : E} {h : ℝ}
    (hu : ‖u‖=1) (he : p=halfProj u h (y-atom p)) (t : E) (ht : t ∈ halfSet u h) :
    dualValue atom y p + ‖t-p‖^2/2 ≤ dualValue atom y t := by
  have h := half_proj_growth hu h (y-atom p) t ht
  rw [← he] at h
  have hs := atom_le_dual ho y t (ho p).1
  rw [atom_square] at hs
  change atomModel y p (atom p) + _ ≤ _; rw [atom_square]; linarith only [hs,h]

/-- There is a dual optimum satisfying the explicit halfspace projection identity. In the
proof only, maximize the eliminated quadratic on the compact primal set. This does not add
any optimization oracle to the algorithm. -/
theorem half_opt_exists {S : Set E} {atom : E → E} (hK : IsCompact S) (hc : Convex ℝ S)
    (hs : Curved S α) (ha : 0 < α) (ho : SupportOracle S atom) (y u : E) (hu : ‖u‖=1)
    {h : ℝ} (hh : 0 < h) : ∃ p ∈ halfSet u h, p=halfProj u h (y-atom p) := by
  let P := fun s : E => halfProj u h (y-s)
  let F := fun s : E => atomModel y (P s) s
  have hF : Continuous F := by dsimp [F,P,halfProj,atomModel]; fun_prop
  obtain ⟨s,hsm,hmax⟩ := hK.exists_isMaxOn ⟨atom 0,(ho 0).1⟩ hF.continuousOn
  let p := P s
  have hp : p ∈ halfSet u h := half_proj_mem hu ..
  have support : Supports S p s := by
    refine ⟨hsm,fun z hz => ?_⟩
    by_contra! hlt
    let d := z-s
    let k := ⟪p,d⟫_ℝ
    have hk : 0 < k := by dsimp [k,d]; rw [inner_sub_right]; linarith
    let θ := min 1 (k/(2*(‖d‖^2+1)))
    have hden : 0 < 2*(‖d‖^2+1) := by positivity
    have hθ : 0 < θ := lt_min zero_lt_one (div_pos hk hden)
    have hθ' : θ*(2*(‖d‖^2+1)) ≤ k := (le_div_iff₀ hden).mp (min_le_right ..)
    let t := s+θ • d
    have ht : t ∈ S := by
      have ht := hc hsm hz (sub_nonneg.mpr (min_le_left ..) : 0 ≤ 1-θ) hθ.le (by ring)
      convert ht using 1; dsimp [t,d]; module
    have hdiff : t-s=θ • d := by dsimp [t]; abel
    have hlip : ‖p-P t‖ ≤ ‖t-s‖ := by
      simpa only [show (y-s)-(y-t)=t-s by abel] using half_proj_lip hu h (y-s) (y-t)
    have hlb := half_proj_growth hu h (y-s) (P t) (half_proj_mem hu h (y-t))
    change ‖p-(y-s)‖^2+‖P t-p‖^2 ≤ _ at hlb
    have hmin : atomModel y p s ≤ atomModel y (P t) s := by
      rw [atom_square,atom_square]; linarith [sq_nonneg ‖P t-p‖]
    have hx := hmax ht
    change atomModel y (P t) t ≤ atomModel y p s at hx
    have hident : atomModel y (P t) t = atomModel y (P t) s+⟪P t,t-s⟫_ℝ := by
      unfold atomModel; rw [inner_sub_right,inner_sub_left,inner_sub_left,
        real_inner_comm t (P t),real_inner_comm s (P t)]; ring
    rw [hident] at hx
    have hCS := real_inner_le_norm (p-P t) (t-s)
    have hb := mul_le_mul_of_nonneg_right hlip (norm_nonneg (t-s))
    rw [inner_sub_left] at hCS
    have hh' : ⟪p,t-s⟫_ℝ ≤ ‖t-s‖^2 := by nlinarith only [hCS,hb,hx,hmin]
    rw [hdiff,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hθ.le] at hh'
    have hsmall : k ≤ θ*‖d‖^2 := (mul_le_mul_iff_right₀ hθ).mp (by nlinarith only [hh'] : θ*k ≤ θ*(θ*‖d‖^2))
    linarith [show 0 ≤ θ*‖d‖^2 by positivity]
  have hn : 0 < ‖p‖ := hh.trans_le ((show h ≤ ⟪u,p⟫_ℝ from hp).trans (by simpa [hu] using real_inner_le_norm u p))
  let n := ‖p‖⁻¹ • p
  have hns (x : E) (hx : Supports S p x) : Supports S n x := by
    refine ⟨hx.1,fun z hz => ?_⟩; dsimp [n]; simp only [real_inner_smul_left]; gcongr; exact hx.2 z hz
  have hunit : ‖n‖=1 := by simp [n,norm_smul,hn.ne']
  have he := support_lipschitz ha hs hunit hunit (hns _ support) (hns _ (ho p))
  simp only [sub_self,norm_zero] at he
  have he' : s=atom p := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right he ha) (norm_nonneg _)))
  exact ⟨p,hp,by rw [← he']⟩

lemma dual_opt_unique {S : Set E} {atom : E → E} (ho : SupportOracle S atom) {u p q y : E} {h : ℝ}
    (hu : ‖u‖=1) (hp : p=halfProj u h (y-atom p)) (hq : q=halfProj u h (y-atom q)) : p=q := by
  have hpm : p ∈ halfSet u h := hp ▸ half_proj_mem hu h (y-atom p)
  have hqm : q ∈ halfSet u h := hq ▸ half_proj_mem hu h (y-atom q)
  have h₁ := dual_growth ho hu hp q hqm
  have h₂ := dual_growth ho hu hq p hpm
  rw [norm_sub_rev] at h₁
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith [sq_nonneg ‖p-q‖]) (norm_nonneg _)))
end Lemmata.LinearOracleStronglyConvex.Proof
