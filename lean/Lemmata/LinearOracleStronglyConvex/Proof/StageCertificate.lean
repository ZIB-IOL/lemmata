module

public import Lemmata.LinearOracleStronglyConvex.Proof.Stage
public import Lemmata.LinearOracleStronglyConvex.Proof.DualOptimum
public import Mathlib.Tactic

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Eq. (cert) for the computed averaged atom, not for a sequence postulated to satisfy
the estimate. The characterization imposed on `pstar` is always attained (`half_opt_exists`). -/
theorem stage_certificate {S : Set E} {atom : E → E} {α h : ℝ} (ha : 0 < α) (hh : 0 < h)
    (hc : Convex ℝ S) (hs : Curved S α) (ho : SupportOracle S atom)
    (y c u p₀ pstar : E) (hu : ‖u‖=1) (hc₀ : c ∈ S) (hp₀ : p₀ ∈ halfSet u h)
    (hstar : pstar=halfProj u h (y-atom pstar)) :
    let B := 1+α⁻¹/h
    let N := stageLength B
    let st := stageRun atom y c u p₀ h B N
    let A := mass B N
    let ps := halfProj u h (y-st.avg)
    let gap := dualValue atom y st.w - atomModel y ps st.avg
    st.avg ∈ S ∧ st.w ∈ halfSet u h ∧ st.calls=N ∧
    ‖st.w-pstar‖ ≤ ‖p₀-pstar‖/Real.sqrt A ∧ ‖ps-pstar‖ ≤ Real.sqrt (2*gap) ∧
    Real.sqrt (2*gap) ≤ ‖p₀-pstar‖/(Real.sqrt A-1) ∧ 8 ≤ Real.sqrt A := by
  let B := 1+α⁻¹/h; have hB : 0 < B := by dsimp [B];positivity
  let N := stageLength B; let st := stageRun atom y c u p₀ h B N; let A := mass B N
  let ps := halfProj u h (y-st.avg)
  let gap := dualValue atom y st.w-atomModel y ps st.avg
  have hA : 64 ≤ A := (stage_weights B hB 0).2
  have hAp : 0 < A := by linarith
  have hroot := Real.sq_sqrt hAp.le
  have h8 : 8 ≤ Real.sqrt A := by nlinarith [Real.sqrt_nonneg A]
  have hr : 0 < Real.sqrt A := by linarith
  have hsm : pstar ∈ halfSet u h := hstar ▸ half_proj_mem hu h (y-atom pstar)
  obtain ⟨havg,hw,_,hcalls,_,hi⟩ := stage_invariant ha hh hc hs ho y c u p₀ hu hc₀ hp₀ N
  change st.avg ∈ S at havg; change st.w ∈ halfSet u h at hw
  change ∀ t ∈ halfSet u h, A*dualValue atom y st.w ≤ qval p₀ t + A*atomModel y t st.avg at hi
  have hg := dual_growth ho hu hstar st.w hw
  have h₁ := hi pstar hsm; have h₂ := hi ps (half_proj_mem hu ..)
  have hBnd := atom_le_dual ho y pstar havg
  have hw' : ‖st.w-pstar‖ ≤ ‖p₀-pstar‖/Real.sqrt A := by
    apply (le_div_iff₀ hr).2
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).1
    rw [mul_pow,hroot]; unfold qval at h₁; rw [norm_sub_rev pstar p₀] at h₁
    nlinarith only [mul_le_mul_of_nonneg_left hg hAp.le,mul_le_mul_of_nonneg_left hBnd hAp.le,h₁]
  have hproj := half_proj_growth hu h (y-st.avg) pstar hsm
  change ‖ps-(y-st.avg)‖^2+‖pstar-ps‖^2 ≤ _ at hproj
  have h₃ : atomModel y ps st.avg + ‖ps-pstar‖^2/2 ≤ atomModel y pstar st.avg := by
    rw [atom_square,atom_square,norm_sub_rev ps pstar]; linarith only [hproj]
  have hlow : ‖ps-pstar‖^2 ≤ 2*gap := by
    dsimp [gap]; nlinarith only [h₃,hBnd,hg,sq_nonneg ‖st.w-pstar‖]
  have hgn := (sq_nonneg _).trans hlow
  have hsq := Real.sq_sqrt hgn
  have hps : ‖ps-pstar‖ ≤ Real.sqrt (2*gap) := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by rw [hsq]; exact hlow)
  have hup : Real.sqrt (2*gap)*Real.sqrt A ≤ ‖ps-p₀‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow,hsq,hroot]; dsimp [gap]; unfold qval at h₂; linarith only [h₂]
  have htr := norm_sub_le_norm_sub_add_norm_sub ps pstar p₀
  rw [norm_sub_rev pstar p₀] at htr
  refine ⟨havg,hw,hcalls,hw',hps,?_,h8⟩
  apply (le_div_iff₀ (by linarith : 0 < Real.sqrt A-1)).2
  nlinarith only [hup,htr,hps]

/-- A level started within `7 b` finishes with the bounds needed for the next level. -/
lemma stage_radius {S : Set E} {atom : E → E} {α h b : ℝ} (ha : 0 < α) (hh : 0 < h)
    (hc : Convex ℝ S) (hs : Curved S α) (ho : SupportOracle S atom)
    (y c u p₀ pstar : E) (hu : ‖u‖=1) (hc₀ : c ∈ S) (hp₀ : p₀ ∈ halfSet u h)
    (hstar : pstar=halfProj u h (y-atom pstar)) (hb : 0 ≤ b) (hinit : ‖p₀-pstar‖ ≤ 7*b) :
    let B := 1+α⁻¹/h; let N := stageLength B; let st := stageRun atom y c u p₀ h B N
    let ps := halfProj u h (y-st.avg)
    st.avg ∈ S ∧ st.w ∈ halfSet u h ∧ st.calls=N ∧ ‖st.w-pstar‖ ≤ b ∧ ‖ps-pstar‖ ≤ b ∧
    2*(dualValue atom y st.w-atomModel y ps st.avg) ≤ b^2 := by
  obtain ⟨hm,hw,hn,h₁,h₂,h₃,h₄⟩ := stage_certificate ha hh hc hs ho y c u p₀ pstar hu hc₀ hp₀ hstar
  let v := Real.sqrt (mass (1+α⁻¹/h) (stageLength (1+α⁻¹/h)))
  change 8 ≤ v at h₄
  have hq : ‖p₀-pstar‖/v ≤ b := (div_le_iff₀ (by linarith)).2 (by nlinarith [mul_le_mul_of_nonneg_right h₄ hb])
  have hq' : ‖p₀-pstar‖/(v-1) ≤ b := (div_le_iff₀ (by linarith)).2 (by nlinarith [mul_le_mul_of_nonneg_right h₄ hb])
  have hh' := h₃.trans hq'
  have hbound (x : ℝ) : x ≤ (Real.sqrt x)^2 := by
    by_cases hx : 0 ≤ x
    · exact (Real.sq_sqrt hx).ge
    · exact (le_of_not_ge hx).trans (sq_nonneg _)
  exact ⟨hm,hw,hn,h₁.trans hq,h₂.trans hh', (hbound _).trans ((sq_le_sq₀ (Real.sqrt_nonneg _) hb).2 hh')⟩
end Lemmata.LinearOracleStronglyConvex.Proof
