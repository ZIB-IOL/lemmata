module

public import Lemmata.LinearOracleStronglyConvex.Proof.SlidingRun
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
lemma fourth_nonneg (t : ℝ) : 0 ≤ fourth t := Real.sqrt_nonneg _
lemma fourth_pow {t : ℝ} (ht : 0≤t) : fourth t ^ 4=t := by
  change (Real.sqrt (Real.sqrt t))^4=t
  rw [show 4=2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg t),Real.sq_sqrt ht]

lemma outer_length_spec {H τ ε : ℝ} (hH : 0<H) (hτ : τ<1) (hε : 0<ε) :
    H*τ^outerLength H τ ε ≤ ε ∧ ∀ k < outerLength H τ ε, ε < H*τ^k := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hH) hτ
  have hne : {k : ℕ | H*τ^k ≤ ε}.Nonempty := ⟨n,by simpa [mul_comm] using ((lt_div_iff₀ hH).mp hn).le⟩
  refine ⟨Nat.sInf_mem hne,?_⟩; intro k hk; by_contra! hn
  exact (not_lt_of_ge (Nat.sInf_le (s:={k | H*τ^k ≤ ε}) hn)) hk

lemma outer_grad_work {H η ε : ℝ} (hH : 0<H) (hη : 0<η) (hη' : η ≤ 1/2) (hε : 0<ε) :
    (outerLength H (1-η) ε:ℝ) ≤ 1+η⁻¹*Real.log (2+2*H/ε) := by
  let τ := 1-η; have hτ : 0<τ := by dsimp [τ];linarith
  have h₁ : τ<1 := by dsimp [τ];linarith
  let K := outerLength H τ ε
  have hlog : 0 ≤ Real.log (2+2*H/ε) := Real.log_nonneg (by linarith [show 0 ≤ 2*H/ε by positivity])
  change (K:ℝ) ≤ _
  cases he : K with
  | zero => simp only [Nat.cast_zero]; positivity
  | succ k =>
    have hh := (outer_length_spec hH h₁ hε).2 k (show k<K by omega)
    have ha := Real.log_le_log hε hh.le
    rw [Real.log_mul hH.ne' (pow_pos hτ k).ne',Real.log_pow] at ha
    have hb := Real.log_le_sub_one_of_pos hτ; change Real.log τ ≤ (1-η)-1 at hb
    have hc : H/ε ≤ 2+2*H/ε := by rw [mul_div_assoc]; linarith [div_nonneg hH.le hε.le]
    have hd := Real.log_le_log (div_pos hH hε) hc
    rw [Real.log_div hH.ne' hε.ne'] at hd
    rw [Nat.cast_succ]; have hprod : (k:ℝ)*η ≤ Real.log (2+2*H/ε) := by
      nlinarith only [ha,hd,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg k)]
    linarith only [(le_div_iff₀ hη).2 hprod,show Real.log (2+2*H/ε)/η=η⁻¹*Real.log (2+2*H/ε) by ring]

private noncomputable def W (R D η : ℝ) (k : ℕ) := Real.sqrt (R/outerTol D η k)

private lemma W_four {R D η : ℝ} (hR : 0<R) (hD : 0<D) (hη : 0<η) (hη' : η ≤ 1/2) (k : ℕ) :
    W R D η k ^ 4 * (D^2*η*(1-η)^k) = R^2 := by
  obtain ⟨hp,_,he⟩ := outer_tol_spec hD hη hη' k
  unfold W; rw [← he, show 4=2*2 by decide,pow_mul,Real.sq_sqrt (div_nonneg hR.le hp.le),← mul_pow,div_mul_cancel₀ _ hp.ne']

/-- Geometric sum through the last *executed* outer iteration, without a logarithmic factor. -/
private lemma sum_W {R D η : ℝ} (hR : 0<R) (hD : 0<D) (hη : 0<η) (hη' : η ≤ 1/2) (k : ℕ) :
    (∑ j ∈ Finset.range (k+1), W R D η j) ≤ 4/η*W R D η k := by
  let τ := 1-η; have hτ : 0<τ := by dsimp [τ];linarith
  let q := fourth τ; have hq : 0≤q := fourth_nonneg _; have hpow : q^4=τ := fourth_pow hτ.le
  have hq' : q ≤ 1 := (pow_le_pow_iff_left₀ hq zero_le_one (by decide : 4≠0)).mp
    (by rw [hpow,one_pow];dsimp [τ];linarith)
  have heta : η ≤ 4*(1-q) := by
    have he : (1-q)*(1+q+q^2+q^3)=η := by dsimp [τ] at hpow; nlinarith only [hpow]
    have hsum : 1+q+q^2+q^3 ≤ 4 := by linarith [pow_le_one₀ (n:=2) hq hq',pow_le_one₀ (n:=3) hq hq']
    nlinarith only [he,mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hq')]
  have hfac : 4/η*q+1 ≤ 4/η := by field_simp [hη.ne']; linarith only [heta]
  induction k with
  | zero => rw [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]; exact le_mul_of_one_le_left (Real.sqrt_nonneg _) ((one_le_div hη).2 (by linarith))
  | succ k ih =>
    have hf : W R D η k = q*W R D η (k+1) := by
      apply (pow_left_inj₀ (Real.sqrt_nonneg _) (mul_nonneg hq (Real.sqrt_nonneg _)) (by decide : 4≠0)).mp
      apply (mul_left_inj' (by positivity : D^2*η*τ^k ≠ 0)).mp
      change W R D η k^4 * (D^2*η*τ^k) = (q*W R D η (k+1))^4 * _
      rw [mul_pow,hpow]; dsimp only [τ]
      have he := W_four hR hD hη hη' (k+1); rw [pow_succ (1-η)] at he
      nlinarith only [he,W_four hR hD hη hη' k]
    rw [Finset.sum_range_succ]; rw [hf] at ih
    nlinarith only [ih,mul_le_mul_of_nonneg_right hfac (show 0 ≤ W R D η (k+1) from Real.sqrt_nonneg _)]

lemma total_outer_work {μ L α D r ε : ℝ} (hμ : 0<μ) (hL : μ ≤ L) (ha : 0<α) (hD : 0<D)
    (hDR : D≤2*α⁻¹) (hr : 0<r) (hε : 0<ε) :
    let η := μ/L/2; let H := L*D^2/2; let κ := L/μ; let K := outerLength H (1-η) ε
    (∑ j ∈ Finset.range K, (2+256*(1+D/r)*Real.sqrt (α⁻¹/outerTol D η j))) ≤
      2080*(1+D/r)*κ*fourth (κ*L/(α^2*ε)) := by
  let η := μ/L/2; let H := L*D^2/2; let κ := L/μ; let τ := 1-η; let R := α⁻¹
  have hLp := hμ.trans_le hL; have hη : 0<η := by dsimp [η];positivity
  have hη' : η ≤ 1/2 := by dsimp [η];linarith only [(div_le_one hLp).2 hL]
  have hτ : 0<τ := by dsimp [τ];linarith
  have hH : 0<H := by dsimp [H];positivity
  have hR : 0<R := inv_pos.mpr ha; have hκ : 0<κ := div_pos hLp hμ
  have heq : 4/η=8*κ := by dsimp [η,κ];field_simp;ring
  have hχ : 0 ≤ D/r := div_nonneg hD.le hr.le
  let K := outerLength H τ ε
  change (∑ j ∈ Finset.range K, (2+256*(1+D/r)*W R D η j)) ≤ 2080*(1+D/r)*κ*fourth (κ*L/(α^2*ε))
  cases hK : K with
  | zero => simp only [Finset.sum_range_zero]; exact mul_nonneg (by positivity) (fourth_nonneg _)
  | succ k =>
    have he := (outer_length_spec hH (by dsimp [τ];linarith : τ<1) hε).2 k (show k<K by omega)
    have hW : W R D η k ≤ fourth (κ*L/(α^2*ε)) := by
      apply (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (fourth_nonneg _) (by decide : 4≠0)).mp
      rw [fourth_pow (by positivity),le_div_iff₀ (by positivity)]
      have h₁ := W_four hR hD hη hη' k
      have hd : D^2*η*τ^k * (κ*L) = H*τ^k := by dsimp [H,η,κ];field_simp
      have hs : W R D η k ^ 4 * (D^2*η*τ^k)=R^2 := h₁
      have ha' : R^2*α^2=1 := by dsimp [R];field_simp
      have hfinal : W R D η k ^ 4 * (α^2*(H*τ^k)) = κ*L := by
        rw [← hd]; calc _ = (W R D η k^4*(D^2*η*τ^k))*α^2*(κ*L) := by ring
                        _ = _ := by rw [hs,ha',one_mul]
      change W R D η k^4*(α^2*ε) ≤ κ*L
      rw [← hfinal]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he.le (sq_nonneg _)) (by positivity)
    have h₁ : (∑ j ∈ Finset.range (k+1), (2+256*(1+D/r)*W R D η j)) ≤
        260*(1+D/r)* ∑ j ∈ Finset.range (k+1), W R D η j := by
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro j _
      have ht := outer_tol_spec hD hη hη' j
      have hw : 1/2 ≤ W R D η j := by
        have hx : 1/2 ≤ R/outerTol D η j := (le_div_iff₀ ht.1).2 (by linarith only [hDR, ht.2.1])
        have hs : (W R D η j)^2=R/outerTol D η j := Real.sq_sqrt (div_nonneg hR.le ht.1.le)
        apply (sq_le_sq₀ (by norm_num) (show 0 ≤ W R D η j from Real.sqrt_nonneg _)).mp
        linarith only [hx,hs]
      nlinarith only [hw,mul_nonneg hχ (show 0 ≤ W R D η j from Real.sqrt_nonneg _)]
    have h₂ := sum_W hR hD hη hη' k; rw [heq] at h₂
    calc _ ≤ _ := h₁
         _ ≤ 260*(1+D/r)*(8*κ*W R D η k) := mul_le_mul_of_nonneg_left h₂ (by positivity)
         _ ≤ 260*(1+D/r)*(8*κ*fourth (κ*L/(α^2*ε))) := by gcongr
         _ = _ := by ring
end Lemmata.LinearOracleStronglyConvex.Proof
