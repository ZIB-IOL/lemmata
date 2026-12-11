module

public import Lemmata.RiemannianMinMax.SmoothStatement
public import Lemmata.RiemannianMinMax.Proof.AbsoluteRate
public import Lemmata.RiemannianMinMax.Proof.ProjectedRate

public section

namespace Lemmata.RiemannianMinMax.Proof

open Lemmata.Riemannian Lemmata.RiemannianAcceleration

theorem smooth_prox_fields_aux : SmoothProxFields := by
  intro M _ T _ _ _ κmin κmax hU hL hκ X f g γ L B hγ hc hs x hB
  have hstrong := (hL.stronglyGConvexOn_sqDist_of_nonpos hκ x X).smul (inv_nonneg.mpr hγ.le)
  have hs' : GSmoothOn X (fun u => dist u x ^ 2 / 2) (fun u => -logMap u x) (zeta κmin B) :=
    fun u hu v hv => hU.gSmoothOn_sqDist x B u (Metric.mem_closedBall.mpr (hB u hu))
      v (Metric.mem_closedBall.mpr (hB v hv))
  have hc' := (gConvexOn_iff.mp hc).add hstrong
  have hs'' := hs.add (hs'.smul (inv_nonneg.mpr hγ.le))
  have he (r : ℝ) : γ⁻¹ * (r / 2) = r / (2 * γ) := by ring
  have hF : proxValue f γ x = (fun u => f u + dist u x ^ 2 / (2 * γ)) := rfl
  have hz : γ⁻¹ * zeta κmin B = zeta κmin B / γ := by ring
  have hg : proximalGrad g γ x = (fun u => g u - γ⁻¹ • logMap u x) := rfl
  exact ⟨by simpa only [hg, hF, he, smul_neg, mul_one, zero_add, sub_eq_add_neg] using hc',
    by simpa only [hg, hF, he, smul_neg, sub_eq_add_neg, hz] using hs''⟩

theorem prgd_absolute_prox_aux : PRGDAbsoluteProx := by
  intro M _ T _ _ _ κmin κmax hU hL hκ X hX f g γ L D B G ε' hγ hL₀ hB₀ hG₀ hε' hc hs
    hdiam hg x q hq hB u z n η R hrun hbudget
  let L' := L + zeta κmin B / γ
  have hL' : 0 < L' := add_pos_of_nonneg_of_pos hL₀ (div_pos (zeta_pos _ hB₀) hγ)
  have hη : 0 < η := inv_pos.mpr hL'
  have hηL' : η * L' ≤ 1 := (inv_mul_cancel₀ hL'.ne').le
  have hR₀ : 0 ≤ R := by dsimp [R]; positivity
  have hR (k : ℕ) (hk : k < n + 1) : dist (u k) (z k) ≤ R := by
    have hu := hrun.mem hk.le
    rw [(hrun.2 k hk).trial_dist hη.le]
    apply mul_le_mul_of_nonneg_left _ hη.le
    have ht := norm_sub_le (g (u k)) (γ⁻¹ • logMap (u k) x)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hγ.le), norm_logMap] at ht
    have hh := add_le_add (hg _ hu) (mul_le_mul_of_nonneg_left (hB _ hu) (inv_nonneg.mpr hγ.le))
    simpa [proximalGrad, div_eq_mul_inv, mul_comm] using ht.trans hh
  have hF := smooth_prox_fields_aux hU hL hκ hγ hc hs x hB
  have hμ := inv_nonneg.mpr hγ.le
  have hr := prgd_run_rate hU hL hκ hX hη hηL' hμ hF.2 hF.1 hq.1 hrun hR₀ hR
  let A := zeta κmin R / (2 * η) * D ^ 2
  have hz := div_nonneg (zeta_pos κmin hR₀).le (show 0 ≤ 2 * η by positivity)
  have hA : 0 ≤ A := mul_nonneg hz (sq_nonneg _)
  have hd := pow_le_pow_left₀ dist_nonneg (hdiam _ hrun.1 _ hq.1) 2
  have he := prgd_factor_pow_le_exp (κ := κmin) hη.le hμ hR₀ n
  have hh : proxValue f γ x (u (n + 1)) - proxValue f γ x q ≤ ε' := calc
    _ ≤ (1 - prgdFraction κmin R η γ⁻¹) ^ n * (zeta κmin R / (2 * η) * dist (u 0) q ^ 2) :=
      hr.2 n (Nat.lt_succ_self _)
    _ ≤ Real.exp (-(η * γ⁻¹ / zeta κmin R) * n) * A := by
      exact mul_le_mul he (mul_le_mul_of_nonneg_left hd hz) (mul_nonneg hz (sq_nonneg _)) (Real.exp_pos _).le
    _ ≤ ε' := by
      rw [neg_mul, mul_comm]
      exact mul_exp_neg_le_of_log_le hA hε' hbudget
  exact ⟨hq, hrun.mem le_rfl, (sub_le_iff_le_add.mp hh).trans_eq (add_comm _ _)⟩

theorem riemaconSC_projected_accuracy_aux : RiemaconSCProjectedAccuracy := by
  intro M _ T _ _ _ κmin κmax hU hL hH hκ γ μbar L D ξ G ε hγ hμbar hL₀ hD hξ hG₀ hε X hX hdiam
    f g hf hs hg p hp N n x q y w u z μ K c ε' η R hrun hinner houter
  have hξ₁ := (riemacon_penalty_bounds κmin hD).1.trans hξ
  obtain ⟨hμ, hKcap⟩ := riemaconSCCondition_cap hγ hξ₁ hμbar
  have hK : 9 * ξ ≤ riemaconSCCondition γ μ := by rw [hKcap]; exact le_max_right _ _
  have hK₀ : 0 < K := inv_pos.mpr (mul_pos hγ hμ)
  have hc := (riemaconSCGrowth_bounds hξ₁ hK).1
  have hε' : 0 < ε' := by dsimp only [ε', riemaconSCTolerance]; positivity
  have hα : ξ * c / (1 + ξ * c) ∈ Set.Icc (0 : ℝ) 1 := by
    have hξc : 0 ≤ ξ * c := mul_nonneg (zero_le_one.trans hξ₁) hc.le
    have ht : 0 < 1 + ξ * c := by positivity
    exact ⟨div_nonneg hξc ht.le, (div_le_one ht).mpr (by linarith)⟩
  have hy (k : ℕ) (hk : k ≤ N) : y k ∈ X := by
    obtain ⟨_, hi, h⟩ := hrun.2.2.1 k hk
    rw [h]
    exact hi.mem le_rfl
  have hB (k : ℕ) (hk : k ≤ N) (a : M) (ha : a ∈ X) : dist a (x k) ≤ 2 * D := by
    cases k with
    | zero => exact (hdiam _ ha _ hrun.1).trans (by linarith only [hD])
    | succ k =>
      have hk' := Nat.lt_of_succ_le hk
      rw [dist_comm]
      exact riemacon_center_dist_le hD hα (hrun.2.2.2 k hk').1 (hdiam _ (hy k hk'.le) _ ha)
  have htest (k : ℕ) (hk : k ≤ N) : IsAbsoluteProx X f γ ε' (x k) (q k) (y k) := by
    obtain ⟨hq, hi, hh⟩ := hrun.2.2.1 k hk
    rw [hh]
    exact prgd_absolute_prox_aux hU hL hκ hX hγ hL₀ (by linarith only [hD]) hG₀ hε'
      (fun a ha b hb => (hf a ha b hb).trans' (le_add_of_nonneg_right (by positivity)))
      hs hdiam hg hq (hB k hk) n hi hinner
  have hSC : IsRiemaconSCRun X f γ μ D ξ ε' N x q y w :=
    ⟨hrun.1, htest 0 (Nat.zero_le _), hrun.2.1, fun k hk =>
      ⟨(hrun.2.2.2 k hk).1, htest (k + 1) (Nat.succ_le_of_lt hk), (hrun.2.2.2 k hk).2⟩⟩
  exact riemaconSC_accuracy_capped_aux hU hL hH hκ hγ hμbar hD hξ hε hX hdiam
    (hf.stronglyGeodesicallyConvexOn hX) hp hSC houter

theorem riemaconSC_projected_exists_aux : RiemaconSCProjectedExists := by
  intro M _ T _ _ _ _ X f g γ μ D ξ η hX hf x₀ hx₀ N I
  have hprox (x : M) : ∃ q, IsProximalPoint X f γ x q := by
    obtain ⟨q, hq, hm⟩ := hX.exists_isMinOn ⟨x₀, hx₀⟩ (hf.add (by fun_prop) : ContinuousOn (proxValue f γ x) X)
    exact ⟨q, hq, fun _ hy => hm hy⟩
  have hinner (x : M) : ∃ u z, IsPRGDRun X (proximalGrad g γ x) η I u z := by
    obtain ⟨u, z, _, hr⟩ := prgd_run_exists (proximalGrad g γ x) η hX hx₀ I
    exact ⟨u, z, hr⟩
  choose q₁ hq using hprox
  choose u₁ z₁ hi using hinner
  let K := riemaconSCCondition γ μ
  let c := riemaconSCGrowth ξ K
  let out (x : M) := u₁ x I
  let state : ℕ → Σ x : M, T (out x) := Nat.rec ⟨x₀, 0⟩ fun _ old =>
    let yp := out old.1
    let clip := radialClip D old.2
    let x := expMap yp ((ξ * c / (1 + ξ * c)) • clip)
    let y := out x
    let w := moveDual x y (riemaconSCMirror K c (moveDual yp x clip) (logMap x y))
    ⟨x, w⟩
  let x (k : ℕ) := (state k).1
  refine ⟨x, q₁ ∘ x, out ∘ x, fun k => (state k).2, u₁ ∘ x, z₁ ∘ x, rfl,
    hx₀, rfl, fun k _ => ⟨hq (x k), hi (x k), rfl⟩, fun k _ => ⟨?_, rfl⟩⟩
  change logMap (out (x k)) (expMap (out (x k)) _) = _
  rw [logMap_expMap]

end Lemmata.RiemannianMinMax.Proof
