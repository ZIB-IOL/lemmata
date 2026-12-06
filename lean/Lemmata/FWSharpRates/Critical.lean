module

public import Lemmata.FWSharpRates.WeakUpper
public import Lemmata.FWAffineOpenLoop.Sufficient

@[expose] public section

namespace Lemmata.FWSharpRates
open Lemmata.FrankWolfe Lemmata.FWAffineOpenLoop
open Set

/-- A segment from a stationary minimizer supplies a strict multiplicative
improvement over the usual primal-error lower bound for the linear oracle.
The squared-distance hypothesis is quadratic growth at the selected minimizer. -/
theorem stationary_gap_amplification {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {f : E → ℝ} {x z v : E} {L H τ : ℝ}
    (hconv : ConvexOn ℝ C f) (hd : DifferentiableAt ℝ f x)
    (hs : IsSmoothOn C f L) (hL : 0 ≤ L)
    (hx : x ∈ C) (hz : z ∈ minimizers C f) (hstat : fderiv ℝ f z = 0)
    (hmin : ∀ y ∈ C, fderiv ℝ f x v ≤ fderiv ℝ f x y)
    (hquad : ‖x-z‖^2 ≤ H * (f x - f z)) (ht : τ ∈ Ioo (0:ℝ) 1)
    (hcurv : (L*H/2)*τ < 1) :
    1 < (1 - (L*H/2)*τ^2)/(1-τ) ∧
      (1 - (L*H/2)*τ^2)/(1-τ) * (f x - f z) ≤ fderiv ℝ f x (x-v) := by
  have hden : 0 < 1-τ := sub_pos.mpr ht.2
  constructor
  · apply (lt_div_iff₀ hden).mpr
    nlinarith only [mul_lt_mul_of_pos_right hcurv ht.1]
  let y := z + τ • (x-z)
  have hy : y ∈ C := hconv.1.add_smul_sub_mem hz.1 hx ⟨ht.1.le,ht.2.le⟩
  have hupper := hs z hz.1 y hy
  have hstep : y-z = τ • (x-z) := by simp [y]
  rw [hstat,zero_apply,hstep,norm_smul,Real.norm_eq_abs,
    abs_of_pos ht.1,mul_pow] at hupper
  have htan := convexOn_add_fderiv_le hconv hx hd hy
  have hrev : y - x = (τ-1) • (x-z) := by
    dsimp [y]
    rw [sub_smul,one_smul]
    abel
  rw [hrev,map_smul,smul_eq_mul] at htan
  have horacle : fderiv ℝ f x (x-z) ≤ fderiv ℝ f x (x-v) := by
    simp only [map_sub]
    linarith only [hmin z hz.1]
  have hq := mul_le_mul_of_nonneg_left hquad (show 0 ≤ L/2 * τ^2 by positivity)
  have hdir := mul_le_mul_of_nonneg_left horacle hden.le
  rw [div_mul_eq_mul_div,div_le_iff₀ hden]
  nlinarith only [hupper,htan,hq,hdir]

/-- At the critical harmonic schedule an amplified primal-to-oracle gap gives
quadratic decay.  The constants may depend on the run and the amplification.
The temporary rescaling used in the proof begins at time two. -/
theorem fw_critical_harmonic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {f : E → ℝ} {x v : ℕ → E} {z : E} {M M₀ lam : ℝ}
    (hconv : ConvexOn ℝ C f) (hz : z ∈ minimizers C f)
    (hM : 0 < M) (hM₀ : 0 ≤ M₀) (hlam : 1 < lam)
    (hstr : IsStrongGrowth C f M₀ 0) (hw : IsWeakGrowth C f M (1/2))
    (hrun : IsFWRun C (fderiv ℝ f) x v (fun t => 2/((t:ℝ)+2)))
    (hamp : ∀ t, lam * (f (x t)-f z) ≤ fderiv ℝ f (x t) (x t-v t)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ≥ 2, f (x t)-f z ≤ K / ((t:ℝ)+2)^2 := by
  let l := min lam 2
  have hl : 1 < l := lt_min hlam (by norm_num)
  have hl0 : 0 < l := by linarith
  have hllam : l ≤ lam := min_le_left _ _
  have hl2 : l ≤ 2 := min_le_right _ _
  let g : ℕ → ℝ := fun t => 2/((t:ℝ)+2)
  let h : ℕ → ℝ := fun t => l * g (t+2)
  let e : ℕ → ℝ := fun t => f (x (t+2)) - f z
  let G : ℕ → ℝ := fun t => fderiv ℝ f (x (t+2)) (x (t+2)-v (t+2)) / l
  let D : ℕ → ℝ := fun t => bregman f (x ((t+2)+1)) (x (t+2))
  have hmem := hrun.mem hconv.1
  have he (t) : 0 ≤ e t := sub_nonneg.mpr (hz.2 _ (hmem (t+2)))
  have hg0 (t) : 0 < g t := by dsimp [g]; positivity
  have hh0 (t) : 0 < h t := mul_pos hl0 (hg0 _)
  have hh1 (t) : h t ≤ 1 := by
    dsimp [h,g]; push_cast
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) t]
  have hG (t) : e t ≤ G t := by
    apply (le_div_iff₀ hl0).mpr
    have := mul_le_mul_of_nonneg_right hllam (he t)
    simpa only [mul_comm (e t) l] using this.trans (hamp (t+2))
  have hrec (t) : e (t+1) ≤ e t - h t * G t + D t := by
    have hcancel : h t * G t = g (t+2) * fderiv ℝ f (x (t+2)) (x (t+2)-v (t+2)) := by
      dsimp only [h,G]; field_simp
    rw [hcancel]
    have hstep := f_step hrun (t+2)
    change f (x ((t+2)+1)) - f z ≤ f (x (t+2))-f z - _ + _
    dsimp only [D,g]
    linarith only [hstep]
  have hs0 (t) : D t ≤ M₀ * (h t)^2 / 2 := by
    obtain ⟨hv, hmin, hstep, hx⟩ := hrun.2 (t+2)
    have hz0 := hstr _ (hmem _) _ hv hmin _ hstep
    rw [← hx, Real.rpow_zero,mul_one] at hz0
    have grow : g (t+2) ≤ h t := by
      change g (t+2) ≤ l*g (t+2)
      nlinarith only [mul_le_mul_of_nonneg_right hl.le (hg0 (t+2)).le]
    have gsq := pow_le_pow_left₀ (hg0 _).le grow 2
    change D t ≤ _
    exact le_trans hz0 (by
      change M₀ * (g (t+2))^2/2 ≤ M₀ * (h t)^2/2
      linarith only [mul_le_mul_of_nonneg_left gsq hM₀])
  have hw1 (t) : D t * (e t) ^ (1/2 : ℝ) ≤ M * (h t)^2 * G t / 2 := by
    obtain ⟨hv, hmin, hstep, hx⟩ := hrun.2 (t+2)
    have hw0 := hw _ (hmem _) _ hv hmin z hz _ hstep
    rw [← hx,show 1-(1/2:ℝ) = 1/2 by norm_num] at hw0
    have hG0 : 0 ≤ G t := (he t).trans (hG t)
    have hgap : fderiv ℝ f (x (t+2)) (x (t+2)-v (t+2)) = l * G t := by
      dsimp only [G]; field_simp
    rw [hgap] at hw0
    change D t * (e t) ^ (1/2:ℝ) ≤ M * (g (t+2))^2 / 2 * (l * G t) at hw0
    apply hw0.trans
    dsimp only [h]
    have hn : 0 ≤ M * (g (t+2))^2 * (l * G t) := by positivity
    nlinarith only [mul_le_mul_of_nonneg_right hl.le hn]
  have hd (t : ℕ) : (h (t+1))⁻¹ - (h t)⁻¹ = 1/(2*l) := by
    dsimp [h,g]
    push_cast
    field_simp
    ring
  let c := 1/l
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hc1 : c < 1 := (div_lt_one hl0).mpr hl
  let Q := (M/(2*(1-c))) ^ (1/(1/2:ℝ)) + M₀/2
  let K := max (e 0 / (h 0)^(2:ℝ)) (Q/(1-c))
  have hp := Real.rpow_pos_of_pos (hh0 0) (2:ℝ)
  have hK : 0 ≤ K := (div_nonneg (he 0) hp.le).trans (le_max_left _ _)
  have bound := weak_growth_upper (T := 0) (β := 2) (s := 1/2) (K := K)
    (c := c) (by norm_num) hM hM₀ hc0 hc1 (by norm_num) (by norm_num)
    le_rfl hh0 hh1 he hG hrec hs0 hw1 (fun t _ => (hd t).le.trans (by dsimp [c]; ring_nf; rfl))
    hK ((div_le_iff₀ hp).mp (le_max_left _ _)) (by
      rw [mul_comm (1-c)]
      exact (div_le_iff₀ (sub_pos.mpr hc1)).mp (le_max_right _ _))
  refine ⟨K*(2*l)^2, by positivity, ?_⟩
  intro t ht
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
  have b := bound j (Nat.zero_le _)
  rw [Real.rpow_two] at b
  dsimp only [h,g,e] at b
  rw [Nat.add_comm 2 j]
  apply b.trans
  apply le_of_eq
  rw [mul_pow,div_pow]
  ring

/-- Quadratic error bounds amplify the gap uniformly when every minimizer
is stationary, even if the nearest minimizer varies along the trajectory. -/
theorem fw_stationary_critical {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {f : E → ℝ} {x v : ℕ → E} {z : E} {L μ α : ℝ}
    (hC : IsCompact C) (hconv : ConvexOn ℝ C f) (hd : ∀ w ∈ C, DifferentiableAt ℝ f w)
    (hz : z ∈ minimizers C f) (hL : 0 < L) (hμ : 0 < μ) (hα : 0 < α)
    (hs : IsSmoothOn C f L) (huc : IsUniformlyConvexSet C α 2)
    (heb : IsHolderErrorBound C f μ (1/2)) (hstat : ∀ w ∈ minimizers C f, fderiv ℝ f w = 0)
    (hrun : IsFWRun C (fderiv ℝ f) x v (fun t => 2/((t:ℝ)+2))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ≥ 2, f (x t)-f z ≤ K / ((t:ℝ)+2)^2 := by
  let B := L * μ^2 / 2
  let τ := 1/(2*(B+1))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hp : 0 < 2*(B+1) := by linarith
  have hτ : τ ∈ Ioo (0:ℝ) 1 := ⟨one_div_pos.mpr hp,(div_lt_one hp).mpr (by linarith)⟩
  have hc : B*τ < 1 := by
    dsimp [τ]; rw [mul_one_div, div_lt_one hp]; linarith
  let lam := (1 - B*τ^2)/(1-τ)
  have hl : 1 < lam := by
    apply (lt_div_iff₀ (sub_pos.mpr hτ.2)).mpr
    nlinarith only [mul_lt_mul_of_pos_right hc hτ.1]
  have hmem := hrun.mem hconv.1
  have hcont : ContinuousOn f C := fun w hw => (hd w hw).continuousAt.continuousWithinAt
  have hMc : IsCompact (minimizers C f) := by
    have hMeq : minimizers C f = C ∩ f ⁻¹' Iic (f z) := by
      ext w
      constructor
      · rintro ⟨hw,hm⟩; exact ⟨hw,hm z hz.1⟩
      · rintro ⟨hw,hle⟩; exact ⟨hw,fun y hy => le_trans hle (hz.2 y hy)⟩
    rw [hMeq]
    exact hC.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed hC.isClosed isClosed_Iic)
      Set.inter_subset_left
  have hg := Lemmata.FWAffineOpenLoop.Proof.uniform_weak_growth C f α 2 L μ (1/2) hC hconv hd huc hα (by norm_num)
    hL.le hs heb hμ (by constructor <;> norm_num)
  norm_num1 at hg
  rw [Real.rpow_one] at hg
  have H : 0 < L * (μ/α) := by positivity
  have hzero := Lemmata.FWAffineOpenLoop.Proof.smooth_strong_growth C f L hconv.1 hC.isBounded hL.le hs
  apply fw_critical_harmonic hconv hz H (by positivity) hl hzero hg hrun
  intro t
  obtain ⟨w,hw,hnear⟩ := hMc.exists_infDist_eq_dist ⟨z,hz⟩ (x t)
  have hv : f w = f z := le_antisymm (hw.2 _ hz.1) (hz.2 _ hw.1)
  have he : 0 ≤ f (x t)-f z := sub_nonneg.mpr (hz.2 _ (hmem t))
  have hdist := heb (x t) (hmem t) z hz
  rw [hnear,dist_eq_norm,← Real.sqrt_eq_rpow] at hdist
  have hd2 := pow_le_pow_left₀ (norm_nonneg _) hdist 2
  rw [mul_pow,Real.sq_sqrt he,← hv] at hd2
  have amp := stationary_gap_amplification hconv (hd _ (hmem t)) hs hL.le (hmem t) hw
    (hstat _ hw) (hrun.2 t).2.1 hd2 hτ hc
  simpa only [hv] using amp.2

/-- A nonstationary constrained minimizer on a power-two uniformly convex
set is the unique minimizer. First-order optimality and the quantitative
scaling inequality supply this conclusion without a boundary chart. -/
theorem nonstationary_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {f : E → ℝ} {z : E} {α : ℝ}
    (hconv : ConvexOn ℝ C f) (hd : DifferentiableAt ℝ f z)
    (hz : z ∈ minimizers C f) (hα : 0 < α) (huc : IsUniformlyConvexSet C α 2)
    (hn : fderiv ℝ f z ≠ 0) :
    ∀ w ∈ minimizers C f, w = z := by
  have hopt (y) (hy : y ∈ C) : fderiv ℝ f z z ≤ fderiv ℝ f z y := by
    have h := fderiv_le_of_slope_le (d := y-z) (f := fun s => - f s) hd.neg (A := 0) (B := 0)
      (fun s hs => by
        simp only [mul_zero,sub_zero]
        apply div_nonpos_of_nonpos_of_nonneg _ hs.1.le
        linarith only [hz.2 _ (hconv.1.add_smul_sub_mem hz.1 hy ⟨hs.1.le,hs.2.le⟩)])
    rw [fderiv_fun_neg,zero_sub,neg_zero] at h
    simp only [neg_apply,map_sub] at h
    linarith
  intro w hw
  have hsc := uniformlyConvex_scaling huc (fderiv ℝ f z) hz.1 hopt hw.1
  have htan := convexOn_add_fderiv_le hconv hz.1 hd hw.1
  have hle := hw.2 z hz.1
  rw [Real.rpow_two] at hsc
  by_contra hnw
  have hp : 0 < α * ‖fderiv ℝ f z‖ * ‖w-z‖^2 :=
    mul_pos (mul_pos hα (norm_pos_iff.mpr hn)) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hnw)))
  linarith

open Lemmata.FWOpenLoop

/-- The canonical critical geometric rate for a continuous gradient in the
chosen normed space. Apply in the affine hull when using its intrinsic norm. -/
theorem fw_geometric_critical {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {f : E → ℝ} {x v : ℕ → E} {z : E} {L μ α : ℝ}
    (hC : IsCompact C) (hconv : ConvexOn ℝ C f) (hd : ∀ w ∈ C, DifferentiableAt ℝ f w)
    (hder : ContinuousOn (fderiv ℝ f) C)
    (hz : z ∈ minimizers C f) (hL : 0 < L) (hμ : 0 < μ) (hα : 0 < α)
    (hs : IsSmoothOn C f L) (huc : IsUniformlyConvexSet C α 2)
    (heb : IsHolderErrorBound C f μ (1/2))
    (hrun : IsFWRun C (fderiv ℝ f) x v (fun t => 2/((t:ℝ)+2))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ T : ℕ, ∀ t ≥ T, f (x t)-f z ≤ K / ((t:ℝ)+1)^2 := by
  by_cases hstat : ∀ w ∈ minimizers C f, fderiv ℝ f w = 0
  · obtain ⟨K,hK,h⟩ := fw_stationary_critical hC hconv hd hz hL hμ hα hs huc heb hstat hrun
    refine ⟨K,hK,2,fun t ht => (h _ ht).trans ?_⟩
    apply div_le_div_of_nonneg_left hK (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) t]
  push Not at hstat
  obtain ⟨w,hw,hn⟩ := hstat
  have unq := nonstationary_unique hconv (hd _ hw.1) hw hα huc hn
  have pos (y) (hy : y ∈ C) : 0 < ‖fderiv ℝ f y‖ := by
    apply norm_pos_iff.mpr
    intro hy0
    have hm : y ∈ minimizers C f := by
      refine ⟨hy,fun k hk => ?_⟩
      have h := convexOn_add_fderiv_le hconv hy (hd _ hy) hk
      simpa only [hy0,zero_apply,add_zero] using h
    exact hn (unq y hm ▸ hy0)
  obtain ⟨y,hy,hymin⟩ := hC.exists_isMinOn ⟨w,hw.1⟩ hder.norm
  let m := ‖fderiv ℝ f y‖
  have hm : 0 < m := pos _ hy
  have hs1 := Lemmata.FWAffineOpenLoop.Proof.uniform_strong_growth C f α 2 L m hconv.1 huc
    hα (by norm_num) hL.le hm hs (fun k hk => hymin hk)
  norm_num1 at hs1
  let M' := L * (α*m)^(-(1:ℝ))
  have hp : 0 < M' := by dsimp [M']; positivity
  have hg1 : IsStrongGrowth C f M' 1 := by simpa only [M'] using hs1
  have hr : IsFWRun C (fderiv ℝ f) x v (fun t => eta 2 t) := by
    simpa only [eta,Int.cast_natCast] using hrun
  have hpd := (Lemmata.FWAffineOpenLoop.Proof.pd_rate_strong_one C f M' 2 x v z hconv hd hz
    hp (by norm_num) hg1 hr).1
  let S : ℕ := max 1 ⌈(2:ℝ)*M'/2-2⌉₊
  let A := pdGap f x v S * Real.exp (M' * 2^2 / (2*S)) / (eta 2 ((S:ℤ)-1))^2
  have ha : 0 ≤ A := by
    dsimp only [A]
    have := pd_nonneg hconv hd hz hr S
    positivity
  refine ⟨4*A,by positivity,S,?_⟩
  intro t ht
  have h := (pd_ge_subopt hconv hd hz hr t).trans (hpd t ht)
  apply h.trans
  change pdGap f x v S * (eta 2 ((t:ℤ)-1)/eta 2 ((S:ℤ)-1))^2 *
      Real.exp (M' * 2^2 / (2*S)) ≤ _
  have het : eta 2 ((t:ℤ)-1) = 2/((t:ℝ)+1) := by unfold eta; push_cast; ring
  rw [het]
  apply le_of_eq
  dsimp only [A]
  simp only [div_pow]
  ring

end Lemmata.FWSharpRates
