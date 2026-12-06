module

public import Lemmata.FWAffineOpenLoop.Strong
public import Lemmata.FWLogAdaptive.Product
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! A scalar form of the weak-growth primal upper estimate.  The recurrence
is the Bregman identity along each chosen Frank--Wolfe segment. -/

namespace Lemmata.FWSharpRates

/-- When the error exceeds the threshold, weak growth absorbs a fixed fraction
of the Frank--Wolfe descent. -/
theorem weak_high_step {e next gap D g M c s : ℝ}
    (hs : 0 < s) (hM : 0 < M) (hcn : 0 ≤ c) (hc : c < 1) (hg : 0 < g)
    (he : 0 ≤ e) (hgap : e ≤ gap)
    (hstep : next ≤ e - g * gap + D)
    (hweak : D * e ^ s ≤ M * g ^ 2 * gap / 2)
    (hbig : ((M / (2 * (1-c))) * g) ^ (1/s) ≤ e) :
    next ≤ (1 - c*g) * e := by
  have hden : 0 < 2 * (1-c) := by linarith
  have hx : 0 < M / (2 * (1-c)) * g := by positivity
  have hepos : 0 < e := lt_of_lt_of_le (Real.rpow_pos_of_pos hx _) hbig
  have hxpow := Real.rpow_le_rpow (Real.rpow_pos_of_pos hx _).le hbig hs.le
  rw [← Real.rpow_mul hx.le, show (1/s)*s = 1 by field_simp, Real.rpow_one] at hxpow
  have hdiv : M * g / (2 * (1-c)) ≤ e^s := by
    convert hxpow using 1
    ring
  have hmg := (div_le_iff₀ hden).mp hdiv
  have hnon : 0 ≤ g * gap := mul_nonneg hg.le (he.trans hgap)
  have hprod := mul_le_mul_of_nonneg_right hmg hnon
  have habsorb : D ≤ (1-c)*g*gap := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hepos s)
    nlinarith only [hweak, hprod]
  have hcg : 0 ≤ c*g := mul_nonneg hcn hg.le
  nlinarith only [hstep, habsorb, mul_le_mul_of_nonneg_left hgap hcg]

/-- Below the threshold, strong zero growth bounds the additive curvature
error.  The two powers collapse to any exponent no larger than their minimum. -/
theorem weak_low_step {e next gap D g M M₀ c s β : ℝ}
    (hM : 0 < M) (hM₀ : 0 ≤ M₀) (hc : c < 1)
    (hg : 0 < g) (hg1 : g ≤ 1) (he : 0 ≤ e) (hgap : e ≤ gap)
    (hstep : next ≤ e - g * gap + D) (hzero : D ≤ M₀ * g ^ 2 / 2)
    (hβa : β ≤ 1/s) (hβ2 : β ≤ 2)
    (hsmall : e ≤ ((M / (2*(1-c))) * g) ^ (1/s)) :
    next ≤ ((M / (2*(1-c))) ^ (1/s) + M₀/2) * g ^ β := by
  have hden : 0 < 2*(1-c) := by linarith
  have hbase : 0 ≤ M / (2*(1-c)) := (div_pos hM hden).le
  rw [Real.mul_rpow hbase hg.le] at hsmall
  have hp := Real.rpow_le_rpow_of_exponent_ge hg hg1 hβa
  have hq := Real.rpow_le_rpow_of_exponent_ge hg hg1 hβ2
  rw [Real.rpow_two] at hq
  have hMpow := Real.rpow_nonneg hbase (1/s)
  nlinarith only [hstep, hzero, hsmall, mul_nonneg hg.le (he.trans hgap),
    mul_le_mul_of_nonneg_left hp hMpow, mul_le_mul_of_nonneg_left hq hM₀]

/-- The schedule inequality, proved directly by exponentiating the tangent
bound for the logarithm.  Negative reciprocal increments require no case split. -/
theorem reciprocal_schedule_step {g g' β c : ℝ} (hg : 0 < g) (hg' : 0 < g')
    (hβ : 0 < β) (hd : g'⁻¹ - g⁻¹ ≤ c/β) :
    (1-c*g) * g^β ≤ g'^β := by
  let x : ℝ := g / g'
  have hx : 0 < x := div_pos hg hg'
  have hid : x - 1 = (g'⁻¹ - g⁻¹) * g := by
    dsimp [x]
    field_simp
  have hlog := Real.log_le_sub_one_of_pos hx
  have hdx : β * (x-1) ≤ c*g := by
    rw [hid]
    have h := (le_div_iff₀ hβ).mp hd
    nlinarith only [mul_le_mul_of_nonneg_right h hg.le]
  have hexp := Real.add_one_le_exp (-β * Real.log x)
  have ht : 1 - c*g ≤ x ^ (-β) := by
    rw [Real.rpow_def_of_pos hx]
    rw [mul_comm (Real.log x) (-β)]
    nlinarith only [hdx,hexp,mul_le_mul_of_nonneg_left hlog hβ.le]
  have hpow : x ^ (-β) * g^β = g'^β := by
    dsimp [x]
    rw [Real.rpow_neg (div_nonneg hg.le hg'.le), Real.div_rpow hg.le hg'.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hg β),
      ne_of_gt (Real.rpow_pos_of_pos hg' β)]
  exact (mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hg.le β)).trans hpow.le

/-- Finite-tail, pointwise primal estimate under strong zero and weak growth.
Taking s=1-r and β=min(1/s,2) gives the weak-growth exponent. -/
theorem weak_growth_upper {e g gap D : ℕ → ℝ} {M M₀ c s β K : ℝ} {T : ℕ}
    (hs : 0 < s) (hM : 0 < M) (hM₀ : 0 ≤ M₀)
    (hc : 0 ≤ c) (hc1 : c < 1) (hβ : 0 < β)
    (hβa : β ≤ 1/s) (hβ2 : β ≤ 2)
    (hg : ∀ t, 0 < g t) (hg1 : ∀ t, g t ≤ 1)
    (he : ∀ t, 0 ≤ e t) (hgap : ∀ t, e t ≤ gap t)
    (hstep : ∀ t, e (t+1) ≤ e t - g t * gap t + D t)
    (hzero : ∀ t, D t ≤ M₀ * g t ^ 2 / 2)
    (hweak : ∀ t, D t * e t ^ s ≤ M * g t ^ 2 * gap t / 2)
    (hd : ∀ t ≥ T, (g (t+1))⁻¹ - (g t)⁻¹ ≤ c/β)
    (hK : 0 ≤ K) (hbase : e T ≤ K * g T ^ β)
    (hfloor : (M / (2*(1-c))) ^ (1/s) + M₀/2 ≤ (1-c)*K) :
    ∀ t ≥ T, e t ≤ K * g t ^ β := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact hbase
  | succ t ht ih =>
    have hfac : 0 ≤ 1-c*g t := by
      nlinarith only [mul_le_mul_of_nonneg_left (hg1 t) hc, hc1]
    have hsched := reciprocal_schedule_step (hg t) (hg (t+1)) hβ (hd t ht)
    have hh : e (t+1) ≤ (1-c*g t)*K*g t ^ β := by
      by_cases hlarge : ((M / (2*(1-c))) * g t) ^ (1/s) ≤ e t
      · have h := weak_high_step hs hM hc hc1 (hg t) (he t) (hgap t)
          (hstep t) (hweak t) hlarge
        calc
          e (t+1) ≤ (1-c*g t)*e t := h
          _ ≤ (1-c*g t)*(K*g t ^ β) := mul_le_mul_of_nonneg_left ih hfac
          _ = _ := by ring
      · have h := weak_low_step hM hM₀ hc1 (hg t) (hg1 t) (he t) (hgap t)
          (hstep t) (hzero t) hβa hβ2 (le_of_not_ge hlarge)
        apply h.trans
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hg t).le _)
        exact hfloor.trans (mul_le_mul_of_nonneg_right (by
          nlinarith only [mul_le_mul_of_nonneg_left (hg1 t) hc]) hK)
    calc
      e (t+1) ≤ (1-c*g t)*K*g t ^ β := hh
      _ = K*((1-c*g t)*g t^β) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsched hK

open Lemmata.FrankWolfe Lemmata.FWAffineOpenLoop Lemmata.FWLogAdaptive Filter

/-- Directly in the Lemmata Frank--Wolfe run and growth predicates. -/
theorem fw_weak_upper {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {f : E → ℝ} {x v : ℕ → E} {g : ℕ → ℝ} {xStar : E}
    {M M₀ r β c : ℝ} {T : ℕ}
    (hconv : ConvexOn ℝ C f) (hdiff : ∀ y ∈ C, DifferentiableAt ℝ f y)
    (hxs : xStar ∈ minimizers C f) (hr : r < 1) (hM : 0 < M) (hM₀ : 0 ≤ M₀)
    (hstrong : IsStrongGrowth C f M₀ 0) (hweak : IsWeakGrowth C f M r)
    (hrun : IsFWRun C (fderiv ℝ f) x v g) (hg : ∀ t, 0 < g t)
    (hc : 0 ≤ c) (hc1 : c < 1) (hβ : 0 < β)
    (hβa : β ≤ 1/(1-r)) (hβ2 : β ≤ 2)
    (hd : ∀ t ≥ T, (g (t+1))⁻¹ - (g t)⁻¹ ≤ c/β) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ≥ T, f (x t) - f xStar ≤ K * (g t)^β := by
  have hmem := hrun.mem hconv.1
  have hden : 0 < 1-c := by linarith
  have he (t : ℕ) : 0 ≤ f (x t) - f xStar := sub_nonneg.mpr (hxs.2 _ (hmem t))
  let Q := (M / (2*(1-c))) ^ (1/(1-r)) + M₀/2
  let K := max ((f (x T) - f xStar) / (g T)^β) (Q / (1-c))
  have hp : 0 < (g T)^β := Real.rpow_pos_of_pos (hg T) _
  have hK : 0 ≤ K := (div_nonneg (he T) hp.le).trans (le_max_left _ _)
  refine ⟨K,hK,weak_growth_upper (gap := fun t => fderiv ℝ f (x t) (x t - v t))
      (D := fun t => bregman f (x (t+1)) (x t)) (s := 1-r) (by linarith)
      hM hM₀ hc hc1 hβ hβa hβ2 hg (fun t => (hrun.2 t).2.2.1.2) he
      (hrun.primal_le_gap hconv hdiff hxs.1) ?_ ?_ ?_ hd hK ?_ ?_⟩
  · intro t
    linarith only [f_step hrun t]
  · intro t
    obtain ⟨hv, hmin, hη, hx⟩ := hrun.2 t
    have h := hstrong (x t) (hmem t) (v t) hv hmin (g t) hη
    simpa only [← hx,Real.rpow_zero,mul_one] using h
  · intro t
    obtain ⟨hv, hmin, hη, hx⟩ := hrun.2 t
    have h := hweak (x t) (hmem t) (v t) hv hmin xStar hxs (g t) hη
    rw [← hx] at h
    linarith only [h]
  · exact (div_le_iff₀ hp).mp (le_max_left _ _)
  · rw [mul_comm (1-c)]
    exact (div_le_iff₀ hden).mp (le_max_right _ _)

/-- An eventually upper-bounded real sequence with strict reciprocal limsup
admits the schedule tail of the run theorem. No sign condition is needed. -/
theorem reciprocal_limsup_tail {g : ℕ → ℝ} {β : ℝ} (hb : 0 < β)
    (hbounded : atTop.IsBoundedUnder (· ≤ ·) (fun t => (g (t+1))⁻¹ - (g t)⁻¹))
    (hlim : limsup (fun t => (g (t+1))⁻¹ - (g t)⁻¹) atTop < 1/β) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∃ T : ℕ, ∀ t ≥ T, (g (t+1))⁻¹ - (g t)⁻¹ ≤ c/β := by
  let d : ℕ → ℝ := fun t => (g (t+1))⁻¹ - (g t)⁻¹
  have h : max 0 (limsup d atTop * β) < 1 :=
    max_lt (by norm_num) ((lt_div_iff₀ hb).mp hlim)
  obtain ⟨c,dl,cr⟩ := exists_between h
  have dh : limsup d atTop < c/β := (lt_div_iff₀ hb).mpr ((le_max_right _ _).trans_lt dl)
  have ht := eventually_atTop.1 ((eventually_lt_of_limsup_lt dh hbounded).mono fun _ hi => hi.le)
  exact ⟨c,(le_max_left _ _).trans dl.le,cr,ht⟩

/-- The canonical Wirth--Peña--Pokutta logarithmic schedule already satisfies
the needed reciprocal increment bound from time seven. -/
theorem log_reciprocal_bound (t : ℕ) (ht : 7 ≤ t) :
    (etaG logStep (t+1))⁻¹ - (etaG logStep t)⁻¹ ≤ (1:ℝ)/4 := by
  let l := logStep
  have pos (t : ℕ) : 0 < l t := lt_of_lt_of_le (by norm_num) (logStep_isAdmissible.1 t)
  have mon : l t ≤ l (t+1) := logStep_isAdmissible.2.1 (Nat.le_succ t)
  have invform (t : ℕ) : (etaG l t)⁻¹ = (t : ℝ)/(l t) + 1 := by
    unfold etaG
    rw [inv_div]
    field_simp [(pos t).ne']
  have low : 4 ≤ l t := by
    have h7 : (7 : ℝ) ≤ t := by exact_mod_cast ht
    have h8 : (2:ℝ)^3 ≤ (t:ℝ)+1 := by norm_num; linarith
    have hl := Real.log_le_log (by norm_num : 0 < (2:ℝ)^3) h8
    rw [Real.log_pow] at hl
    dsimp [l,logStep]
    norm_num1 at hl
    have htwo : (2/3 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    linarith only [hl,htwo]
  change (etaG l (t+1))⁻¹ - (etaG l t)⁻¹ ≤ _
  rw [invform,invform,Nat.cast_add_one]
  have hp := div_le_div_of_nonneg_left (show 0 ≤ (t:ℝ)+1 by positivity) (pos t) mon
  have hq : 1/l t ≤ 1/4 := (one_div_le_one_div_of_le (by norm_num) low)
  rw [add_div (t:ℝ) 1 (l t)] at hp
  linarith only [hp,hq]

/-- Sharp log-adaptive upper estimate, for the actual Lemmata predicates and
canonical step schedule, with a uniform bound over every iterate from time 7. -/
theorem fw_log_weak_upper {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {f : E → ℝ} {x v : ℕ → E} {xStar : E} {M M₀ r : ℝ}
    (hconv : ConvexOn ℝ C f) (hdiff : ∀ y ∈ C, DifferentiableAt ℝ f y)
    (hxs : xStar ∈ minimizers C f) (hr : r < 1) (hM : 0 < M) (hM₀ : 0 ≤ M₀)
    (hstrong : IsStrongGrowth C f M₀ 0) (hweak : IsWeakGrowth C f M r)
    (hrun : IsFWRun C (fderiv ℝ f) x v (etaG logStep)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ≥ 7, f (x t) - f xStar ≤
      K * (etaG logStep t)^(min (1 / (1-r)) 2) := by
  have hs : 0 < 1-r := by linarith
  have hb : 0 < min (1/(1-r)) 2 := lt_min (by positivity) (by norm_num)
  apply fw_weak_upper hconv hdiff hxs hr hM hM₀ hstrong hweak hrun
    (etaG_pos logStep_isAdmissible.1) (c := 1/2) (by norm_num) (by norm_num)
    hb (min_le_left _ _) (min_le_right _ _)
  intro t ht
  apply (log_reciprocal_bound t ht).trans
  apply (le_div_iff₀ hb).mpr
  linarith only [min_le_right (1/(1-r)) (2:ℝ)]

end Lemmata.FWSharpRates
