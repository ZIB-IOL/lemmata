module

public import Lemmata.FWLogAdaptive.Statement
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic

@[expose] public section
namespace Lemmata.FWSharpRates

open Filter Finset Topology
open Lemmata.FWLogAdaptive

/-- The radial mean for the canonical harmonic schedule, including its full first step. -/
theorem harmonic_radial_sum (u δ : ℕ → ℝ)
    (h : ∀ t, u (t+1) = (1 - etaG (fun _ => 2) t) * u t + etaG (fun _ => 2) t * δ t)
    (t : ℕ) :
    (t : ℝ) * (t+1) * u t = ∑ i ∈ range t, 2 * ((i : ℝ)+1) * δ i := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← ih, h n]
    simp only [etaG, Nat.cast_succ]
    have hn : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring

/-- A bounded-jump comparison: outside a prescribed interval a positive amount
times the step size is lost. Divergent cumulative steps force eventual entry,
and the comparison then keeps the iterates inside the interval. -/
private theorem dissipative_entry (e g : ℕ → ℝ) (T : ℕ) {r : ℝ} (hr : 0 < r)
    (he : ∀ n, 0 ≤ e n)
    (hg : ∀ n ≥ T, 0 ≤ g n ∧ g n ≤ 1)
    (h : ∀ n ≥ T, e (n+1) ≤ (1 - g n / 2) * e n + g n * r / 4)
    (hdiv : Tendsto (fun n => ∑ i ∈ range n, g i) atTop atTop) :
    ∃ N ≥ T, ∀ n ≥ N, e n ≤ r := by
  have enter : ∃ n ≥ T, e n ≤ r := by
    by_contra! hn
    have bound (n : ℕ) (hT : T ≤ n) :
        e n + (r/4) * ((∑ i ∈ range n, g i) - ∑ i ∈ range T, g i) ≤ e T := by
      induction n, hT using Nat.le_induction with
      | base => simp
      | succ n hT ih =>
        rw [sum_range_succ]
        have hs := h n hT
        have hb := mul_le_mul_of_nonneg_left (hn n hT).le (hg n hT).1
        linarith only [ih, hs, hb]
    have hbig := (tendsto_atTop.1 hdiv)
      ((∑ i ∈ range T, g i) + 4 * (e T + 1)/r)
    obtain ⟨n,hn₁,hn₂⟩ := (hbig.and (eventually_ge_atTop T)).exists
    have hgap : 4 * (e T + 1)/r ≤ (∑ i ∈ range n, g i) - ∑ i ∈ range T, g i := by linarith
    have hh := (div_le_iff₀ hr).mp hgap
    linarith [bound n hn₂, he n]
  obtain ⟨N,hTN,hN⟩ := enter
  refine ⟨N,hTN,?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hN
  | succ n hn ih =>
    have hT := hTN.trans hn
    have hg' := hg n hT
    have hk : 0 ≤ 1 - g n / 2 := by linarith
    have hm := mul_le_mul_of_nonneg_left ih hk
    linarith only [h n hT, hm, mul_nonneg hg'.1 hr.le]

/-- Convergence of a perturbed weighted average with divergent cumulative steps.
In the lag equation the variable is the radial lag divided by its proposed
leading term; the multiplier and forcing coefficients both tend to one. -/
theorem normalized_lag_tendsto (x g A B : ℕ → ℝ)
    (hg : ∀ n, 0 < g n) (hg0 : Tendsto g atTop (𝓝 0))
    (hgdiv : Tendsto (fun n => ∑ i ∈ range n, g i) atTop atTop)
    (hA : Tendsto A atTop (𝓝 1)) (hB : Tendsto B atTop (𝓝 1))
    (hrec : ∀ᶠ n in atTop, x (n+1) = (1-g n * A n)*x n + g n * B n) :
    Tendsto x atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let r := ε / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hAB : Tendsto (fun n => |B n - A n|) atTop (𝓝 0) := by
    simpa using (hB.sub hA).abs
  have hgA : Tendsto (fun n => g n * A n) atTop (𝓝 0) := by simpa using hg0.mul hA
  have htail : ∀ᶠ n in atTop, g n ≤ 1 ∧ 1/2 ≤ A n ∧ g n * A n ≤ 1 ∧
      |B n-A n| ≤ r/4 ∧ x (n+1) = (1-g n*A n)*x n + g n*B n := by
    filter_upwards [hg0.eventually_le_const (by norm_num : (0:ℝ)<1),
      hA.eventually_const_le (by norm_num : (1/2:ℝ)<1),
      hgA.eventually_le_const (by norm_num : (0:ℝ)<1),
      hAB.eventually_le_const (by positivity : (0:ℝ)<r/4),hrec] with n h1 h2 h3 h4 h5
    exact ⟨h1,h2,h3,h4,h5⟩
  obtain ⟨T,hT⟩ := eventually_atTop.1 htail
  let e := fun n => |x n-1|
  have hs (n : ℕ) (hn : T ≤ n) : e (n+1) ≤ (1-g n/2)*e n + g n*r/4 := by
    obtain ⟨_,h2,h3,h4,h5⟩ := hT n hn
    have hid : x (n+1) - 1 = (1-g n*A n)*(x n-1) + g n*(B n-A n) := by rw [h5]; ring
    dsimp [e]
    rw [hid]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1-g n*A n),
      abs_of_pos (hg n)]
    have hhalf := mul_le_mul_of_nonneg_left h2 (hg n).le
    have hmul := mul_le_mul_of_nonneg_right (show 1-g n * A n ≤ 1-g n/2 by linarith)
      (abs_nonneg (x n-1))
    linarith [mul_le_mul_of_nonneg_left h4 (hg n).le]
  obtain ⟨N,_,hN⟩ := dissipative_entry e g T hr (fun n => abs_nonneg _)
    (fun n hn => ⟨(hg n).le,(hT n hn).1⟩) hs hgdiv
  exact ⟨N,fun n hn => by
    rw [Real.dist_eq]
    exact (hN n hn).trans_lt (by dsimp [r]; linarith)⟩


/-- Both published canonical schedules have divergent cumulative step sizes:
more generally every parameter sequence bounded below by one has this property. -/
theorem etaG_cumulative_atTop (g : ℕ → ℝ) (hg : ∀ n, 1 ≤ g n) :
    Tendsto (fun n => ∑ i ∈ range n, etaG g i) atTop atTop := by
  apply tendsto_atTop_mono _ Real.tendsto_sum_range_one_div_nat_succ_atTop
  intro n
  apply sum_le_sum
  intro i _
  change 1 / ((i:ℝ)+1) ≤ g i / ((i:ℝ)+g i)
  have h := hg i
  have hi : (0:ℝ) ≤ i := i.cast_nonneg
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left h hi]

theorem log_step_cumulative_atTop :
    Tendsto (fun n => ∑ i ∈ range n, etaG logStep i) atTop atTop := by
  apply etaG_cumulative_atTop
  intro t
  unfold logStep
  have ht : (0:ℝ) ≤ t := t.cast_nonneg
  linarith [Real.log_nonneg (show 1 ≤ (t:ℝ)+1 by linarith)]

/-- Normalize an exact radial lag recurrence by a positive comparison weight.
The two difference-limit hypotheses are scale-sensitive: the weight changes
by little-o of the step and the forcing has leading term step times weight. -/
theorem lag_ratio_of_forcing (E W g Δ : ℕ → ℝ)
    (hW : ∀ n, 0 < W n) (hg : ∀ n, 0 < g n) (hg0 : Tendsto g atTop (𝓝 0))
    (hgdiv : Tendsto (fun n => ∑ i ∈ range n, g i) atTop atTop)
    (hslow : Tendsto (fun n => (1-W n/W (n+1))/g n) atTop (𝓝 0))
    (hforce : Tendsto (fun n => Δ n/(g n*W (n+1))) atTop (𝓝 1))
    (hrec : ∀ᶠ n in atTop, E (n+1) = (1-g n)*E n + Δ n) :
    Tendsto (fun n => E n/W n) atTop (𝓝 1) := by
  let C := fun n => (1-W n/W (n+1))/g n
  let R := fun n => W n/W (n+1)
  have hR : Tendsto R atTop (𝓝 1) := by
    have hh : Tendsto (fun n => 1 - C n*g n) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub (hslow.mul hg0))
    convert hh using 1
    funext n
    dsimp [C,R]
    field_simp [ne_of_gt (hg n)]
    ring
  apply normalized_lag_tendsto (fun n => E n/W n) g
    (fun n => C n+R n) (fun n => Δ n/(g n*W (n+1))) hg hg0 hgdiv
    (by simpa [C] using hslow.add hR) hforce
  filter_upwards [hrec] with n hn
  dsimp [C,R]
  rw [hn]
  field_simp [ne_of_gt (hg n), ne_of_gt (hW n), ne_of_gt (hW (n+1))]
  ring


/-- A weighted radial recursion on a slowly varying scale.  The derivative of
its relative weight over one step determines the coefficient of the limit. -/
theorem radial_mean_tracking (u δ g W : ℕ → ℝ) {D b : ℝ} (hD : 0 < D) (hb : b < 1)
    (hW : ∀ n, 0 < W n) (hg : ∀ n, 0 < g n) (hg0 : Tendsto g atTop (𝓝 0))
    (hgdiv : Tendsto (fun n => ∑ i ∈ range n, g i) atTop atTop)
    (hslow : Tendsto (fun n => (W n/W (n+1)-1)/g n) atTop (𝓝 b))
    (hforce : Tendsto (fun n => δ n/W n) atTop (𝓝 D))
    (hrec : ∀ᶠ n in atTop, u (n+1) = (1-g n)*u n + g n*δ n) :
    Tendsto (fun n => u n/W n) atTop (𝓝 (D/(1-b))) := by
  let c := 1-b
  have hc : 0 < c := by dsimp [c]; linarith
  let U := D/c
  have hU : 0 < U := div_pos hD hc
  let R := fun n => W n/W (n+1)
  let Q := fun n => (R n-1)/g n
  have hR : Tendsto R atTop (𝓝 1) := by
    have hh : Tendsto (fun n => Q n*g n + 1) atTop (𝓝 1) := by
      simpa using (hslow.mul hg0).add_const 1
    convert hh using 1
    funext n
    dsimp [Q,R]
    field_simp [ne_of_gt (hg n)]
    ring
  have hA : Tendsto (fun n => (R n-Q n)/c) atTop (𝓝 1) := by
    have hh := (hR.sub hslow).div_const c
    simpa [c, sub_ne_zero.mpr (ne_of_gt hb)] using hh
  have hB : Tendsto (fun n => δ n/W n * R n / (c*U)) atTop (𝓝 1) := by
    have hh := (hforce.mul hR).div_const (c*U)
    have hcu : c*U=D := by dsimp [U]; field_simp
    simpa only [hcu, mul_one, div_self hD.ne'] using hh
  have hcg0 : Tendsto (fun n => c*g n) atTop (𝓝 0) := by simpa using hg0.const_mul c
  have hcgdiv : Tendsto (fun n => ∑ i ∈ range n, c*g i) atTop atTop := by
    simpa [← Finset.mul_sum] using hgdiv.const_mul_atTop hc
  have hN := normalized_lag_tendsto (fun n => u n/W n/U) (fun n => c*g n)
    (fun n => (R n-Q n)/c) (fun n => δ n/W n * R n/(c*U))
    (fun n => mul_pos hc (hg n)) hcg0 hcgdiv hA hB (by
    filter_upwards [hrec] with n hn
    rw [hn]
    dsimp [R,Q]
    field_simp [hc.ne', hU.ne', (hg n).ne', (hW n).ne', (hW (n+1)).ne']
    ring)
  simpa [U, c, hD.ne', sub_ne_zero.mpr (ne_of_gt hb)] using hN.mul_const U

/-- The harmonic schedule applied to inputs of order step^j, 0<j<2, gives
the radial coefficient 2D/(2-j) without a separate weighted-power-sum axiom. -/
theorem harmonic_mean_leading (u δ : ℕ → ℝ) {D j : ℝ} (hD : 0 < D) (hj : j < 2)
    (hforce : Tendsto (fun n => δ n / etaG (fun _ => 2) n ^ j) atTop (𝓝 D))
    (hrec : ∀ n, u (n+1) = (1-etaG (fun _ => 2) n)*u n + etaG (fun _ => 2) n*δ n) :
    Tendsto (fun n => u n / etaG (fun _ => 2) n ^ j) atTop (𝓝 (2*D/(2-j))) := by
  let g := etaG (fun _ => 2)
  have hg (n : ℕ) : 0 < g n := by dsimp [g,etaG]; positivity
  have hg0 : Tendsto g atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hr (n : ℕ) : g n^j / g (n+1)^j = (1+g n/2)^j := by
    rw [← Real.div_rpow (hg n).le (hg (n+1)).le]
    congr 1
    dsimp [g,etaG]
    push_cast
    field_simp
    ring
  have hd : HasDerivAt (fun s : ℝ => s^j) j 1 := by
    simpa using (Real.hasDerivAt_rpow_const (p:=j) (x:=1) (Or.inl one_ne_zero))
  have hgpos : Tendsto (fun n => g n/2) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using hg0.div_const 2, Eventually.of_forall (fun n => by
      exact div_pos (hg n) (by norm_num))⟩
  have hh := (hd.tendsto_slope_zero_right.comp hgpos).div_const 2
  have hslow : Tendsto (fun n => (g n^j/g (n+1)^j-1)/g n) atTop (𝓝 (j/2)) := by
    convert hh using 1
    funext n
    rw [hr]
    simp only [Function.comp_apply, smul_eq_mul, Real.one_rpow]
    field_simp [(hg n).ne']
  have hl := radial_mean_tracking u δ g (fun n => g n^j) hD (b:=j/2) (by linarith)
    (fun n => Real.rpow_pos_of_pos (hg n) _) hg hg0 (etaG_cumulative_atTop _ (by norm_num))
    hslow hforce (Eventually.of_forall hrec)
  have he : D/(1-j/2) = 2*D/(2-j) := by
    have : (2:ℝ)-j≠0 := by linarith
    field_simp
  exact he ▸ hl

end Lemmata.FWSharpRates
