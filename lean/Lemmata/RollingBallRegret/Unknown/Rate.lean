module

public import Lemmata.RollingBallRegret.Unknown.Statement
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic

/-! The logarithmic rate, including the continuous zero guess and the ball
endpoint. Its inverse budget rule uses only public parameters. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open Set Filter
open scoped Topology
variable {x y D L z b r : ℝ} {T m : ℕ}

noncomputable def logRatio (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.log (1 + x) / x

theorem logRatio_bounds (hx : 0 ≤ x) : 2 / (x + 2) ≤ logRatio x ∧ logRatio x ≤ 1 := by
  rcases hx.eq_or_lt with h | h
  · subst x
    norm_num [logRatio]
  rw [logRatio, ite_eq_right h.ne']
  constructor
  · rw [le_div_iff₀ h, div_mul_eq_mul_div]
    exact Real.le_log_one_add_of_nonneg hx
  · rw [div_le_iff₀ h]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith)]

theorem logRatio_pos (hx : 0 ≤ x) : 0 < logRatio x :=
  lt_of_lt_of_le (by positivity) (logRatio_bounds hx).1

theorem logRatio_anti : AntitoneOn logRatio (Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  rcases hx.eq_or_lt with h | h
  · subst x
    simpa [logRatio] using (logRatio_bounds hy).2
  rcases hxy.eq_or_lt with he | hlt
  · rw [he]
  have h' := h.trans hlt
  have hsec := strictConcaveOn_log_Ioi.secant_strict_mono (zero_lt_one' ℝ)
    (show 0 < 1 + x by linarith) (show 0 < 1 + y by linarith)
    (by linarith) (by linarith) (by linarith)
  simpa [logRatio, h.ne', h'.ne'] using hsec.le

theorem logRatio_continuous : ContinuousOn logRatio (Ici 0) := by
  intro x hx
  change 0 ≤ x at hx
  rcases hx.eq_or_lt with h | h
  · subst x
    have hc : ContinuousAt (fun y : ℝ => 2 / (y + 2)) 0 := by fun_prop (disch := norm_num)
    have hl : Tendsto (fun y : ℝ => 2 / (y + 2)) (𝓝[≥] 0) (𝓝 (logRatio 0)) := by
      simpa [logRatio] using (hc.continuousWithinAt (s := Ici 0)).tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl
      (show Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[≥] 0) (𝓝 (logRatio 0)) by
        simp [logRatio])
      (eventually_mem_nhdsWithin.mono fun _ hy => (logRatio_bounds hy).1)
      (eventually_mem_nhdsWithin.mono fun _ hy => (logRatio_bounds hy).2)
  · have hc : ContinuousAt (fun y => Real.log (1 + y) / y) x := by
      fun_prop (disch := positivity)
    apply ContinuousAt.continuousWithinAt
    exact hc.congr (by
      filter_upwards [lt_mem_nhds h] with y hy
      simp [logRatio, ne_of_gt hy])

/-- The factor multiplying `√(T/m)`, written so that both endpoints evaluate
without a singular quotient. -/
noncomputable def penalty (D z b : ℝ) : ℝ :=
  (D - 2 * b) * z * logRatio (b / (D - 2 * b) * z)

theorem penalty_bounds (hz : 0 < z) (hb : b ∈ Icc 0 (D / 2)) :
    0 ≤ penalty D z b ∧ penalty D z b ≤ (D - 2 * b) * z := by
  have hd : 0 ≤ D - 2 * b := by linarith [hb.2]
  have ha := hb.1
  have hx : 0 ≤ b / (D - 2 * b) * z := by positivity
  exact ⟨mul_nonneg (by positivity) (logRatio_pos hx).le,
    mul_le_of_le_one_right (by positivity) (logRatio_bounds hx).2⟩

theorem penalty_strictAnti (hz : 0 < z) : StrictAntiOn (penalty D z) (Icc 0 (D / 2)) := by
  intro x hx y hy hxy
  have hdx : 0 < D - 2 * x := by linarith [hy.2]
  have hdy : 0 ≤ D - 2 * y := by linarith [hy.2]
  have hx0 := hx.1
  have hy0 := hy.1
  have hp := logRatio_pos (show 0 ≤ x / (D - 2 * x) * z by positivity)
  have he : (D - 2 * y) * z < (D - 2 * x) * z := by gcongr
  unfold penalty
  rcases hdy.eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
    exact mul_pos (mul_pos hdx hz) hp
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right he hp)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply logRatio_anti (show 0 ≤ _ by positivity) (show 0 ≤ _ by positivity)
  gcongr

theorem penalty_continuous (hz : 0 < z) : ContinuousOn (penalty D z) (Icc 0 (D / 2)) := by
  intro b hb
  by_cases he : D - 2 * b = 0
  · have hc : ContinuousWithinAt (fun y => (D - 2 * y) * z) (Icc 0 (D / 2)) b := by fun_prop
    have hu : Tendsto (fun y => (D - 2 * y) * z) (𝓝[Icc 0 (D / 2)] b)
        (𝓝 (penalty D z b)) := by simpa [penalty, he] using hc.tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun _ => (0 : ℝ)) (𝓝[Icc 0 (D / 2)] b) (𝓝 (penalty D z b)) by
        simp [penalty, he]
        exact tendsto_const_nhds)
      hu (eventually_mem_nhdsWithin.mono fun _ hy => (penalty_bounds hz hy).1)
      (eventually_mem_nhdsWithin.mono fun _ hy => (penalty_bounds hz hy).2)
  let f := fun y => y / (D - 2 * y) * z
  have hmap : MapsTo f (Icc 0 (D / 2)) (Ici 0) := by
    intro y hy
    have hdy : 0 ≤ D - 2 * y := by linarith [hy.2]
    have := hy.1
    change 0 ≤ y / (D - 2 * y) * z
    positivity
  have hc : ContinuousWithinAt f (Icc 0 (D / 2)) b := by
    unfold f
    fun_prop (disch := assumption)
  exact (show ContinuousWithinAt (fun y => (D - 2 * y) * z) (Icc 0 (D / 2)) b by fun_prop).mul
    ((logRatio_continuous _ (hmap hb)).comp hc hmap)

noncomputable def fourthRoot (T m : ℕ) := ((m : ℝ) * T) ^ (1 / 4 : ℝ)

theorem fourthRoot_pos (ht : 0 < T) (hm : 0 < m) : 0 < fourthRoot T m := by
  unfold fourthRoot
  positivity

noncomputable def baseline (D L : ℝ) (T : ℕ) : ℝ := L * (D * Real.sqrt T)

noncomputable def rate (D L : ℝ) (T m : ℕ) (b : ℝ) : ℝ :=
  L * (D * Real.sqrt T + penalty D (fourthRoot T m) b * Real.sqrt ((T : ℝ) / m))

/-- The expression in the preprint for every positive admitted radius, with
zero second term for a ball. -/
theorem rate_eq (ht : 0 < T) (hm : 0 < m) (hr : 0 < r) (hd : 2 * r ≤ D) :
    rate D L T m r = L * (D * Real.sqrt T +
      (D - 2 * r) ^ 2 / r * Real.sqrt ((T : ℝ) / m) *
      Real.log (1 + r / (D - 2 * r) * ((m : ℝ) * T) ^ (1 / 4 : ℝ))) := by
  rcases hd.eq_or_lt with he | he
  · simp [rate, penalty, ← he]
  have hΔ : 0 < D - 2 * r := by linarith
  have hz := fourthRoot_pos ht hm
  have hx : 0 < r / (D - 2 * r) * fourthRoot T m := by positivity
  rw [rate, penalty, logRatio, ite_eq_right hx.ne']
  rw [← fourthRoot]
  field_simp

theorem rate_zero (D L : ℝ) (T m : ℕ) :
    rate D L T m 0 = L * (D * Real.sqrt T +
      D * fourthRoot T m * Real.sqrt ((T : ℝ) / m)) := by
  simp [rate, penalty, logRatio]

theorem rate_ball (D L : ℝ) (T m : ℕ) : rate D L T m (D / 2) = baseline D L T := by
  simp [rate, penalty, baseline, show D - 2 * (D / 2) = 0 by ring]

theorem rate_strictAnti (hL : 0 < L) (ht : 0 < T) (hm : 0 < m) :
    StrictAntiOn (rate D L T m) (Icc 0 (D / 2)) := by
  intro x hx y hy hxy
  unfold rate
  exact mul_lt_mul_of_pos_left (add_lt_add_right
    (mul_lt_mul_of_pos_right (penalty_strictAnti (fourthRoot_pos ht hm) hx hy hxy)
      (by positivity)) _) hL

theorem rate_continuous (D L : ℝ) (ht : 0 < T) (hm : 0 < m) :
    ContinuousOn (rate D L T m) (Icc 0 (D / 2)) := by
  have hp := penalty_continuous (D := D) (fourthRoot_pos ht hm)
  exact (continuousOn_const.add (hp.mul continuousOn_const)).const_mul L

theorem baseline_le (hL : 0 < L) (ht : 0 < T) (hm : 0 < m)
    (hr : 0 ≤ r) (hd : 2 * r ≤ D) : baseline D L T ≤ rate D L T m r := by
  rw [← rate_ball D L T m]
  exact (rate_strictAnti hL ht hm).antitoneOn ⟨hr, by linarith⟩
    ⟨by linarith, le_rfl⟩ (by linarith)

theorem rate_zero_diagonal (D L : ℝ) (ht : 0 < T) :
    rate D L T T 0 = 2 * baseline D L T := by
  have he : fourthRoot T T = Real.sqrt T := by
    rw [fourthRoot, ← sq, ← Real.rpow_natCast_mul (by positivity), Real.sqrt_eq_rpow]
    norm_num
  rw [rate_zero, he, div_self (by positivity), Real.sqrt_one, baseline]
  ring

/-- At `m = T` even the zero guess costs at most twice the baseline, so the
phase algorithm need only be constructed for budgets up to the horizon. -/
theorem cap_rate (hL : 0 < L) (ht : 0 < T) (hm : 0 < m)
    (hr : 0 ≤ r) (hd : 2 * r ≤ D) :
    rate D L T (min m T) r ≤ 2 * rate D L T m r := by
  have hbase := baseline_le hL ht hm hr hd
  rcases le_total m T with he | he
  · rw [min_eq_left he]
    have hD : 0 ≤ D := by linarith
    have : 0 ≤ baseline D L T := by unfold baseline; positivity
    linarith
  rw [min_eq_right he]
  have h := (rate_strictAnti (D := D) hL ht ht).antitoneOn
    (show (0 : ℝ) ∈ Icc 0 (D / 2) from ⟨le_rfl, by linarith⟩) ⟨hr, by linarith⟩ hr
  rw [rate_zero_diagonal D L ht] at h
  linarith

/-- The extra constraint on a positive guess is needed by the dyadic schedule. -/
def Eligible (D L : ℝ) (T m : ℕ) (b : ℝ) : Prop :=
  0 ≤ b ∧ 2 * b < D ∧ (b = 0 ∨ 2 * baseline D L T ≤ rate D L T m b)

/-- Find the smallest guess meeting the budget. A positive guess spends
the budget exactly. This choice never needs the true radius. -/
theorem exists_guess {K U : ℝ} (hD : 0 < D) (hL : 0 < L) (ht : 0 < T) (hm : 0 < m)
    (hK : 0 < K) (hU : 2 * K * baseline D L T ≤ U) :
    ∃ b, Eligible D L T m b ∧ K * rate D L T m b ≤ U ∧
      (0 < b → K * rate D L T m b = U) ∧
      ∀ r ∈ Icc 0 (D / 2), K * rate D L T m r ≤ U → b ≤ r := by
  by_cases h : K * rate D L T m 0 ≤ U
  · exact ⟨0, ⟨le_rfl, by linarith, Or.inl rfl⟩, h,
      fun h0 => (lt_irrefl _ h0).elim, fun _ hr _ => hr.1⟩
  have hbase : 0 < baseline D L T := by unfold baseline; positivity
  have hsmall : K * rate D L T m (D / 2) < U := by
    rw [rate_ball]
    linarith [mul_pos hK hbase]
  obtain ⟨b, hb, he⟩ := intermediate_value_Icc' (by positivity : 0 ≤ D / 2)
    ((rate_continuous D L ht hm).const_mul K) (show U ∈ Icc _ _ from ⟨hsmall.le, (not_le.mp h).le⟩)
  change K * rate D L T m b = U at he
  have hlt : b < D / 2 := hb.2.lt_of_ne (by
    intro e
    rw [e] at he
    exact hsmall.ne he)
  refine ⟨b, ⟨hb.1, by linarith, Or.inr ?_⟩, he.le, fun _ => he, ?_⟩
  · apply le_of_mul_le_mul_left _ hK
    linarith
  · intro r hr hrU
    by_contra! hbr
    have hs := mul_lt_mul_of_pos_left (rate_strictAnti hL ht hm hr hb hbr) hK
    linarith

end Lemmata.RollingBallRegret.Unknown
