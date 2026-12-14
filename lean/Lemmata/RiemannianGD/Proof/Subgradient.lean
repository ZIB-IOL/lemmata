module

public import Lemmata.RiemannianGD.Proof.Step

@[expose] public section

/-!
# The subgradient method

For a convex function with subgradients of norm at most `G` on the ball of radius `√2 R` around
a minimizer `xs`, the subgradient method with a step size `η` such that `ζ N (η G)² ≤ R²` stays
in this ball for `N` steps, and the geodesic average of the first `N` points has gap at most
`(R² + ζ N (η G)²) / (2 η N)`. Here `ζ` is the constant at the radius `√2 R`. The update rule is
required for the first `N` steps only.
-/

namespace Lemmata.RiemannianGD

open Lemmata.Riemannian
open scoped RealInnerProductSpace

universe u v

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

variable {κ : ℝ} {f : M → ℝ} {grad : ∀ x, T x} {G R η : ℝ} {xs : M} {x : ℕ → M}

/-- **The invariant of the subgradient method.** For `t ≤ N`, the first `t + 1` points lie in
the ball of radius `√2 R`, and
`2 η (Δ_0 + … + Δ_{t-1}) + d(x_t, xs)² ≤ R² + ζ t (η G)²`. -/
theorem subgradient_invariant (hU : CosineUpper M κ)
    (hc : GConvexOn (Metric.closedBall xs (√2 * R)) f grad)
    (hmin : ∀ y ∈ Metric.closedBall xs (√2 * R), f xs ≤ f y)
    (hG : ∀ y ∈ Metric.closedBall xs (√2 * R), ‖grad y‖ ≤ G) (hη : 0 ≤ η)
    {N : ℕ} (hrun : ∀ t < N, logMap (x t) (x (t + 1)) = -(η • grad (x t)))
    (hx0 : dist (x 0) xs ≤ R) (hN : zeta κ (√2 * R) * N * (η * G) ^ 2 ≤ R ^ 2) :
    ∀ t ≤ N, (∀ i ≤ t, x i ∈ Metric.closedBall xs (√2 * R)) ∧
      2 * η * ∑ i ∈ Finset.range t, (f (x i) - f xs) + dist (x t) xs ^ 2 ≤
        R ^ 2 + zeta κ (√2 * R) * t * (η * G) ^ 2 := by
  have hR : 0 ≤ R := dist_nonneg.trans hx0
  have hsq : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
  have hRρ : R ≤ √2 * R := le_mul_of_one_le_left hR hsq
  have hρ : 0 ≤ √2 * R := hR.trans hRρ
  have hxs : xs ∈ Metric.closedBall xs (√2 * R) := Metric.mem_closedBall_self hρ
  have hz : 0 ≤ zeta κ (√2 * R) := (zeta_pos κ hρ).le
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [Nat.le_zero.mp hi]
      exact Metric.mem_closedBall.mpr (hx0.trans hRρ)
    · simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, Nat.cast_zero,
        zero_mul, add_zero]
      exact pow_le_pow_left₀ dist_nonneg hx0 2
  | succ t ih =>
    intro ht
    obtain ⟨hmem, hpot⟩ := ih (Nat.le_of_succ_le ht)
    have hxt := hmem t le_rfl
    have hsub := hc (x t) hxt xs hxs
    have hstep := two_mul_gap_le hU (Metric.mem_closedBall.mp hxt) hη
      (hrun t (Nat.lt_of_succ_le ht)) hsub
    have hGt := hG (x t) hxt
    have hv : η ^ 2 * ‖grad (x t)‖ ^ 2 ≤ (η * G) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hGt 2) (sq_nonneg η)
    have hpot' : 2 * η * ∑ i ∈ Finset.range (t + 1), (f (x i) - f xs) +
        dist (x (t + 1)) xs ^ 2 ≤ R ^ 2 + zeta κ (√2 * R) * ((t + 1 : ℕ) : ℝ) * (η * G) ^ 2 := by
      rw [Finset.sum_range_succ]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hv hz]
    refine ⟨fun i hi => ?_, hpot'⟩
    rcases Nat.lt_or_ge i (t + 1) with h | h
    · exact hmem i (Nat.lt_succ_iff.mp h)
    · rw [le_antisymm hi h, Metric.mem_closedBall]
      have hsum : 0 ≤ ∑ i ∈ Finset.range (t + 1), (f (x i) - f xs) :=
        Finset.sum_nonneg fun i hi =>
          sub_nonneg.mpr (hmin _ (hmem i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
      have hcast : ((t + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast ht
      have h1 : zeta κ (√2 * R) * ((t + 1 : ℕ) : ℝ) * (η * G) ^ 2 ≤
          zeta κ (√2 * R) * N * (η * G) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcast hz) (sq_nonneg _)
      have h2 : dist (x (t + 1)) xs ^ 2 ≤ (√2 * R) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        nlinarith [mul_nonneg (mul_nonneg zero_le_two hη) hsum]
      exact (pow_le_pow_iff_left₀ dist_nonneg hρ two_ne_zero).mp h2

/-- **Theorem 4, the points.** The first `N + 1` points of the subgradient method lie in the
ball of radius `√2 R`. -/
theorem subgradient_mem (hU : CosineUpper M κ)
    (hc : GConvexOn (Metric.closedBall xs (√2 * R)) f grad)
    (hmin : ∀ y ∈ Metric.closedBall xs (√2 * R), f xs ≤ f y)
    (hG : ∀ y ∈ Metric.closedBall xs (√2 * R), ‖grad y‖ ≤ G) (hη : 0 ≤ η)
    {N : ℕ} (hrun : ∀ t < N, logMap (x t) (x (t + 1)) = -(η • grad (x t)))
    (hx0 : dist (x 0) xs ≤ R) (hN : zeta κ (√2 * R) * N * (η * G) ^ 2 ≤ R ^ 2) {t : ℕ}
    (ht : t ≤ N) : dist (x t) xs ≤ √2 * R :=
  Metric.mem_closedBall.mp
    ((subgradient_invariant hU hc hmin hG hη hrun hx0 hN t ht).1 t le_rfl)

/-- **Theorem 4, the average.** For `N ≥ 1`, the uniform geodesic average `x̄` of the first `N`
points satisfies `2 η N (f(x̄) - f(xs)) ≤ R² + ζ N (η G)²`. -/
theorem subgradient_average (hU : CosineUpper M κ)
    (hX : GConvexSet (Metric.closedBall xs (√2 * R)))
    (hc : GConvexOn (Metric.closedBall xs (√2 * R)) f grad)
    (hmin : ∀ y ∈ Metric.closedBall xs (√2 * R), f xs ≤ f y)
    (hG : ∀ y ∈ Metric.closedBall xs (√2 * R), ‖grad y‖ ≤ G) (hη : 0 ≤ η)
    {N : ℕ} (hN0 : 0 < N) (hrun : ∀ t < N, logMap (x t) (x (t + 1)) = -(η • grad (x t)))
    (hx0 : dist (x 0) xs ≤ R) (hN : zeta κ (√2 * R) * N * (η * G) ^ 2 ≤ R ^ 2) :
    2 * η * N * (f (geodesicAverage (fun _ => 1) x (N - 1)) - f xs) ≤
      R ^ 2 + zeta κ (√2 * R) * N * (η * G) ^ 2 := by
  obtain ⟨hmem, hpot⟩ := subgradient_invariant hU hc hmin hG hη hrun hx0 hN N le_rfl
  have hJ := (hc.geodesicallyConvexOn hX).geodesicAverage_uniform_le hX (N - 1)
    (fun i hi => hmem i (hi.trans (Nat.sub_le N 1)))
  rw [Nat.sub_add_cancel hN0] at hJ
  have hcast : ((N - 1 : ℕ) : ℝ) + 1 = N := by
    have : ((N - 1 + 1 : ℕ) : ℝ) = N := by rw [Nat.sub_add_cancel hN0]
    push_cast at this
    exact this
  rw [hcast] at hJ
  have hsum : (N : ℝ) * (f (geodesicAverage (fun _ => 1) x (N - 1)) - f xs) ≤
      ∑ i ∈ Finset.range N, (f (x i) - f xs) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  have hd : 0 ≤ dist (x N) xs ^ 2 := sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hsum (mul_nonneg zero_le_two hη)
  nlinarith

/-- The step size `R / (G √(ζ N))` satisfies `ζ N (η G)² = R²`. -/
theorem step_size_spec (hG0 : 0 < G) {z : ℝ} (hz0 : 0 < z) {N : ℕ} (hN0 : 0 < N) :
    z * N * (R / (G * √(z * N)) * G) ^ 2 = R ^ 2 := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN0
  have hzN : 0 < z * N := mul_pos hz0 hNr
  have hs : 0 < √(z * N) := Real.sqrt_pos.mpr hzN
  have hηG : R / (G * √(z * N)) * G = R / √(z * N) := by field_simp
  rw [hηG, div_pow, Real.sq_sqrt hzN.le]
  field_simp

/-- **Theorem 4, the points, for the step size of the theorem.** -/
theorem subgradient_mem_of_step (hU : CosineUpper M κ)
    (hc : GConvexOn (Metric.closedBall xs (√2 * R)) f grad)
    (hmin : ∀ y ∈ Metric.closedBall xs (√2 * R), f xs ≤ f y)
    (hG : ∀ y ∈ Metric.closedBall xs (√2 * R), ‖grad y‖ ≤ G) (hG0 : 0 < G) (hR : 0 < R)
    {N : ℕ} (hN0 : 0 < N)
    (hrun : ∀ t < N, logMap (x t) (x (t + 1)) =
      -((R / (G * √(zeta κ (√2 * R) * N))) • grad (x t)))
    (hx0 : dist (x 0) xs ≤ R) {t : ℕ} (ht : t ≤ N) : dist (x t) xs ≤ √2 * R := by
  have hsq : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
  have hρ : 0 ≤ √2 * R := mul_nonneg (zero_le_one.trans hsq) hR.le
  have hz0 := zeta_pos κ hρ
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN0
  have hη : 0 ≤ R / (G * √(zeta κ (√2 * R) * N)) :=
    div_nonneg hR.le (mul_nonneg hG0.le (Real.sqrt_nonneg _))
  exact subgradient_mem hU hc hmin hG hη hrun hx0 (step_size_spec hG0 hz0 hN0).le ht

/-- **Theorem 4, the rate.** With the step size `η = R / (G √(ζ N))`, the uniform geodesic
average of the first `N` points satisfies `f(x̄) - f(xs) ≤ √ζ G R / √N`. -/
theorem subgradient_rate (hU : CosineUpper M κ)
    (hX : GConvexSet (Metric.closedBall xs (√2 * R)))
    (hc : GConvexOn (Metric.closedBall xs (√2 * R)) f grad)
    (hmin : ∀ y ∈ Metric.closedBall xs (√2 * R), f xs ≤ f y)
    (hG : ∀ y ∈ Metric.closedBall xs (√2 * R), ‖grad y‖ ≤ G) (hG0 : 0 < G) (hR : 0 < R)
    {N : ℕ} (hN0 : 0 < N)
    (hrun : ∀ t < N, logMap (x t) (x (t + 1)) =
      -((R / (G * √(zeta κ (√2 * R) * N))) • grad (x t)))
    (hx0 : dist (x 0) xs ≤ R) :
    f (geodesicAverage (fun _ => 1) x (N - 1)) - f xs ≤
      √(zeta κ (√2 * R)) * G * R / √N := by
  have hsq : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
  have hρ : 0 ≤ √2 * R := mul_nonneg (zero_le_one.trans hsq) hR.le
  obtain ⟨z, hz⟩ : ∃ z, z = zeta κ (√2 * R) := ⟨_, rfl⟩
  have hz0 : 0 < z := hz ▸ zeta_pos κ hρ
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN0
  have hzN : 0 < z * N := mul_pos hz0 hNr
  have hs : 0 < √(z * N) := Real.sqrt_pos.mpr hzN
  rw [← hz] at hrun ⊢
  have hη : 0 < R / (G * √(z * N)) := div_pos hR (mul_pos hG0 hs)
  have hηG : R / (G * √(z * N)) * G = R / √(z * N) := by field_simp
  have hN : zeta κ (√2 * R) * N * (R / (G * √(z * N)) * G) ^ 2 ≤ R ^ 2 := by
    rw [← hz, hηG, div_pow, Real.sq_sqrt hzN.le]
    have : z * N * (R ^ 2 / (z * N)) = R ^ 2 := by field_simp
    rw [this]
  have h := subgradient_average hU hX hc hmin hG hη.le hN0 hrun hx0 hN
  rw [← hz, hηG, div_pow, Real.sq_sqrt hzN.le] at h
  have e : z * N * (R ^ 2 / (z * N)) = R ^ 2 := by field_simp
  rw [e] at h
  -- `2 η N gap ≤ 2 R²` with `η = R / (G √(z N))`
  have h2 : R / (G * √(z * N)) * N *
      (f (geodesicAverage (fun _ => 1) x (N - 1)) - f xs) ≤ R ^ 2 := by nlinarith
  have hsN : √(z * N) = √z * √N := Real.sqrt_mul hz0.le N
  have hsz : 0 < √z := Real.sqrt_pos.mpr hz0
  have hsNr : 0 < √N := Real.sqrt_pos.mpr hNr
  have hNN : (N : ℝ) = √N * √N := (Real.mul_self_sqrt hNr.le).symm
  rw [le_div_iff₀ hsNr]
  have h3 : R / (G * √(z * N)) * N = R * √N / (G * √z) := by
    rw [hsN]
    field_simp
    nlinarith [hNN]
  rw [h3] at h2
  have h4 : (f (geodesicAverage (fun _ => 1) x (N - 1)) - f xs) * (R * √N / (G * √z)) ≤
      R ^ 2 := by linarith
  have h5 : (f (geodesicAverage (fun _ => 1) x (N - 1)) - f xs) * √N * (R / (G * √z)) ≤
      √z * G * R * (R / (G * √z)) := by
    have e2 : √z * G * R * (R / (G * √z)) = R ^ 2 := by field_simp
    rw [e2]
    have e3 : (f (geodesicAverage (fun _ => 1) x (N - 1)) - f xs) * √N * (R / (G * √z)) =
        (f (geodesicAverage (fun _ => 1) x (N - 1)) - f xs) * (R * √N / (G * √z)) := by ring
    rw [e3]
    exact h4
  exact le_of_mul_le_mul_right h5 (div_pos hR (mul_pos hG0 hsz))

/-- **Theorem 4, the number of steps.** If `N ≥ ζ G² R² / ε²`, the average of the first `N`
points of the method with the step size `R / (G √(ζ N))` has gap at most `ε`. -/
theorem subgradient_complexity (hU : CosineUpper M κ)
    (hX : GConvexSet (Metric.closedBall xs (√2 * R)))
    (hc : GConvexOn (Metric.closedBall xs (√2 * R)) f grad)
    (hmin : ∀ y ∈ Metric.closedBall xs (√2 * R), f xs ≤ f y)
    (hG : ∀ y ∈ Metric.closedBall xs (√2 * R), ‖grad y‖ ≤ G) (hG0 : 0 < G) (hR : 0 < R)
    {N : ℕ} (hN0 : 0 < N)
    (hrun : ∀ t < N, logMap (x t) (x (t + 1)) =
      -((R / (G * √(zeta κ (√2 * R) * N))) • grad (x t)))
    (hx0 : dist (x 0) xs ≤ R) {ε : ℝ} (hε : 0 < ε)
    (hN : zeta κ (√2 * R) * G ^ 2 * R ^ 2 / ε ^ 2 ≤ N) :
    f (geodesicAverage (fun _ => 1) x (N - 1)) - f xs ≤ ε := by
  have hsq : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
  have hρ : 0 ≤ √2 * R := mul_nonneg (zero_le_one.trans hsq) hR.le
  have hz0 := zeta_pos κ hρ
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN0
  have h := subgradient_rate hU hX hc hmin hG hG0 hR hN0 hrun hx0
  refine h.trans ?_
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hNr)]
  rw [div_le_iff₀ (by positivity)] at hN
  have h1 : (√(zeta κ (√2 * R)) * G * R) ^ 2 ≤ (ε * √N) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hz0.le, Real.sq_sqrt hNr.le]
    linarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h1

end Lemmata.RiemannianGD
