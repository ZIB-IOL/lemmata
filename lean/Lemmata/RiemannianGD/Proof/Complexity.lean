module

public import Lemmata.RiemannianGD.Proof.Smooth

@[expose] public section

/-!
# Numbers of steps

The rates of gradient descent with step size `1 / L`, as numbers of steps after which the gap is
at most `ε`: `φ² ζ_R² L R² / (2 ε)` steps in the convex case, and `(L / μ) log (L R² / (2 ε))`
steps in the strongly convex case.
-/

namespace Lemmata.RiemannianGD

open Lemmata.Riemannian
open scoped RealInnerProductSpace

universe u v

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

variable {κ : ℝ} {f : M → ℝ} {grad : ∀ x, T x} {L R : ℝ} {xs : M} {x : ℕ → M}

/-- **Proposition 2, the number of steps in the convex case.** -/
theorem rgd_one_complexity (hU : CosineUpper M κ) (hL : 0 < L)
    (hc : GConvexOn (Metric.closedBall xs (Real.goldenRatio * R * zeta κ R)) f grad)
    (hs : GSmoothOn (Metric.closedBall xs (Real.goldenRatio * R * zeta κ R)) f grad L)
    (hg : grad xs = 0) (hrun : IsRGDRun grad (1 / L) x) (hx0 : dist (x 0) xs ≤ R) {ε : ℝ}
    (hε : 0 < ε) {t : ℕ}
    (ht : Real.goldenRatio ^ 2 * zeta κ R ^ 2 * L * R ^ 2 / (2 * ε) ≤ t) :
    f (x t) - f xs ≤ ε := by
  have hR : 0 ≤ R := dist_nonneg.trans hx0
  have hφ := Real.goldenRatio_pos
  have hz := zeta_pos κ hR
  have hrate := rgd_one_rate hU hL hc hs hg hrun hx0 t
  have hzeta : zeta κ (Real.goldenRatio * R * zeta κ R) ≤ Real.goldenRatio ^ 2 * zeta κ R ^ 2 :=
    (zeta_golden_le κ hR).trans (one_add_golden_mul_sq_le (one_le_zeta κ hR))
  rw [div_le_iff₀ (by positivity)] at ht
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · -- no step: then `R = 0` and the run starts at `xs`
    rw [h0, Nat.cast_zero, zero_mul] at ht
    have hR0 : R = 0 := by
      by_contra hne
      have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hne)
      have : 0 < Real.goldenRatio ^ 2 * zeta κ R ^ 2 * L * R ^ 2 := by positivity
      linarith
    have hxs : x 0 = xs := dist_le_zero.mp (hR0 ▸ hx0)
    rw [h0, hxs, sub_self]
    exact hε.le
  · have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr h0
    have h1 : zeta κ (Real.goldenRatio * R * zeta κ R) * L * R ^ 2 / 2 ≤
        Real.goldenRatio ^ 2 * zeta κ R ^ 2 * L * R ^ 2 / 2 := by
      have := mul_le_mul_of_nonneg_right hzeta (by positivity : (0 : ℝ) ≤ L * R ^ 2 / 2)
      linarith
    have h2 : (t : ℝ) * (f (x t) - f xs) ≤ t * ε := by linarith
    exact le_of_mul_le_mul_left h2 ht0

/-- **Proposition 2, the number of steps in the strongly convex case.** -/
theorem rgd_one_linear_complexity (hU : CosineUpper M κ) (hL : 0 < L) {μ : ℝ} (hμ : 0 < μ)
    (hc : GConvexOn (Metric.closedBall xs (Real.goldenRatio * R * zeta κ R)) f grad)
    (hs : GSmoothOn (Metric.closedBall xs (Real.goldenRatio * R * zeta κ R)) f grad L)
    (hsc : StronglyGConvexOn (Metric.closedBall xs (Real.goldenRatio * R * zeta κ R)) f grad μ)
    (hg : grad xs = 0) (hrun : IsRGDRun grad (1 / L) x) (hx0 : dist (x 0) xs ≤ R) {ε : ℝ}
    (hε : 0 < ε) {t : ℕ} (ht : L / μ * Real.log (L * R ^ 2 / (2 * ε)) ≤ t) :
    f (x t) - f xs ≤ ε := by
  have hR : 0 ≤ R := dist_nonneg.trans hx0
  rcases eq_or_ne (x 0) xs with h0 | h0
  · -- the run starts at `xs` and stays there
    rw [run_eq_of_grad_eq_zero hrun hg h0 t, sub_self]
    exact hε.le
  have hd0 : 0 < dist (x 0) xs := dist_pos.mpr h0
  have hRpos : 0 < R := hd0.trans_le hx0
  have hmem0 : x 0 ∈ Metric.closedBall xs (Real.goldenRatio * R * zeta κ R) :=
    Metric.mem_closedBall.mpr (hx0.trans (le_golden_mul κ hR))
  have hxs : xs ∈ Metric.closedBall xs (Real.goldenRatio * R * zeta κ R) :=
    Metric.mem_closedBall_self (hR.trans (le_golden_mul κ hR))
  have hgap0 := gap_le_of_smooth hs hg hmem0
  -- `μ ≤ L`, from the two points `xs` and `x 0`
  have hμL : μ ≤ L := by
    have h1 := hsc.add_le_of_grad_eq_zero hxs hg hmem0
    rw [dist_comm xs (x 0)] at h1
    have h2 : μ / 2 * dist (x 0) xs ^ 2 ≤ L / 2 * dist (x 0) xs ^ 2 := by linarith
    have h3 := le_of_mul_le_mul_right h2 (sq_pos_of_pos hd0)
    linarith
  have hlin := rgd_one_linear hU hL hc hs hg hrun hx0 hμ hsc t
  have hd : dist (x 0) xs ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg hx0 2
  have hq1 : μ / L ≤ 1 := (div_le_one hL).mpr hμL
  have ha : 0 < L * R ^ 2 / 2 := by positivity
  have hlog : Real.log (L * R ^ 2 / 2 / ε) ≤ μ / L * t := by
    have e : L * R ^ 2 / 2 / ε = L * R ^ 2 / (2 * ε) := by rw [div_div]
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left ht (div_pos hμ hL).le
    have e2 : μ / L * (L / μ * Real.log (L * R ^ 2 / (2 * ε))) =
        Real.log (L * R ^ 2 / (2 * ε)) := by
      field_simp
    rwa [e2] at h1
  have hpow := pow_mul_le_of_log_le hq1 ha hε hlog
  have hnn : 0 ≤ (1 - μ / L) ^ t := pow_nonneg (by linarith) t
  have h2 : (1 - μ / L) ^ t * (f (x 0) - f xs) ≤ (1 - μ / L) ^ t * (L * R ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hnn
  linarith

/-- **Theorem 3, the number of steps in the convex case.** With `ζ` the constant at the radius
`√(3/2) R`: `f(x_t) - f(xs) ≤ ε` for all `t ≥ 3 ζ L R² / (4 ε)`. -/
theorem rgd_zeta_complexity (hU : CosineUpper M κ) (hL : 0 < L)
    (hc : GConvexOn (Metric.closedBall xs (√(3 / 2) * R)) f grad)
    (hs : GSmoothOn (Metric.closedBall xs (√(3 / 2) * R)) f grad L) (hg : grad xs = 0)
    (hrun : IsRGDRun grad (1 / (zeta κ (√(3 / 2) * R) * L)) x) (hx0 : dist (x 0) xs ≤ R)
    {ε : ℝ} (hε : 0 < ε) {t : ℕ} (ht : 3 * zeta κ (√(3 / 2) * R) * L * R ^ 2 / (4 * ε) ≤ t) :
    f (x t) - f xs ≤ ε := by
  have hR : 0 ≤ R := dist_nonneg.trans hx0
  have hsq : (1 : ℝ) ≤ √(3 / 2) := Real.one_le_sqrt.mpr (by norm_num)
  have hz := zeta_pos κ (mul_nonneg (zero_le_one.trans hsq) hR)
  have hrate := rgd_zeta_rate hU hL hc hs hg hrun hx0 t
  rw [div_le_iff₀ (by positivity)] at ht
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · rw [h0, Nat.cast_zero, zero_mul] at ht
    have hR0 : R = 0 := by
      by_contra hne
      have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hne)
      have : 0 < 3 * zeta κ (√(3 / 2) * R) * L * R ^ 2 := by positivity
      linarith
    have hxs : x 0 = xs := dist_le_zero.mp (hR0 ▸ hx0)
    rw [h0, hxs, sub_self]
    exact hε.le
  · have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr h0
    have h2 : (t : ℝ) * (f (x t) - f xs) ≤ t * ε := by linarith
    exact le_of_mul_le_mul_left h2 ht0

/-- **Theorem 3, the number of steps in the strongly convex case.**
`f(x_t) - f(xs) ≤ ε` for all `t ≥ (ζ L / μ) log (L R² / (2 ε))`. -/
theorem rgd_zeta_linear_complexity (hU : CosineUpper M κ) (hL : 0 < L) {μ : ℝ} (hμ : 0 < μ)
    (hc : GConvexOn (Metric.closedBall xs (√(3 / 2) * R)) f grad)
    (hs : GSmoothOn (Metric.closedBall xs (√(3 / 2) * R)) f grad L)
    (hsc : StronglyGConvexOn (Metric.closedBall xs (√(3 / 2) * R)) f grad μ)
    (hg : grad xs = 0) (hrun : IsRGDRun grad (1 / (zeta κ (√(3 / 2) * R) * L)) x)
    (hx0 : dist (x 0) xs ≤ R) {ε : ℝ} (hε : 0 < ε) {t : ℕ}
    (ht : zeta κ (√(3 / 2) * R) * L / μ * Real.log (L * R ^ 2 / (2 * ε)) ≤ t) :
    f (x t) - f xs ≤ ε := by
  have hR : 0 ≤ R := dist_nonneg.trans hx0
  rcases eq_or_ne (x 0) xs with h0 | h0
  · rw [run_eq_of_grad_eq_zero hrun hg h0 t, sub_self]
    exact hε.le
  have hd0 : 0 < dist (x 0) xs := dist_pos.mpr h0
  have hRpos : 0 < R := hd0.trans_le hx0
  have hsq : (1 : ℝ) ≤ √(3 / 2) := Real.one_le_sqrt.mpr (by norm_num)
  have hRρ : R ≤ √(3 / 2) * R := le_mul_of_one_le_left hR hsq
  have hmem0 : x 0 ∈ Metric.closedBall xs (√(3 / 2) * R) :=
    Metric.mem_closedBall.mpr (hx0.trans hRρ)
  have hxs : xs ∈ Metric.closedBall xs (√(3 / 2) * R) :=
    Metric.mem_closedBall_self (hR.trans hRρ)
  have hgap0 := gap_le_of_smooth hs hg hmem0
  have hμL : μ ≤ L := by
    have h1 := hsc.add_le_of_grad_eq_zero hxs hg hmem0
    rw [dist_comm xs (x 0)] at h1
    have h2 : μ / 2 * dist (x 0) xs ^ 2 ≤ L / 2 * dist (x 0) xs ^ 2 := by linarith
    have h3 := le_of_mul_le_mul_right h2 (sq_pos_of_pos hd0)
    linarith
  obtain ⟨z, hz⟩ : ∃ z, z = zeta κ (√(3 / 2) * R) := ⟨_, rfl⟩
  have hz1 : 1 ≤ z := hz ▸ one_le_zeta κ (hR.trans hRρ)
  have hz0 : 0 < z := zero_lt_one.trans_le hz1
  have hlin := rgd_zeta_linear hU hL hc hs hg hrun hx0 hμ hsc t
  rw [← hz] at hlin ht
  have hd : dist (x 0) xs ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg hx0 2
  have hq1 : μ / (z * L) ≤ 1 := by
    rw [div_le_one (mul_pos hz0 hL)]
    nlinarith
  have ha : 0 < L * R ^ 2 / 2 := by positivity
  have hlog : Real.log (L * R ^ 2 / 2 / ε) ≤ μ / (z * L) * t := by
    have e : L * R ^ 2 / 2 / ε = L * R ^ 2 / (2 * ε) := by rw [div_div]
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left ht (div_pos hμ (mul_pos hz0 hL)).le
    have e2 : μ / (z * L) * (z * L / μ * Real.log (L * R ^ 2 / (2 * ε))) =
        Real.log (L * R ^ 2 / (2 * ε)) := by
      field_simp
    rwa [e2] at h1
  have hpow := pow_mul_le_of_log_le hq1 ha hε hlog
  have hnn : 0 ≤ (1 - μ / (z * L)) ^ t := pow_nonneg (by linarith) t
  have h2 : (1 - μ / (z * L)) ^ t * (f (x 0) - f xs) ≤
      (1 - μ / (z * L)) ^ t * (L * R ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hnn
  linarith

end Lemmata.RiemannianGD
