module

public import Lemmata.RiemannianGD.Proof.Bounded
public import Mathlib.NumberTheory.Real.GoldenRatio

@[expose] public section

/-!
# Gradient descent for smooth functions: the two step sizes

The invariant of `Proof/Bounded.lean` for the two step sizes of the paper.

* `η = 1 / L` with `λ = ζ_ρ` and the radius `ρ = φ R ζ_R`, where `φ` is the golden ratio
  (Theorem 1 and Proposition 2).
* `η = 1 / L` with `λ = ζ_ρ` and the radius `ρ = c R`, when the initial gap is at most
  `C L R² / (2 ζ_R)` and `C c + 1 ≤ c²` (the second part of Theorem 1).
* `η = 1 / (ζ L)` with `ζ = ζ_ρ`, `λ = ζ² / (2 ζ - 1)` and the radius `ρ = √(3/2) R`
  (Theorem 3).
-/

namespace Lemmata.RiemannianGD

open Lemmata.Riemannian
open scoped RealInnerProductSpace

universe u v

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-! ### The constant of the first radius -/

/-- `ζ` at the radius `φ R ζ_R` is at most `1 + φ ζ_R²`. -/
theorem zeta_golden_le (κ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    zeta κ (Real.goldenRatio * R * zeta κ R) ≤ 1 + Real.goldenRatio * zeta κ R ^ 2 := by
  have hφ := Real.goldenRatio_pos
  have hz := zeta_pos κ hR
  have h1 := zeta_le κ (r := Real.goldenRatio * R * zeta κ R)
    (mul_nonneg (mul_nonneg hφ.le hR) hz.le)
  have h2 := le_zeta κ hR
  have h3 : Real.goldenRatio * R * zeta κ R * √(-κ) ≤ Real.goldenRatio * zeta κ R ^ 2 := by
    have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hφ.le hz.le)
    nlinarith
  linarith

/-- The radius `φ R ζ_R` is at least `R`. -/
theorem le_golden_mul (κ : ℝ) {R : ℝ} (hR : 0 ≤ R) : R ≤ Real.goldenRatio * R * zeta κ R := by
  have hφ := Real.one_lt_goldenRatio
  have hz1 := one_le_zeta κ hR
  have h1 : R ≤ Real.goldenRatio * R := le_mul_of_one_le_left hR hφ.le
  exact h1.trans (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hφ.le) hR) hz1)

/-- `1 + φ ζ² ≤ φ² ζ²` for `ζ ≥ 1`. -/
theorem one_add_golden_mul_sq_le {z : ℝ} (hz : 1 ≤ z) :
    1 + Real.goldenRatio * z ^ 2 ≤ Real.goldenRatio ^ 2 * z ^ 2 := by
  rw [Real.goldenRatio_sq]
  nlinarith

/-- `ζ` at the radius `φ R ζ_R` is less than `φ² ζ_R²`, for `R > 0`. -/
theorem zeta_golden_lt (κ : ℝ) {R : ℝ} (hR : 0 < R) :
    zeta κ (Real.goldenRatio * R * zeta κ R) < Real.goldenRatio ^ 2 * zeta κ R ^ 2 := by
  have hφ := Real.goldenRatio_pos
  have hz1 := one_le_zeta κ hR.le
  have hz := zeta_pos κ hR.le
  rcases lt_or_ge κ 0 with hκ | hκ
  · have hρ : 0 < Real.goldenRatio * R * zeta κ R := mul_pos (mul_pos hφ hR) hz
    have h1 := zeta_lt hκ hρ
    have h2 := le_zeta κ hR.le
    have h3 : Real.goldenRatio * R * zeta κ R * √(-κ) ≤ Real.goldenRatio * zeta κ R ^ 2 := by
      have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hφ.le hz.le)
      nlinarith
    have h4 := one_add_golden_mul_sq_le hz1
    linarith
  · rw [zeta_of_nonneg hκ, zeta_of_nonneg hκ, Real.goldenRatio_sq]
    have := Real.one_lt_goldenRatio
    linarith

/-! ### The initial gap -/

/-- The gap of a smooth function at a point of the ball. -/
theorem gap_le_of_smooth {f : M → ℝ} {grad : ∀ x, T x} {L ρ : ℝ} {xs y : M}
    (hs : GSmoothOn (Metric.closedBall xs ρ) f grad L) (hg : grad xs = 0)
    (hy : y ∈ Metric.closedBall xs ρ) : f y - f xs ≤ L / 2 * dist y xs ^ 2 := by
  have hρ : 0 ≤ ρ := dist_nonneg.trans (Metric.mem_closedBall.mp hy)
  have h := hs.le_of_grad_eq_zero (Metric.mem_closedBall_self hρ) hg hy
  rw [dist_comm xs y] at h
  linarith

/-! ### Step size `1 / L` -/

section StepOne

variable {κ : ℝ} {f : M → ℝ} {grad : ∀ x, T x} {L R : ℝ} {xs : M} {x : ℕ → M}

/-- The hypotheses of the invariant for the step size `1 / L` and a radius `ρ` with
`ζ_ρ R² < ρ²`. -/
theorem start_one (hL : 0 < L) {ρ : ℝ} (hs : GSmoothOn (Metric.closedBall xs ρ) f grad L)
    (hg : grad xs = 0) (hx0 : dist (x 0) xs ≤ R) (hRρ : R ≤ ρ) (hlt : zeta κ ρ * R ^ 2 < ρ ^ 2) :
    2 * (1 / L) * (zeta κ ρ - 1) * (f (x 0) - f xs) + dist (x 0) xs ^ 2 < ρ ^ 2 := by
  have hρ : 0 ≤ ρ := dist_nonneg.trans (hx0.trans hRρ)
  have hmem : x 0 ∈ Metric.closedBall xs ρ := Metric.mem_closedBall.mpr (hx0.trans hRρ)
  have hgap := gap_le_of_smooth hs hg hmem
  have hz := one_le_zeta κ hρ
  have hd : dist (x 0) xs ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg hx0 2
  have h1 : 2 * (1 / L) * (zeta κ ρ - 1) * (f (x 0) - f xs) ≤
      (zeta κ ρ - 1) * dist (x 0) xs ^ 2 := by
    have h2 : 2 * (1 / L) * (zeta κ ρ - 1) * (L / 2 * dist (x 0) xs ^ 2) =
        (zeta κ ρ - 1) * dist (x 0) xs ^ 2 := by
      field_simp
    rw [← h2]
    exact mul_le_mul_of_nonneg_left hgap
      (mul_nonneg (mul_nonneg zero_le_two (one_div_nonneg.mpr hL.le)) (by linarith))
  nlinarith [mul_le_mul_of_nonneg_left hd (zero_le_one.trans hz)]

/-- **Theorem 1.** For a function that is convex and `L`-smooth on the ball of radius
`φ R ζ_R` around a point `xs` with gradient zero, the points of gradient descent with step size
`1 / L` from a point at distance at most `R` stay in this ball. -/
theorem rgd_one_mem (hU : CosineUpper M κ) (hL : 0 < L)
    (hc : GConvexOn (Metric.closedBall xs (Real.goldenRatio * R * zeta κ R)) f grad)
    (hs : GSmoothOn (Metric.closedBall xs (Real.goldenRatio * R * zeta κ R)) f grad L)
    (hg : grad xs = 0) (hrun : IsRGDRun grad (1 / L) x) (hx0 : dist (x 0) xs ≤ R) (t : ℕ) :
    dist (x t) xs ≤ Real.goldenRatio * R * zeta κ R := by
  have hR : 0 ≤ R := dist_nonneg.trans hx0
  have hφ := Real.one_lt_goldenRatio
  have hz1 := one_le_zeta κ hR
  have hRρ : R ≤ Real.goldenRatio * R * zeta κ R := le_golden_mul κ hR
  rcases eq_or_lt_of_le hR with h0 | h0
  · have hxs : x 0 = xs := dist_le_zero.mp (h0 ▸ hx0)
    rw [run_eq_of_grad_eq_zero hrun hg hxs t, dist_self]
    exact hR.trans hRρ
  · have hlt : zeta κ (Real.goldenRatio * R * zeta κ R) * R ^ 2 <
        (Real.goldenRatio * R * zeta κ R) ^ 2 := by
      have := zeta_golden_lt κ h0
      nlinarith [sq_pos_of_pos h0]
    have hρ : 0 ≤ Real.goldenRatio * R * zeta κ R := hR.trans hRρ
    have hζ : zeta κ (Real.goldenRatio * R * zeta κ R) ≤
        zeta κ (Real.goldenRatio * R * zeta κ R) * (2 - L * (1 / L)) := by
      rw [mul_one_div_cancel hL.ne']
      linarith
    exact Metric.mem_closedBall.mp
      (rgd_mem_closedBall hU hc hs (min_of_grad_eq_zero hc hg) hL.le (one_div_nonneg.mpr hL.le)
        (one_le_zeta κ hρ) hζ hrun (Metric.mem_closedBall.mpr (hx0.trans hRρ))
        (start_one hL hs hg hx0 hRρ hlt) t)

/-- **Proposition 2, the convex case.** In the setting of Theorem 1, with `ρ = φ R ζ_R`:
`t (f(x_t) - f(xs)) ≤ ζ_ρ L R² / 2`. -/
theorem rgd_one_rate (hU : CosineUpper M κ) (hL : 0 < L)
    (hc : GConvexOn (Metric.closedBall xs (Real.goldenRatio * R * zeta κ R)) f grad)
    (hs : GSmoothOn (Metric.closedBall xs (Real.goldenRatio * R * zeta κ R)) f grad L)
    (hg : grad xs = 0) (hrun : IsRGDRun grad (1 / L) x) (hx0 : dist (x 0) xs ≤ R) (t : ℕ) :
    (t : ℝ) * (f (x t) - f xs) ≤
      zeta κ (Real.goldenRatio * R * zeta κ R) * L * R ^ 2 / 2 := by
  have hR : 0 ≤ R := dist_nonneg.trans hx0
  have hφ := Real.one_lt_goldenRatio
  have hz1 := one_le_zeta κ hR
  have hRρ : R ≤ Real.goldenRatio * R * zeta κ R := le_golden_mul κ hR
  have hρ : 0 ≤ Real.goldenRatio * R * zeta κ R := hR.trans hRρ
  have hzρ := one_le_zeta κ hρ
  rcases eq_or_lt_of_le hR with h0 | h0
  · have hxs : x 0 = xs := dist_le_zero.mp (h0 ▸ hx0)
    rw [run_eq_of_grad_eq_zero hrun hg hxs t, sub_self, mul_zero, ← h0]
    simp
  · have hlt : zeta κ (Real.goldenRatio * R * zeta κ R) * R ^ 2 <
        (Real.goldenRatio * R * zeta κ R) ^ 2 := by
      have := zeta_golden_lt κ h0
      nlinarith [sq_pos_of_pos h0]
    have hζ : zeta κ (Real.goldenRatio * R * zeta κ R) ≤
        zeta κ (Real.goldenRatio * R * zeta κ R) * (2 - L * (1 / L)) := by
      rw [mul_one_div_cancel hL.ne']
      linarith
    have hmem0 : x 0 ∈ Metric.closedBall xs (Real.goldenRatio * R * zeta κ R) :=
      Metric.mem_closedBall.mpr (hx0.trans hRρ)
    have hstart := start_one hL hs hg hx0 hRρ hlt
    have hrate := rgd_rate hU hc hs (min_of_grad_eq_zero hc hg) hL.le
      (one_div_nonneg.mpr hL.le) hzρ hζ hrun hmem0 hstart t
    have hmemt := rgd_mem_closedBall hU hc hs (min_of_grad_eq_zero hc hg) hL.le
      (one_div_nonneg.mpr hL.le) hzρ hζ hrun hmem0 hstart t
    have hgap0 := gap_le_of_smooth hs hg hmem0
    have hgapt : 0 ≤ f (x t) - f xs :=
      sub_nonneg.mpr (hc.le_of_grad_eq_zero (Metric.mem_closedBall_self hρ) hg hmemt)
    have hd : dist (x 0) xs ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg hx0 2
    obtain ⟨z, hzdef⟩ : ∃ z, z = zeta κ (Real.goldenRatio * R * zeta κ R) := ⟨_, rfl⟩
    rw [← hzdef] at hrate hzρ ⊢
    -- multiply the rate by `L`
    have h1 : ((t : ℝ) + z - 1) * (f (x t) - f xs) + L * (dist (x t) xs ^ 2 / 2) ≤
        (z - 1) * (f (x 0) - f xs) + L * (dist (x 0) xs ^ 2 / 2) := by
      have h2 := mul_le_mul_of_nonneg_left hrate hL.le
      have e1 : L * (1 / L * (((t : ℝ) + z - 1) * (f (x t) - f xs)) +
          dist (x t) xs ^ 2 / 2) =
          ((t : ℝ) + z - 1) * (f (x t) - f xs) + L * (dist (x t) xs ^ 2 / 2) := by
        field_simp
      have e2 : L * (1 / L * (z - 1) * (f (x 0) - f xs) + dist (x 0) xs ^ 2 / 2) =
          (z - 1) * (f (x 0) - f xs) + L * (dist (x 0) xs ^ 2 / 2) := by
        field_simp
      rw [e1, e2] at h2
      exact h2
    have h3 : (z - 1) * (f (x 0) - f xs) ≤ (z - 1) * (L / 2 * dist (x 0) xs ^ 2) :=
      mul_le_mul_of_nonneg_left hgap0 (by linarith)
    have h4 : 0 ≤ L * (dist (x t) xs ^ 2 / 2) := by positivity
    have h5 : 0 ≤ (z - 1) * (f (x t) - f xs) := mul_nonneg (by linarith) hgapt
    have h6 : z * (L / 2 * dist (x 0) xs ^ 2) ≤ z * (L / 2 * R ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by positivity)) (by linarith)
    nlinarith

/-- **Proposition 2, the strongly convex case.** In the setting of Theorem 1, if `f` is also
strongly convex with modulus `μ > 0` on the ball:
`f(x_t) - f(xs) ≤ (1 - μ / L)^t (f(x₀) - f(xs))`. -/
theorem rgd_one_linear (hU : CosineUpper M κ) (hL : 0 < L)
    (hc : GConvexOn (Metric.closedBall xs (Real.goldenRatio * R * zeta κ R)) f grad)
    (hs : GSmoothOn (Metric.closedBall xs (Real.goldenRatio * R * zeta κ R)) f grad L)
    (hg : grad xs = 0) (hrun : IsRGDRun grad (1 / L) x) (hx0 : dist (x 0) xs ≤ R) {μ : ℝ}
    (hμ : 0 < μ)
    (hsc : StronglyGConvexOn (Metric.closedBall xs (Real.goldenRatio * R * zeta κ R)) f grad μ)
    (t : ℕ) : f (x t) - f xs ≤ (1 - μ / L) ^ t * (f (x 0) - f xs) := by
  have hR : 0 ≤ R := dist_nonneg.trans hx0
  have hφ := Real.one_lt_goldenRatio
  have hz1 := one_le_zeta κ hR
  have hRρ : R ≤ Real.goldenRatio * R * zeta κ R := le_golden_mul κ hR
  have hρ : 0 ≤ Real.goldenRatio * R * zeta κ R := hR.trans hRρ
  have hxs : xs ∈ Metric.closedBall xs (Real.goldenRatio * R * zeta κ R) :=
    Metric.mem_closedBall_self hρ
  have hmem : ∀ t, x t ∈ Metric.closedBall xs (Real.goldenRatio * R * zeta κ R) := fun t =>
    Metric.mem_closedBall.mpr (rgd_one_mem hU hL hc hs hg hrun hx0 t)
  refine geometric_bound (a := fun t => f (x t) - f xs)
    (fun t => sub_nonneg.mpr (hc.le_of_grad_eq_zero hxs hg (hmem t))) (fun t => ?_) t
  have h := step_contraction hsc hs hμ hxs (hmem t) (hmem (t + 1)) (one_div_nonneg.mpr hL.le)
    (by rw [mul_one_div_cancel hL.ne']; norm_num) (hrun t)
  have e : 1 - μ * (1 / L) * (2 - L * (1 / L)) = 1 - μ / L := by
    rw [mul_one_div_cancel hL.ne']
    ring
  rwa [e] at h

/-- **Theorem 1 with a bound on the initial gap.** Let `ρ = c R`, and let the gap at the
starting point satisfy `ζ_R (f(x₀) - f(xs)) ≤ C L R² / 2`, where `C c + 1 ≤ c²` and `c > 1`.
Then the points of gradient descent with step size `1 / L` stay in the ball of radius `c R`.
For `C = 1` and `c = φ` this is the form of the second part of Theorem 1. -/
theorem rgd_one_mem_of_gap (hU : CosineUpper M κ) (hL : 0 < L) {c C : ℝ} (hc1 : 1 < c)
    (hC : C * c + 1 ≤ c ^ 2)
    (hc : GConvexOn (Metric.closedBall xs (c * R)) f grad)
    (hs : GSmoothOn (Metric.closedBall xs (c * R)) f grad L)
    (hg : grad xs = 0) (hrun : IsRGDRun grad (1 / L) x) (hx0 : dist (x 0) xs ≤ R)
    (hgap : zeta κ R * (f (x 0) - f xs) ≤ C * L * R ^ 2 / 2) (t : ℕ) :
    dist (x t) xs ≤ c * R := by
  have hR : 0 ≤ R := dist_nonneg.trans hx0
  have hc0 : 0 < c := zero_lt_one.trans hc1
  have hRρ : R ≤ c * R := le_mul_of_one_le_left hR hc1.le
  have hρ : 0 ≤ c * R := hR.trans hRρ
  rcases eq_or_lt_of_le hR with h0 | h0
  · have hxs : x 0 = xs := dist_le_zero.mp (h0 ▸ hx0)
    rw [run_eq_of_grad_eq_zero hrun hg hxs t, dist_self]
    exact hρ
  · have hz := one_le_zeta κ hR
    have hzρ := one_le_zeta κ hρ
    have hzc : zeta κ (c * R) ≤ c * zeta κ R := zeta_mul_le κ hc1.le hR
    have hmem0 : x 0 ∈ Metric.closedBall xs (c * R) :=
      Metric.mem_closedBall.mpr (hx0.trans hRρ)
    have hΔ : 0 ≤ f (x 0) - f xs :=
      sub_nonneg.mpr (hc.le_of_grad_eq_zero (Metric.mem_closedBall_self hρ) hg hmem0)
    have hd : dist (x 0) xs ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg hx0 2
    have hζ : zeta κ (c * R) ≤ zeta κ (c * R) * (2 - L * (1 / L)) := by
      rw [mul_one_div_cancel hL.ne']
      linarith
    -- `(ζ_ρ - 1) Δ₀ < C c L R² / 2`
    have h1 : (zeta κ (c * R) - 1) * (f (x 0) - f xs) < C * c * (L * R ^ 2 / 2) ∨
        f (x 0) - f xs = 0 := by
      rcases eq_or_lt_of_le hΔ with h | h
      · exact Or.inr h.symm
      · left
        have h2 : (zeta κ (c * R) - 1) * (f (x 0) - f xs) <
            c * zeta κ R * (f (x 0) - f xs) := by
          apply mul_lt_mul_of_pos_right _ h
          linarith
        have h3 : c * zeta κ R * (f (x 0) - f xs) ≤ c * (C * L * R ^ 2 / 2) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hgap hc0.le
        have e : c * (C * L * R ^ 2 / 2) = C * c * (L * R ^ 2 / 2) := by ring
        linarith
    have hstart : 2 * (1 / L) * (zeta κ (c * R) - 1) * (f (x 0) - f xs) + dist (x 0) xs ^ 2 <
        (c * R) ^ 2 := by
      have hR2 : 0 < R ^ 2 := sq_pos_of_pos h0
      rcases h1 with h1 | h1
      · have h4 : 2 * (1 / L) * (zeta κ (c * R) - 1) * (f (x 0) - f xs) <
            2 * (1 / L) * (C * c * (L * R ^ 2 / 2)) := by
          rw [mul_assoc (2 * (1 / L))]
          exact mul_lt_mul_of_pos_left h1 (by positivity)
        have e : 2 * (1 / L) * (C * c * (L * R ^ 2 / 2)) = C * c * R ^ 2 := by
          field_simp
        rw [e] at h4
        nlinarith
      · rw [h1, mul_zero, zero_add]
        have h5 : 1 < c ^ 2 := by nlinarith
        nlinarith
    exact Metric.mem_closedBall.mp
      (rgd_mem_closedBall hU hc hs (min_of_grad_eq_zero hc hg) hL.le
        (one_div_nonneg.mpr hL.le) hzρ hζ hrun hmem0 hstart t)

/-- **Proposition 2 with a bound on the initial gap.** In the setting of
`rgd_one_mem_of_gap`, `t (f(x_t) - f(xs)) ≤ c² L R² / 2`. -/
theorem rgd_one_rate_of_gap (hU : CosineUpper M κ) (hL : 0 < L) {c C : ℝ} (hc1 : 1 < c)
    (hC : C * c + 1 ≤ c ^ 2)
    (hc : GConvexOn (Metric.closedBall xs (c * R)) f grad)
    (hs : GSmoothOn (Metric.closedBall xs (c * R)) f grad L)
    (hg : grad xs = 0) (hrun : IsRGDRun grad (1 / L) x) (hx0 : dist (x 0) xs ≤ R)
    (hgap : zeta κ R * (f (x 0) - f xs) ≤ C * L * R ^ 2 / 2) (t : ℕ) :
    (t : ℝ) * (f (x t) - f xs) ≤ c ^ 2 * L * R ^ 2 / 2 := by
  have hR : 0 ≤ R := dist_nonneg.trans hx0
  have hc0 : 0 < c := zero_lt_one.trans hc1
  have hRρ : R ≤ c * R := le_mul_of_one_le_left hR hc1.le
  have hρ : 0 ≤ c * R := hR.trans hRρ
  rcases eq_or_lt_of_le hR with h0 | h0
  · have hxs : x 0 = xs := dist_le_zero.mp (h0 ▸ hx0)
    rw [run_eq_of_grad_eq_zero hrun hg hxs t, sub_self, mul_zero, ← h0]
    simp
  · have hzρ := one_le_zeta κ hρ
    have hzc : zeta κ (c * R) ≤ c * zeta κ R := zeta_mul_le κ hc1.le hR
    have hmem0 : x 0 ∈ Metric.closedBall xs (c * R) :=
      Metric.mem_closedBall.mpr (hx0.trans hRρ)
    have hxsB : xs ∈ Metric.closedBall xs (c * R) := Metric.mem_closedBall_self hρ
    have hΔ : 0 ≤ f (x 0) - f xs := sub_nonneg.mpr (hc.le_of_grad_eq_zero hxsB hg hmem0)
    have hd : dist (x 0) xs ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg hx0 2
    have hζ : zeta κ (c * R) ≤ zeta κ (c * R) * (2 - L * (1 / L)) := by
      rw [mul_one_div_cancel hL.ne']
      linarith
    -- `(ζ_ρ - 1) Δ₀ ≤ C c L R² / 2`
    have h1 : (zeta κ (c * R) - 1) * (f (x 0) - f xs) ≤ C * c * (L * R ^ 2 / 2) := by
      have h2 : (zeta κ (c * R) - 1) * (f (x 0) - f xs) ≤ c * zeta κ R * (f (x 0) - f xs) :=
        mul_le_mul_of_nonneg_right (by linarith) hΔ
      have h3 : c * zeta κ R * (f (x 0) - f xs) ≤ c * (C * L * R ^ 2 / 2) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hgap hc0.le
      have e : c * (C * L * R ^ 2 / 2) = C * c * (L * R ^ 2 / 2) := by ring
      linarith
    -- the points stay in the ball, by `rgd_one_mem_of_gap`; the rate follows from the invariant
    have hmem : ∀ t, x t ∈ Metric.closedBall xs (c * R) := fun t =>
      Metric.mem_closedBall.mpr (rgd_one_mem_of_gap hU hL hc1 hC hc hs hg hrun hx0 hgap t)
    have hgapt : 0 ≤ f (x t) - f xs :=
      sub_nonneg.mpr (hc.le_of_grad_eq_zero hxsB hg (hmem t))
    -- the potential, proved again along the run
    have hpot : ∀ t : ℕ, 1 / L * ((zeta κ (c * R) - 1) * (f (x t) - f xs) +
          ∑ i ∈ Finset.range t, (f (x (i + 1)) - f xs)) + dist (x t) xs ^ 2 / 2 ≤
        1 / L * (zeta κ (c * R) - 1) * (f (x 0) - f xs) + dist (x 0) xs ^ 2 / 2 := by
      intro t
      induction t with
      | zero => simp only [Finset.range_zero, Finset.sum_empty, add_zero]; linarith
      | succ t ih =>
        have h4 := step_inequality_aux hU hc hs (hmem t) (hmem (t + 1))
          (one_div_nonneg.mpr hL.le) (hrun t) (zero_le_one.trans hzρ) hζ
        rw [Finset.sum_range_succ]
        nlinarith
    have hanti : ∀ i ≤ t, f (x t) ≤ f (x i) := by
      intro i hi
      have hmono : Antitone fun t => f (x t) := antitone_nat_of_succ_le fun t =>
        step_descent hs (hmem t) (hmem (t + 1)) (one_div_nonneg.mpr hL.le)
          (by rw [mul_one_div_cancel hL.ne']; norm_num) (hrun t)
      exact hmono hi
    have hsum : (t : ℝ) * (f (x t) - f xs) ≤ ∑ i ∈ Finset.range t, (f (x (i + 1)) - f xs) := by
      have h5 : ∑ _i ∈ Finset.range t, (f (x t) - f xs) ≤
          ∑ i ∈ Finset.range t, (f (x (i + 1)) - f xs) :=
        Finset.sum_le_sum fun i hi =>
          sub_le_sub_right (hanti (i + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hi))) _
      rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h5
    have h6 := mul_le_mul_of_nonneg_left (hpot t) hL.le
    have e1 : L * (1 / L * ((zeta κ (c * R) - 1) * (f (x t) - f xs) +
          ∑ i ∈ Finset.range t, (f (x (i + 1)) - f xs)) + dist (x t) xs ^ 2 / 2) =
        (zeta κ (c * R) - 1) * (f (x t) - f xs) +
          ∑ i ∈ Finset.range t, (f (x (i + 1)) - f xs) + L * (dist (x t) xs ^ 2 / 2) := by
      field_simp
    have e2 : L * (1 / L * (zeta κ (c * R) - 1) * (f (x 0) - f xs) +
          dist (x 0) xs ^ 2 / 2) =
        (zeta κ (c * R) - 1) * (f (x 0) - f xs) + L * (dist (x 0) xs ^ 2 / 2) := by
      field_simp
    rw [e1, e2] at h6
    have h7 : 0 ≤ (zeta κ (c * R) - 1) * (f (x t) - f xs) := mul_nonneg (by linarith) hgapt
    have h8 : 0 ≤ L * (dist (x t) xs ^ 2 / 2) := by positivity
    have h9 : L * (dist (x 0) xs ^ 2 / 2) ≤ L * (R ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hL.le
    have h10 : (C * c + 1) * (L * R ^ 2 / 2) ≤ c ^ 2 * (L * R ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right hC (by positivity)
    nlinarith

/-- **The strongly convex case with a bound on the initial gap.** In the setting of
`rgd_one_mem_of_gap`, if `f` is also strongly convex with modulus `μ > 0` on the ball of radius
`c R`, then `f(x_t) - f(xs) ≤ (1 - μ / L)^t (f(x₀) - f(xs))`. -/
theorem rgd_one_linear_of_gap (hU : CosineUpper M κ) (hL : 0 < L) {c C : ℝ} (hc1 : 1 < c)
    (hC : C * c + 1 ≤ c ^ 2)
    (hc : GConvexOn (Metric.closedBall xs (c * R)) f grad)
    (hs : GSmoothOn (Metric.closedBall xs (c * R)) f grad L)
    (hg : grad xs = 0) (hrun : IsRGDRun grad (1 / L) x) (hx0 : dist (x 0) xs ≤ R)
    (hgap : zeta κ R * (f (x 0) - f xs) ≤ C * L * R ^ 2 / 2) {μ : ℝ} (hμ : 0 < μ)
    (hsc : StronglyGConvexOn (Metric.closedBall xs (c * R)) f grad μ) (t : ℕ) :
    f (x t) - f xs ≤ (1 - μ / L) ^ t * (f (x 0) - f xs) := by
  have hR : 0 ≤ R := dist_nonneg.trans hx0
  have hρ : 0 ≤ c * R := mul_nonneg (zero_le_one.trans hc1.le) hR
  have hxs : xs ∈ Metric.closedBall xs (c * R) := Metric.mem_closedBall_self hρ
  have hmem : ∀ t, x t ∈ Metric.closedBall xs (c * R) := fun t =>
    Metric.mem_closedBall.mpr (rgd_one_mem_of_gap hU hL hc1 hC hc hs hg hrun hx0 hgap t)
  refine geometric_bound (a := fun t => f (x t) - f xs)
    (fun t => sub_nonneg.mpr (hc.le_of_grad_eq_zero hxs hg (hmem t))) (fun t => ?_) t
  have h := step_contraction hsc hs hμ hxs (hmem t) (hmem (t + 1)) (one_div_nonneg.mpr hL.le)
    (by rw [mul_one_div_cancel hL.ne']; norm_num) (hrun t)
  have e : 1 - μ * (1 / L) * (2 - L * (1 / L)) = 1 - μ / L := by
    rw [mul_one_div_cancel hL.ne']
    ring
  rwa [e] at h

end StepOne

/-! ### Step size `1 / (ζ L)` -/

/-- The number `λ = z² / (2 z - 1)` for `z ≥ 1`: it is at least `1`, it satisfies
`λ (2 - 1/z) = z`, and `λ - 1 < z / 2`. -/
theorem lam_props {z : ℝ} (hz : 1 ≤ z) :
    1 ≤ z ^ 2 / (2 * z - 1) ∧ z ^ 2 / (2 * z - 1) * (2 - 1 / z) = z ∧
      z ^ 2 / (2 * z - 1) - 1 < z / 2 := by
  have h1 : 0 < 2 * z - 1 := by linarith
  have h0 : 0 < z := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ h1]
    nlinarith [sq_nonneg (z - 1)]
  · have e : 2 - 1 / z = (2 * z - 1) / z := by field_simp
    rw [e, div_mul_div_comm, div_eq_iff (mul_pos h1 h0).ne']
    ring
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ h1]
    nlinarith

/-- The hypothesis on the starting point of the invariant, for a smooth function. -/
theorem start_of_smooth {f : M → ℝ} {grad : ∀ x, T x} {L R ρ η lam : ℝ} {xs : M} {x : ℕ → M}
    (hL : 0 ≤ L) (hη : 0 ≤ η) (hlam : 1 ≤ lam)
    (hs : GSmoothOn (Metric.closedBall xs ρ) f grad L) (hg : grad xs = 0)
    (hx0 : dist (x 0) xs ≤ R) (hRρ : R ≤ ρ) (hlt : (η * L * (lam - 1) + 1) * R ^ 2 < ρ ^ 2) :
    2 * η * (lam - 1) * (f (x 0) - f xs) + dist (x 0) xs ^ 2 < ρ ^ 2 := by
  have hmem : x 0 ∈ Metric.closedBall xs ρ := Metric.mem_closedBall.mpr (hx0.trans hRρ)
  have hgap := gap_le_of_smooth hs hg hmem
  have hd : dist (x 0) xs ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg hx0 2
  have h1 : 2 * η * (lam - 1) * (f (x 0) - f xs) ≤
      2 * η * (lam - 1) * (L / 2 * dist (x 0) xs ^ 2) :=
    mul_le_mul_of_nonneg_left hgap (mul_nonneg (mul_nonneg zero_le_two hη) (by linarith))
  have h2 : 0 ≤ η * L * (lam - 1) + 1 := by
    have := mul_nonneg (mul_nonneg hη hL) (sub_nonneg.mpr hlam)
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hd h2]

section StepZeta

variable {κ : ℝ} {f : M → ℝ} {grad : ∀ x, T x} {L R : ℝ} {xs : M} {x : ℕ → M}

/-- The hypotheses of the invariant for the step size `1 / (ζ L)`, where `ζ` is the constant at
the radius `√(3/2) R`. -/
theorem zeta_setup (hL : 0 < L) (hR : 0 < R)
    (hs : GSmoothOn (Metric.closedBall xs (√(3 / 2) * R)) f grad L) (hg : grad xs = 0)
    (hx0 : dist (x 0) xs ≤ R) {z : ℝ} (hz : z = zeta κ (√(3 / 2) * R)) :
    1 ≤ z ∧ R ≤ √(3 / 2) * R ∧ 1 ≤ z ^ 2 / (2 * z - 1) ∧
      zeta κ (√(3 / 2) * R) ≤ z ^ 2 / (2 * z - 1) * (2 - L * (1 / (z * L))) ∧
      2 * (1 / (z * L)) * (z ^ 2 / (2 * z - 1) - 1) * (f (x 0) - f xs) +
        dist (x 0) xs ^ 2 < (√(3 / 2) * R) ^ 2 := by
  have hsq : (1 : ℝ) ≤ √(3 / 2) := Real.one_le_sqrt.mpr (by norm_num)
  have hRρ : R ≤ √(3 / 2) * R := le_mul_of_one_le_left hR.le hsq
  have hz1 : 1 ≤ z := hz ▸ one_le_zeta κ (hR.le.trans hRρ)
  have hz0 : 0 < z := zero_lt_one.trans_le hz1
  obtain ⟨hl1, hl2, hl3⟩ := lam_props hz1
  have e1 : L * (1 / (z * L)) = 1 / z := by field_simp
  refine ⟨hz1, hRρ, hl1, ?_, ?_⟩
  · rw [e1, hl2, hz]
  · refine start_of_smooth hL.le (by positivity) hl1 hs hg hx0 hRρ ?_
    have e2 : 1 / (z * L) * L * (z ^ 2 / (2 * z - 1) - 1) =
        (z ^ 2 / (2 * z - 1) - 1) / z := by field_simp
    have h3 : (z ^ 2 / (2 * z - 1) - 1) / z < 1 / 2 := by
      rw [div_lt_iff₀ hz0]
      linarith
    rw [e2, mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [sq_pos_of_pos hR]

/-- **Theorem 3, the points.** For a function that is convex and `L`-smooth on the ball of
radius `√(3/2) R` around a point `xs` with gradient zero, the points of gradient descent with
step size `1 / (ζ L)`, `ζ = ζ_{√(3/2) R}`, from a point at distance at most `R` stay in this
ball. -/
theorem rgd_zeta_mem (hU : CosineUpper M κ) (hL : 0 < L)
    (hc : GConvexOn (Metric.closedBall xs (√(3 / 2) * R)) f grad)
    (hs : GSmoothOn (Metric.closedBall xs (√(3 / 2) * R)) f grad L) (hg : grad xs = 0)
    (hrun : IsRGDRun grad (1 / (zeta κ (√(3 / 2) * R) * L)) x) (hx0 : dist (x 0) xs ≤ R)
    (t : ℕ) : dist (x t) xs ≤ √(3 / 2) * R := by
  have hR : 0 ≤ R := dist_nonneg.trans hx0
  rcases eq_or_lt_of_le hR with h0 | h0
  · have hxs : x 0 = xs := dist_le_zero.mp (h0 ▸ hx0)
    rw [run_eq_of_grad_eq_zero hrun hg hxs t, dist_self, ← h0, mul_zero]
  · obtain ⟨z, hz⟩ : ∃ z, z = zeta κ (√(3 / 2) * R) := ⟨_, rfl⟩
    obtain ⟨hz1, hRρ, hl1, hζ, hstart⟩ := zeta_setup hL h0 hs hg hx0 hz
    rw [← hz] at hrun
    exact Metric.mem_closedBall.mp
      (rgd_mem_closedBall hU hc hs (min_of_grad_eq_zero hc hg) hL.le (by positivity) hl1 hζ hrun
        (Metric.mem_closedBall.mpr (hx0.trans hRρ)) hstart t)

/-- **Theorem 3, the rate.** In the same setting, `t (f(x_t) - f(xs)) ≤ 3 ζ L R² / 4`. -/
theorem rgd_zeta_rate (hU : CosineUpper M κ) (hL : 0 < L)
    (hc : GConvexOn (Metric.closedBall xs (√(3 / 2) * R)) f grad)
    (hs : GSmoothOn (Metric.closedBall xs (√(3 / 2) * R)) f grad L) (hg : grad xs = 0)
    (hrun : IsRGDRun grad (1 / (zeta κ (√(3 / 2) * R) * L)) x) (hx0 : dist (x 0) xs ≤ R)
    (t : ℕ) :
    (t : ℝ) * (f (x t) - f xs) ≤ 3 * zeta κ (√(3 / 2) * R) * L * R ^ 2 / 4 := by
  have hR : 0 ≤ R := dist_nonneg.trans hx0
  rcases eq_or_lt_of_le hR with h0 | h0
  · have hxs : x 0 = xs := dist_le_zero.mp (h0 ▸ hx0)
    rw [run_eq_of_grad_eq_zero hrun hg hxs t, sub_self, mul_zero, ← h0]
    simp
  · obtain ⟨z, hz⟩ : ∃ z, z = zeta κ (√(3 / 2) * R) := ⟨_, rfl⟩
    obtain ⟨hz1, hRρ, hl1, hζ, hstart⟩ := zeta_setup hL h0 hs hg hx0 hz
    obtain ⟨-, -, hl3⟩ := lam_props hz1
    rw [← hz] at hrun ⊢
    have hz0 : 0 < z := zero_lt_one.trans_le hz1
    have hmem0 : x 0 ∈ Metric.closedBall xs (√(3 / 2) * R) :=
      Metric.mem_closedBall.mpr (hx0.trans hRρ)
    have hη : (0 : ℝ) ≤ 1 / (z * L) := by positivity
    have hrate := rgd_rate hU hc hs (min_of_grad_eq_zero hc hg) hL.le hη hl1 hζ hrun hmem0 hstart t
    have hmemt := rgd_mem_closedBall hU hc hs (min_of_grad_eq_zero hc hg) hL.le hη hl1 hζ hrun
      hmem0 hstart t
    have hgap0 := gap_le_of_smooth hs hg hmem0
    have hgapt : 0 ≤ f (x t) - f xs :=
      sub_nonneg.mpr (hc.le_of_grad_eq_zero
        (Metric.mem_closedBall_self (hR.trans hRρ)) hg hmemt)
    have hd : dist (x 0) xs ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg hx0 2
    obtain ⟨lam, hlam⟩ : ∃ lam, lam = z ^ 2 / (2 * z - 1) := ⟨_, rfl⟩
    rw [← hlam] at hrate hl1 hl3
    -- multiply the rate by `z L`
    have h1 : ((t : ℝ) + lam - 1) * (f (x t) - f xs) + z * L * (dist (x t) xs ^ 2 / 2) ≤
        (lam - 1) * (f (x 0) - f xs) + z * L * (dist (x 0) xs ^ 2 / 2) := by
      have h2 := mul_le_mul_of_nonneg_left hrate (mul_pos hz0 hL).le
      have e1 : z * L * (1 / (z * L) * (((t : ℝ) + lam - 1) * (f (x t) - f xs)) +
          dist (x t) xs ^ 2 / 2) =
          ((t : ℝ) + lam - 1) * (f (x t) - f xs) + z * L * (dist (x t) xs ^ 2 / 2) := by
        field_simp
      have e2 : z * L * (1 / (z * L) * (lam - 1) * (f (x 0) - f xs) +
          dist (x 0) xs ^ 2 / 2) =
          (lam - 1) * (f (x 0) - f xs) + z * L * (dist (x 0) xs ^ 2 / 2) := by
        field_simp
      rw [e1, e2] at h2
      exact h2
    have h3 : (lam - 1) * (f (x 0) - f xs) ≤ (lam - 1) * (L / 2 * dist (x 0) xs ^ 2) :=
      mul_le_mul_of_nonneg_left hgap0 (by linarith)
    have h4 : 0 ≤ z * L * (dist (x t) xs ^ 2 / 2) := by positivity
    have h5 : 0 ≤ (lam - 1) * (f (x t) - f xs) := mul_nonneg (by linarith) hgapt
    have h6 : (lam - 1 + z) * (L / 2 * dist (x 0) xs ^ 2) ≤ (lam - 1 + z) * (L / 2 * R ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by positivity)) (by linarith)
    have h7 : (lam - 1 + z) * (L / 2 * R ^ 2) ≤ 3 / 2 * z * (L / 2 * R ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith

/-- **Theorem 3, the strongly convex case.** In the same setting, if `f` is also strongly convex
with modulus `μ > 0` on the ball: `f(x_t) - f(xs) ≤ (1 - μ / (ζ L))^t (f(x₀) - f(xs))`. -/
theorem rgd_zeta_linear (hU : CosineUpper M κ) (hL : 0 < L)
    (hc : GConvexOn (Metric.closedBall xs (√(3 / 2) * R)) f grad)
    (hs : GSmoothOn (Metric.closedBall xs (√(3 / 2) * R)) f grad L) (hg : grad xs = 0)
    (hrun : IsRGDRun grad (1 / (zeta κ (√(3 / 2) * R) * L)) x) (hx0 : dist (x 0) xs ≤ R)
    {μ : ℝ} (hμ : 0 < μ)
    (hsc : StronglyGConvexOn (Metric.closedBall xs (√(3 / 2) * R)) f grad μ) (t : ℕ) :
    f (x t) - f xs ≤ (1 - μ / (zeta κ (√(3 / 2) * R) * L)) ^ t * (f (x 0) - f xs) := by
  have hR : 0 ≤ R := dist_nonneg.trans hx0
  have hsq : (1 : ℝ) ≤ √(3 / 2) := Real.one_le_sqrt.mpr (by norm_num)
  have hρ : 0 ≤ √(3 / 2) * R := hR.trans (le_mul_of_one_le_left hR hsq)
  have hxs : xs ∈ Metric.closedBall xs (√(3 / 2) * R) := Metric.mem_closedBall_self hρ
  have hmem : ∀ t, x t ∈ Metric.closedBall xs (√(3 / 2) * R) := fun t =>
    Metric.mem_closedBall.mpr (rgd_zeta_mem hU hL hc hs hg hrun hx0 t)
  have hnn : ∀ t, 0 ≤ f (x t) - f xs := fun t =>
    sub_nonneg.mpr (hc.le_of_grad_eq_zero hxs hg (hmem t))
  obtain ⟨z, hz⟩ : ∃ z, z = zeta κ (√(3 / 2) * R) := ⟨_, rfl⟩
  have hz1 : 1 ≤ z := hz ▸ one_le_zeta κ hρ
  have hz0 : 0 < z := zero_lt_one.trans_le hz1
  rw [← hz] at hrun ⊢
  refine geometric_bound (a := fun t => f (x t) - f xs) hnn (fun t => ?_) t
  have e1 : L * (1 / (z * L)) = 1 / z := by field_simp
  have h := step_contraction hsc hs hμ hxs (hmem t) (hmem (t + 1))
    (by positivity : (0 : ℝ) ≤ 1 / (z * L))
    (by rw [e1]; have : 1 / z ≤ 1 := (div_le_one hz0).mpr hz1; linarith) (hrun t)
  rw [e1] at h
  have h2 : 1 - μ * (1 / (z * L)) * (2 - 1 / z) ≤ 1 - μ / (z * L) := by
    have h3 : 1 / z ≤ 1 := (div_le_one hz0).mpr hz1
    have h4 : 0 ≤ μ * (1 / (z * L)) := by positivity
    have e : μ / (z * L) = μ * (1 / (z * L)) := by ring
    rw [e]
    nlinarith
  exact h.trans (mul_le_mul_of_nonneg_right h2 (hnn t))

end StepZeta

end Lemmata.RiemannianGD
