module

public import Lemmata.RiemannianGD.Defs

@[expose] public section

/-!
# One step of Riemannian gradient descent

For a step `logMap y y' = -σ • grad y` inside a ball around a point `xs` with `grad xs = 0`, on
which the function is convex and `L`-smooth, and a number `λ ≥ 0` with `ζ_ρ ≤ λ (2 - L σ)`:

`σ (λ Δ' - (λ - 1) Δ) ≤ (d(y, xs)² - d(y', xs)²) / 2`,

where `Δ` and `Δ'` are the gaps `f - f(xs)` at `y` and `y'`. This is the sum of the convexity
inequality at `y`, the upper cosine inequality for the triangle `y`, `y'`, `xs`, and `λ` times
the descent inequality.
-/

namespace Lemmata.RiemannianGD

open Lemmata.Riemannian
open scoped RealInnerProductSpace

universe u v

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- The squared length of a step. -/
theorem sq_dist_of_step {grad : ∀ x, T x} {y y' : M} {σ : ℝ}
    (hstep : logMap y y' = -(σ • grad y)) : dist y y' ^ 2 = σ ^ 2 * ‖grad y‖ ^ 2 := by
  rw [← norm_logMap, hstep, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- **Convexity and the cosine inequality for a step.** For a step `logMap y y' = -σ • grad y`
with `σ ≥ 0` from a point of the ball, and any vector `v` at `y` with `f(y) + ⟪v, logMap y xs⟫ ≤
f(xs)` in place of the gradient in the step:
`2 σ (f(y) - f(xs)) ≤ ζ_ρ σ² ‖v‖² + d(y, xs)² - d(y', xs)²`. -/
theorem two_mul_gap_le {κ : ℝ} (hU : CosineUpper M κ) {f : M → ℝ} {ρ σ : ℝ} {xs y y' : M}
    {v : T y} (hy : dist y xs ≤ ρ) (hσ : 0 ≤ σ) (hstep : logMap y y' = -(σ • v))
    (hsub : f y + ⟪v, logMap y xs⟫ ≤ f xs) :
    2 * σ * (f y - f xs) ≤ zeta κ ρ * (σ ^ 2 * ‖v‖ ^ 2) + dist y xs ^ 2 - dist y' xs ^ 2 := by
  have h3 := hU.le_of_le y y' xs hy
  have hd : dist y y' ^ 2 = σ ^ 2 * ‖v‖ ^ 2 := by
    rw [← norm_logMap, hstep, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hstep, inner_neg_left, real_inner_smul_left, hd] at h3
  nlinarith [mul_le_mul_of_nonneg_left hsub hσ]

/-- **The inequality of one step.** -/
theorem step_inequality_aux {κ : ℝ} (hU : CosineUpper M κ) {f : M → ℝ} {grad : ∀ x, T x}
    {L ρ lam σ : ℝ} {xs y y' : M} (hc : GConvexOn (Metric.closedBall xs ρ) f grad)
    (hs : GSmoothOn (Metric.closedBall xs ρ) f grad L) (hy : y ∈ Metric.closedBall xs ρ)
    (hy' : y' ∈ Metric.closedBall xs ρ) (hσ : 0 ≤ σ) (hstep : logMap y y' = -(σ • grad y))
    (hlam : 0 ≤ lam) (hζ : zeta κ ρ ≤ lam * (2 - L * σ)) :
    σ * (lam * (f y' - f xs) - (lam - 1) * (f y - f xs)) ≤
      (dist y xs ^ 2 - dist y' xs ^ 2) / 2 := by
  have hρ : 0 ≤ ρ := dist_nonneg.trans (Metric.mem_closedBall.mp hy)
  have hxs : xs ∈ Metric.closedBall xs ρ := Metric.mem_closedBall_self hρ
  have h1 := hs.gradient_step hy hy' hstep
  have h2 := two_mul_gap_le hU (Metric.mem_closedBall.mp hy) hσ hstep (hc y hy xs hxs)
  have hn : 0 ≤ σ ^ 2 * ‖grad y‖ ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hσ hlam)
  have h4 := mul_le_mul_of_nonneg_left hζ hn
  nlinarith

/-- **Descent.** A step with `L σ ≤ 2` inside the ball does not increase the function value. -/
theorem step_descent {f : M → ℝ} {grad : ∀ x, T x} {L σ : ℝ} {X : Set M} {y y' : M}
    (hs : GSmoothOn X f grad L) (hy : y ∈ X) (hy' : y' ∈ X) (hσ : 0 ≤ σ) (hLσ : L * σ ≤ 2)
    (hstep : logMap y y' = -(σ • grad y)) : f y' ≤ f y := by
  have h1 := hs.gradient_step hy hy' hstep
  have h2 : 0 ≤ σ * (1 - L * σ / 2) * ‖grad y‖ ^ 2 :=
    mul_nonneg (mul_nonneg hσ (by linarith)) (sq_nonneg _)
  linarith

/-- **Contraction of the gap.** For a strongly convex function with modulus `μ > 0`, a step with
`L σ ≤ 2` inside the set multiplies the gap to a point `xs` of the set by at most
`1 - μ σ (2 - L σ)`. -/
theorem step_contraction {f : M → ℝ} {grad : ∀ x, T x} {L μ σ : ℝ} {X : Set M} {xs y y' : M}
    (hsc : StronglyGConvexOn X f grad μ) (hs : GSmoothOn X f grad L) (hμ : 0 < μ)
    (hxs : xs ∈ X) (hy : y ∈ X) (hy' : y' ∈ X) (hσ : 0 ≤ σ) (hLσ : L * σ ≤ 2)
    (hstep : logMap y y' = -(σ • grad y)) :
    f y' - f xs ≤ (1 - μ * σ * (2 - L * σ)) * (f y - f xs) := by
  have h1 := hs.gradient_step hy hy' hstep
  have h2 := hsc.sub_le_norm_sq hμ hy hxs
  rw [le_div_iff₀ (by positivity)] at h2
  have h3 : 0 ≤ σ * (1 - L * σ / 2) := mul_nonneg hσ (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h2 h3]

end Lemmata.RiemannianGD
