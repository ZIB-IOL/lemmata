module

public import Lemmata.RiemannianGD.Proof.Step
public import Lemmata.RiemannianGD.Proof.Sequences

@[expose] public section

/-!
# Gradient descent stays in a ball

The setting: a ball of radius `ρ` around a point `xs` on which `f` is convex and `L`-smooth and
which `xs` minimizes `f` over, a run of gradient descent with step size `η`, and a number
`λ ≥ 1` with `ζ_ρ ≤ λ (2 - L η)`. If

`2 η (λ - 1) (f(x₀) - f(xs)) + d(x₀, xs)² < ρ²`,

the run never leaves the ball, and the potential

`η ((λ - 1) Δ_t + Δ_1 + … + Δ_t) + d(x_t, xs)² / 2`

does not increase, where `Δ_t = f(x_t) - f(xs)`. The proof is by induction. If the next point
were outside the ball, some point of the geodesic to it would lie on the boundary of the ball;
this point is a shorter gradient step, to which the inequality of one step applies, and the
potential shows that it lies inside the ball.
-/

namespace Lemmata.RiemannianGD

open Lemmata.Riemannian
open scoped RealInnerProductSpace

universe u v

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- A run that starts at a point with gradient zero stays there. -/
theorem run_eq_of_grad_eq_zero {grad : ∀ x, T x} {η : ℝ} {x : ℕ → M}
    (hrun : IsRGDRun grad η x) {xs : M} (hg : grad xs = 0) (h0 : x 0 = xs) : ∀ t, x t = xs := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    have h := hrun t
    rw [ih, hg, smul_zero, neg_zero] at h
    exact logMap_eq_zero_iff.mp h

/-- A point with gradient zero minimizes a convex function over a ball around it. -/
theorem min_of_grad_eq_zero {f : M → ℝ} {grad : ∀ x, T x} {ρ : ℝ} {xs : M}
    (hc : GConvexOn (Metric.closedBall xs ρ) f grad) (hg : grad xs = 0) :
    ∀ y ∈ Metric.closedBall xs ρ, f xs ≤ f y := fun _ hy =>
  hc.le_of_grad_eq_zero
    (Metric.mem_closedBall_self (dist_nonneg.trans (Metric.mem_closedBall.mp hy))) hg hy

/-- The points of the geodesic of a gradient step are shorter gradient steps. -/
theorem logMap_geodesic_of_step {grad : ∀ x, T x} {η : ℝ} {y y' : M}
    (hstep : logMap y y' = -(η • grad y)) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    logMap y (geodesic y y' s) = -((s * η) • grad y) := by
  rw [logMap_geodesic y y' hs, hstep, smul_neg, smul_smul]

section Invariant

variable {κ : ℝ} {f : M → ℝ} {grad : ∀ x, T x} {L ρ lam η : ℝ} {xs : M} {x : ℕ → M}

/-- **The invariant of gradient descent.** The first `t + 1` points of the run lie in the ball,
and the potential at `t` is at most the potential at `0`. -/
theorem rgd_invariant (hU : CosineUpper M κ)
    (hc : GConvexOn (Metric.closedBall xs ρ) f grad)
    (hs : GSmoothOn (Metric.closedBall xs ρ) f grad L)
    (hmin : ∀ y ∈ Metric.closedBall xs ρ, f xs ≤ f y) (hL : 0 ≤ L)
    (hη : 0 ≤ η) (hlam : 1 ≤ lam) (hζ : zeta κ ρ ≤ lam * (2 - L * η))
    (hrun : IsRGDRun grad η x) (hx0 : x 0 ∈ Metric.closedBall xs ρ)
    (hstart : 2 * η * (lam - 1) * (f (x 0) - f xs) + dist (x 0) xs ^ 2 < ρ ^ 2) (t : ℕ) :
    (∀ i ≤ t, x i ∈ Metric.closedBall xs ρ) ∧
      η * ((lam - 1) * (f (x t) - f xs) + ∑ i ∈ Finset.range t, (f (x (i + 1)) - f xs)) +
          dist (x t) xs ^ 2 / 2 ≤
        η * (lam - 1) * (f (x 0) - f xs) + dist (x 0) xs ^ 2 / 2 := by
  have hgap : ∀ y ∈ Metric.closedBall xs ρ, 0 ≤ f y - f xs := fun y hy =>
    sub_nonneg.mpr (hmin y hy)
  have hlam0 : 0 ≤ lam := zero_le_one.trans hlam
  induction t with
  | zero =>
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [Nat.le_zero.mp hi]
      exact hx0
    · simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      linarith
  | succ t ih =>
    obtain ⟨hmem, hpot⟩ := ih
    have hxt : x t ∈ Metric.closedBall xs ρ := hmem t le_rfl
    have hsum : 0 ≤ ∑ i ∈ Finset.range t, (f (x (i + 1)) - f xs) :=
      Finset.sum_nonneg fun i hi =>
        hgap _ (hmem (i + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))
    have hΔt := hgap _ hxt
    -- the next point lies in the ball
    have hnext : x (t + 1) ∈ Metric.closedBall xs ρ := by
      rw [Metric.mem_closedBall]
      by_contra hout
      rw [not_le] at hout
      obtain ⟨s, hs01, hsρ⟩ := exists_dist_geodesic_eq (x t) (x (t + 1)) xs
        (Metric.mem_closedBall.mp hxt) hout.le
      obtain ⟨y, hy⟩ : ∃ y, y = geodesic (x t) (x (t + 1)) s := ⟨_, rfl⟩
      rw [← hy] at hsρ
      have hyB : y ∈ Metric.closedBall xs ρ := Metric.mem_closedBall.mpr hsρ.le
      have hstep : logMap (x t) y = -((s * η) • grad (x t)) := by
        rw [hy]
        exact logMap_geodesic_of_step (hrun t) hs01
      have hζ' : zeta κ ρ ≤ lam * (2 - L * (s * η)) := by
        have h1 : 0 ≤ L * η * (1 - s) :=
          mul_nonneg (mul_nonneg hL hη) (sub_nonneg.mpr hs01.2)
        nlinarith
      have h1 := step_inequality_aux hU hc hs hxt hyB (mul_nonneg hs01.1 hη) hstep hlam0 hζ'
      rw [hsρ] at h1
      have hΔy := hgap _ hyB
      have h2 : 0 ≤ s * η * (lam * (f y - f xs)) :=
        mul_nonneg (mul_nonneg hs01.1 hη) (mul_nonneg hlam0 hΔy)
      have h3 : 0 ≤ (1 - s) * (η * ((lam - 1) * (f (x t) - f xs))) :=
        mul_nonneg (sub_nonneg.mpr hs01.2)
          (mul_nonneg hη (mul_nonneg (sub_nonneg.mpr hlam) hΔt))
      have h4 : 0 ≤ η * ∑ i ∈ Finset.range t, (f (x (i + 1)) - f xs) := mul_nonneg hη hsum
      nlinarith
    refine ⟨fun i hi => ?_, ?_⟩
    · rcases Nat.lt_or_ge i (t + 1) with h | h
      · exact hmem i (Nat.lt_succ_iff.mp h)
      · rw [le_antisymm hi h]
        exact hnext
    · have hζ' : zeta κ ρ ≤ lam * (2 - L * η) := hζ
      have h1 := step_inequality_aux hU hc hs hxt hnext hη (hrun t) hlam0 hζ'
      rw [Finset.sum_range_succ]
      nlinarith

/-- **Gradient descent stays in the ball.** -/
theorem rgd_mem_closedBall (hU : CosineUpper M κ)
    (hc : GConvexOn (Metric.closedBall xs ρ) f grad)
    (hs : GSmoothOn (Metric.closedBall xs ρ) f grad L)
    (hmin : ∀ y ∈ Metric.closedBall xs ρ, f xs ≤ f y) (hL : 0 ≤ L)
    (hη : 0 ≤ η) (hlam : 1 ≤ lam) (hζ : zeta κ ρ ≤ lam * (2 - L * η))
    (hrun : IsRGDRun grad η x) (hx0 : x 0 ∈ Metric.closedBall xs ρ)
    (hstart : 2 * η * (lam - 1) * (f (x 0) - f xs) + dist (x 0) xs ^ 2 < ρ ^ 2) (t : ℕ) :
    x t ∈ Metric.closedBall xs ρ :=
  (rgd_invariant hU hc hs hmin hL hη hlam hζ hrun hx0 hstart t).1 t le_rfl

/-- The step size satisfies `L η < 2`. -/
theorem mul_lt_two_of_zeta_le (hρ : 0 ≤ ρ) (hlam : 1 ≤ lam)
    (hζ : zeta κ ρ ≤ lam * (2 - L * η)) : L * η < 2 := by
  have h1 := one_le_zeta κ hρ
  by_contra h
  rw [not_lt] at h
  nlinarith

/-- **The function values decrease.** -/
theorem rgd_antitone (hU : CosineUpper M κ)
    (hc : GConvexOn (Metric.closedBall xs ρ) f grad)
    (hs : GSmoothOn (Metric.closedBall xs ρ) f grad L)
    (hmin : ∀ y ∈ Metric.closedBall xs ρ, f xs ≤ f y) (hL : 0 ≤ L)
    (hη : 0 ≤ η) (hlam : 1 ≤ lam) (hζ : zeta κ ρ ≤ lam * (2 - L * η))
    (hrun : IsRGDRun grad η x) (hx0 : x 0 ∈ Metric.closedBall xs ρ)
    (hstart : 2 * η * (lam - 1) * (f (x 0) - f xs) + dist (x 0) xs ^ 2 < ρ ^ 2) :
    Antitone fun t => f (x t) := by
  have hρ : 0 ≤ ρ := dist_nonneg.trans (Metric.mem_closedBall.mp hx0)
  have hmem := rgd_mem_closedBall hU hc hs hmin hL hη hlam hζ hrun hx0 hstart
  exact antitone_nat_of_succ_le fun t =>
    step_descent hs (hmem t) (hmem (t + 1)) hη (mul_lt_two_of_zeta_le hρ hlam hζ).le (hrun t)

/-- **The rate of gradient descent.** For all `t`,
`η (t + λ - 1) (f(x_t) - f(xs)) + d(x_t, xs)² / 2 ≤ η (λ - 1) (f(x₀) - f(xs)) + d(x₀, xs)² / 2`. -/
theorem rgd_rate (hU : CosineUpper M κ)
    (hc : GConvexOn (Metric.closedBall xs ρ) f grad)
    (hs : GSmoothOn (Metric.closedBall xs ρ) f grad L)
    (hmin : ∀ y ∈ Metric.closedBall xs ρ, f xs ≤ f y) (hL : 0 ≤ L)
    (hη : 0 ≤ η) (hlam : 1 ≤ lam) (hζ : zeta κ ρ ≤ lam * (2 - L * η))
    (hrun : IsRGDRun grad η x) (hx0 : x 0 ∈ Metric.closedBall xs ρ)
    (hstart : 2 * η * (lam - 1) * (f (x 0) - f xs) + dist (x 0) xs ^ 2 < ρ ^ 2) (t : ℕ) :
    η * (((t : ℝ) + lam - 1) * (f (x t) - f xs)) + dist (x t) xs ^ 2 / 2 ≤
      η * (lam - 1) * (f (x 0) - f xs) + dist (x 0) xs ^ 2 / 2 := by
  have h := (rgd_invariant hU hc hs hmin hL hη hlam hζ hrun hx0 hstart t).2
  have hanti := rgd_antitone hU hc hs hmin hL hη hlam hζ hrun hx0 hstart
  have hsum : (t : ℝ) * (f (x t) - f xs) ≤ ∑ i ∈ Finset.range t, (f (x (i + 1)) - f xs) := by
    have h1 : ∑ _i ∈ Finset.range t, (f (x t) - f xs) ≤
        ∑ i ∈ Finset.range t, (f (x (i + 1)) - f xs) :=
      Finset.sum_le_sum fun i hi =>
        sub_le_sub_right (hanti (Nat.succ_le_of_lt (Finset.mem_range.mp hi))) _
    rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  nlinarith [mul_le_mul_of_nonneg_left hsum hη]

/-- **The linear rate of gradient descent.** If `f` is also strongly convex with modulus
`μ > 0` on the ball, then `f(x_t) - f(xs) ≤ (1 - μ η (2 - L η))^t (f(x₀) - f(xs))`. -/
theorem rgd_linear (hU : CosineUpper M κ)
    (hc : GConvexOn (Metric.closedBall xs ρ) f grad)
    (hs : GSmoothOn (Metric.closedBall xs ρ) f grad L)
    (hmin : ∀ y ∈ Metric.closedBall xs ρ, f xs ≤ f y) (hL : 0 ≤ L)
    (hη : 0 ≤ η) (hlam : 1 ≤ lam) (hζ : zeta κ ρ ≤ lam * (2 - L * η))
    (hrun : IsRGDRun grad η x) (hx0 : x 0 ∈ Metric.closedBall xs ρ)
    (hstart : 2 * η * (lam - 1) * (f (x 0) - f xs) + dist (x 0) xs ^ 2 < ρ ^ 2) {μ : ℝ}
    (hμ : 0 < μ) (hsc : StronglyGConvexOn (Metric.closedBall xs ρ) f grad μ) (t : ℕ) :
    f (x t) - f xs ≤ (1 - μ * η * (2 - L * η)) ^ t * (f (x 0) - f xs) := by
  have hρ : 0 ≤ ρ := dist_nonneg.trans (Metric.mem_closedBall.mp hx0)
  have hxs : xs ∈ Metric.closedBall xs ρ := Metric.mem_closedBall_self hρ
  have hmem := rgd_mem_closedBall hU hc hs hmin hL hη hlam hζ hrun hx0 hstart
  exact geometric_bound (a := fun t => f (x t) - f xs)
    (fun t => sub_nonneg.mpr (hmin _ (hmem t)))
    (fun t => step_contraction hsc hs hμ hxs (hmem t) (hmem (t + 1)) hη
      (mul_lt_two_of_zeta_le hρ hlam hζ).le (hrun t)) t

/-- **Monotone distances.** If `ζ_ρ ≤ 2 - L η` and the run starts in the open ball of radius
`ρ`, the distance to `xs` does not increase, and
`2 η t (f(x_t) - f(xs)) + d(x_t, xs)² ≤ d(x₀, xs)²`. -/
theorem rgd_fejer (hU : CosineUpper M κ)
    (hc : GConvexOn (Metric.closedBall xs ρ) f grad)
    (hs : GSmoothOn (Metric.closedBall xs ρ) f grad L)
    (hmin : ∀ y ∈ Metric.closedBall xs ρ, f xs ≤ f y) (hL : 0 ≤ L)
    (hη : 0 ≤ η) (hζ : zeta κ ρ ≤ 2 - L * η)
    (hrun : IsRGDRun grad η x) (hx0 : dist (x 0) xs < ρ) (t : ℕ) :
    dist (x (t + 1)) xs ≤ dist (x t) xs ∧
      2 * η * (t * (f (x t) - f xs)) + dist (x t) xs ^ 2 ≤ dist (x 0) xs ^ 2 := by
  have hζ' : zeta κ ρ ≤ 1 * (2 - L * η) := by rwa [one_mul]
  have hmem0 : x 0 ∈ Metric.closedBall xs ρ := Metric.mem_closedBall.mpr hx0.le
  have hstart : 2 * η * (1 - 1) * (f (x 0) - f xs) + dist (x 0) xs ^ 2 < ρ ^ 2 := by
    rw [sub_self, mul_zero, zero_mul, zero_add]
    exact pow_lt_pow_left₀ hx0 dist_nonneg two_ne_zero
  have hmem := rgd_mem_closedBall hU hc hs hmin hL hη le_rfl hζ' hrun hmem0 hstart
  have hrate := rgd_rate hU hc hs hmin hL hη le_rfl hζ' hrun hmem0 hstart t
  have h1 := step_inequality_aux hU hc hs (hmem t) (hmem (t + 1)) hη (hrun t) zero_le_one hζ'
  have hΔ : 0 ≤ f (x (t + 1)) - f xs := sub_nonneg.mpr (hmin _ (hmem (t + 1)))
  refine ⟨?_, ?_⟩
  · have h2 : dist (x (t + 1)) xs ^ 2 ≤ dist (x t) xs ^ 2 := by
      nlinarith [mul_nonneg hη hΔ]
    exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).mp h2
  · nlinarith

end Invariant

end Lemmata.RiemannianGD
