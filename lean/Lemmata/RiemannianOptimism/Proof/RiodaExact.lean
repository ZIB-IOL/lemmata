module

public import Lemmata.RiemannianOptimism.Proof.Rioda

@[expose] public section

/-!
# RIODA with exact updates

With exact proximal points the inequality of one round has no error terms, and the optimism
terms are absorbed for every `η ≤ 1 / L`. The squared distance to a saddle point contracts by
the factor `(1 + μ η)⁻¹` per round, and the gaps of the played points sum to at most
`(d(x_0, u)² + d(y_0, v)²) / (2 η)` against every comparator `(u, v)`.
-/

namespace Lemmata.RiemannianOptimism

open Lemmata.Riemannian
open scoped RealInnerProductSpace
open Finset

universe u v u' v'

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
  {N : Type u'} [MetricSpace N] {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)]
  [∀ x, InnerProductSpace ℝ (S x)] [GeodesicSpace N S]

/-- The arithmetic of a step with exact updates. -/
theorem exact_assembly {c L m fa fb fu fv ox oy Xu Xu' Yv Yv' p1 p2 p3 p4 : ℝ} (hL : 0 ≤ L)
    (hLc : L / 2 ≤ c) (hx : fa - fu ≤ ox + c * (Xu - (1 + m) * Xu' - p2 ^ 2 - p3 ^ 2))
    (hy : fv - fb ≤ oy + c * (Yv - (1 + m) * Yv' - p4 ^ 2 - p1 ^ 2)) (hfab : fa = fb)
    (hox : ox ≤ L * p1 * p2) (hoy : oy ≤ L * p3 * p4) :
    fv - fu ≤ c * (Xu + Yv - (1 + m) * (Xu' + Yv')) := by
  have h3 : L * p1 * p2 ≤ c * (p1 ^ 2 + p2 ^ 2) := by
    nlinarith [mul_nonneg hL (sq_nonneg (p1 - p2)),
      mul_nonneg (sub_nonneg.mpr hLc) (add_nonneg (sq_nonneg p1) (sq_nonneg p2))]
  have h4 : L * p3 * p4 ≤ c * (p3 ^ 2 + p4 ^ 2) := by
    nlinarith [mul_nonneg hL (sq_nonneg (p3 - p4)),
      mul_nonneg (sub_nonneg.mpr hLc) (add_nonneg (sq_nonneg p3) (sq_nonneg p4))]
  linarith

/-- **One step of RIODA with exact updates.** For `η L ≤ 1` and every `(u, v) ∈ X × Y`,
`f(a, v) - f(u, b) ≤ (d(x, u)² + d(y, v)² - (1 + μ η) (d(x', u)² + d(y', v)²)) / (2 η)`. -/
theorem rioda_exact_step_aux {κmin κmax : ℝ} (hUM : CosineUpper M κmin)
    (hLM : CosineLower M κmax) (hUN : CosineUpper N κmin) (hLN : CosineLower N κmax)
    (hκ : κmax ≤ 0) {X : Set M} {Y : Set N} (hX : GConvexSet X) (hY : GConvexSet Y)
    {f : M → N → ℝ} {gx : ∀ x : M, N → T x} {gy : M → ∀ y : N, S y} {μ L η : ℝ} (hη : 0 < η)
    (hμ : 0 ≤ μ) (hL0 : 0 ≤ L) (hηL : η * L ≤ 1) (hf : StronglyConvexConcaveOn X Y f gx gy μ)
    (hlip : SaddleLipschitzOn X Y gx gy L) {x : M} {y : N} {a : M} {b : N} {x' : M} {y' : N}
    (hx : x ∈ X) (hy : y ∈ Y) (ha : IsProximalPoint X (fun z => f z y) η x a)
    (hb : IsProximalPoint Y (fun w => -f x w) η y b)
    (hx' : IsProximalPoint X (fun z => f z b) η x x')
    (hy' : IsProximalPoint Y (fun w => -f a w) η y y') {u : M} {v : N} (hu : u ∈ X)
    (hv : v ∈ Y) :
    f a v - f u b ≤ 1 / (2 * η) * (dist x u ^ 2 + dist y v ^ 2 -
      (1 + μ * η) * (dist x' u ^ 2 + dist y' v ^ 2)) := by
  have h1 := riod_step_exact_aux hUM hLM hκ hX hη hμ (hf.1 b hb.1)
    ((hlip.1 y hy).gSmoothOn (hf.1 y hy) hX) ha hx' hu
  have h2 := riod_step_exact_aux hUN hLN hκ hY hη hμ (hf.2 a ha.1)
    ((lipschitzGrad_neg (hlip.2.1 x hx)).gSmoothOn (hf.2 x hx) hY) hb hy' hv
  beta_reduce at h1 h2
  rw [neg_sub_neg (f a b) (f a v)] at h2
  have o1 : ⟪gx a b - gx a y, -logMap a x'⟫ ≤ L * dist b y * dist a x' := by
    have h3 := real_inner_le_norm (gx a b - gx a y) (-logMap a x')
    rw [norm_neg, norm_logMap] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right (hlip.2.2.1 a ha.1 b hb.1 y hy) dist_nonneg)
  have o2 : ⟪-gy a b - -gy x b, -logMap b y'⟫ ≤ L * dist a x * dist b y' := by
    have h3 := real_inner_le_norm (-gy a b - -gy x b) (-logMap b y')
    have h4 : ‖-gy a b - -gy x b‖ = ‖gy x b - gy a b‖ := by
      rw [neg_sub_neg]
    rw [norm_neg, norm_logMap, h4] at h3
    have h5 := hlip.2.2.2 b hb.1 x hx a ha.1
    rw [dist_comm x a] at h5
    exact h3.trans (mul_le_mul_of_nonneg_right h5 dist_nonneg)
  have hLc : L / 2 ≤ 1 / (2 * η) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  exact exact_assembly (m := μ * η) hL0 hLc h1 h2 rfl o1 o2

/-- The points of a run with exact updates lie in the sets. -/
theorem IsExactRIODARun.mem {X : Set M} {Y : Set N} {f : M → N → ℝ} {η : ℝ} {x : ℕ → M}
    {y : ℕ → N} {a : ℕ → M} {b : ℕ → N} (hrun : IsExactRIODARun X Y f η x y a b) (t : ℕ) :
    x t ∈ X ∧ y t ∈ Y ∧ a t ∈ X ∧ b t ∈ Y := by
  refine ⟨?_, ?_, (hrun.2.2 t).1.1, (hrun.2.2 t).2.1.1⟩
  · cases t with
    | zero => exact hrun.1
    | succ t => exact (hrun.2.2 t).2.2.1.1
  · cases t with
    | zero => exact hrun.2.1
    | succ t => exact (hrun.2.2 t).2.2.2.1

/-- **The gaps of a run with exact updates.** For every `(u, v) ∈ X × Y`, with
`A_t = d(x_t, u)² + d(y_t, v)²`,
`∑_{t < n} (f(a_t, v) - f(u, b_t)) + (μ/2) ∑_{t < n} A_{t+1} + A_n / (2 η) ≤ A_0 / (2 η)`. -/
theorem rioda_exact_sum_aux {κmin κmax : ℝ} (hUM : CosineUpper M κmin)
    (hLM : CosineLower M κmax) (hUN : CosineUpper N κmin) (hLN : CosineLower N κmax)
    (hκ : κmax ≤ 0) {X : Set M} {Y : Set N} (hX : GConvexSet X) (hY : GConvexSet Y)
    {f : M → N → ℝ} {gx : ∀ x : M, N → T x} {gy : M → ∀ y : N, S y} {μ L η : ℝ} (hη : 0 < η)
    (hμ : 0 ≤ μ) (hL0 : 0 ≤ L) (hηL : η * L ≤ 1) (hf : StronglyConvexConcaveOn X Y f gx gy μ)
    (hlip : SaddleLipschitzOn X Y gx gy L) {x : ℕ → M} {y : ℕ → N} {a : ℕ → M} {b : ℕ → N}
    (hrun : IsExactRIODARun X Y f η x y a b) {u : M} {v : N} (hu : u ∈ X) (hv : v ∈ Y)
    (n : ℕ) :
    ∑ t ∈ range n, (f (a t) v - f u (b t)) +
        μ / 2 * ∑ t ∈ range n, (dist (x (t + 1)) u ^ 2 + dist (y (t + 1)) v ^ 2) +
        1 / (2 * η) * (dist (x n) u ^ 2 + dist (y n) v ^ 2) ≤
      1 / (2 * η) * (dist (x 0) u ^ 2 + dist (y 0) v ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    have h := rioda_exact_step_aux hUM hLM hUN hLN hκ hX hY hη hμ hL0 hηL hf hlip (hrun.mem n).1
      (hrun.mem n).2.1 (hrun.2.2 n).1 (hrun.2.2 n).2.1 (hrun.2.2 n).2.2.1 (hrun.2.2 n).2.2.2 hu
      hv
    have e : 1 / (2 * η) * (dist (x n) u ^ 2 + dist (y n) v ^ 2 -
        (1 + μ * η) * (dist (x (n + 1)) u ^ 2 + dist (y (n + 1)) v ^ 2)) =
        1 / (2 * η) * (dist (x n) u ^ 2 + dist (y n) v ^ 2) -
          1 / (2 * η) * (dist (x (n + 1)) u ^ 2 + dist (y (n + 1)) v ^ 2) -
          μ / 2 * (dist (x (n + 1)) u ^ 2 + dist (y (n + 1)) v ^ 2) := by
      field_simp
      ring
    rw [e] at h
    linarith

/-- **RIODA with exact updates on a convex-concave problem.** For every `(u, v) ∈ X × Y`, the
uniform geodesic averages of the played points satisfy
`(t + 1) (f(ā_t, v) - f(u, b̄_t)) ≤ (d(x_0, u)² + d(y_0, v)²) / (2 η)`. -/
theorem rioda_exact_convex_aux {κmin κmax : ℝ} (hUM : CosineUpper M κmin)
    (hLM : CosineLower M κmax) (hUN : CosineUpper N κmin) (hLN : CosineLower N κmax)
    (hκ : κmax ≤ 0) {X : Set M} {Y : Set N} (hX : GConvexSet X) (hY : GConvexSet Y)
    {f : M → N → ℝ} {gx : ∀ x : M, N → T x} {gy : M → ∀ y : N, S y} {L η : ℝ} (hη : 0 < η)
    (hL0 : 0 ≤ L) (hηL : η * L ≤ 1) (hf : StronglyConvexConcaveOn X Y f gx gy 0)
    (hlip : SaddleLipschitzOn X Y gx gy L) {x : ℕ → M} {y : ℕ → N} {a : ℕ → M} {b : ℕ → N}
    (hrun : IsExactRIODARun X Y f η x y a b) {u : M} {v : N} (hu : u ∈ X) (hv : v ∈ Y)
    (t : ℕ) :
    ((t : ℝ) + 1) * (f (geodesicAverage (fun _ => 1) a t) v -
        f u (geodesicAverage (fun _ => 1) b t)) ≤
      1 / (2 * η) * (dist (x 0) u ^ 2 + dist (y 0) v ^ 2) := by
  have h1 := rioda_exact_sum_aux hUM hLM hUN hLN hκ hX hY hη le_rfl hL0 hηL hf hlip hrun hu hv
    (t + 1)
  have h2 := average_gap_le hX hY hf (fun t => (hrun.mem t).2.2.1) (fun t => (hrun.mem t).2.2.2)
    hu hv t
  have h3 : 0 ≤ 1 / (2 * η) * (dist (x (t + 1)) u ^ 2 + dist (y (t + 1)) v ^ 2) := by positivity
  simp only [zero_div, zero_mul, add_zero] at h1
  linarith

/-- **RIODA with exact updates against a saddle point.** The squared distance
`A_t = d(x_t, xs)² + d(y_t, ys)²` satisfies `A_t ≤ (1 + μ η)⁻ᵗ A_0`, and the gap of the played
points is at most `(1 + μ η)⁻ᵗ A_0 / (2 η)`. -/
theorem rioda_exact_saddle_aux {κmin κmax : ℝ} (hUM : CosineUpper M κmin)
    (hLM : CosineLower M κmax) (hUN : CosineUpper N κmin) (hLN : CosineLower N κmax)
    (hκ : κmax ≤ 0) {X : Set M} {Y : Set N} (hX : GConvexSet X) (hY : GConvexSet Y)
    {f : M → N → ℝ} {gx : ∀ x : M, N → T x} {gy : M → ∀ y : N, S y} {μ L η : ℝ} (hη : 0 < η)
    (hμ : 0 ≤ μ) (hL0 : 0 ≤ L) (hηL : η * L ≤ 1) (hf : StronglyConvexConcaveOn X Y f gx gy μ)
    (hlip : SaddleLipschitzOn X Y gx gy L) {xs : M} {ys : N}
    (hs : IsSaddlePointOn X Y f xs ys) {x : ℕ → M} {y : ℕ → N} {a : ℕ → M} {b : ℕ → N}
    (hrun : IsExactRIODARun X Y f η x y a b) :
    (∀ t, dist (x t) xs ^ 2 + dist (y t) ys ^ 2 ≤
        ((1 + μ * η)⁻¹) ^ t * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2)) ∧
      ∀ t, f (a t) ys - f xs (b t) ≤
        1 / (2 * η) * (((1 + μ * η)⁻¹) ^ t * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2)) := by
  have hq : 0 < 1 + μ * η := by positivity
  have hstep := fun t => rioda_exact_step_aux hUM hLM hUN hLN hκ hX hY hη hμ hL0 hηL hf hlip
    (hrun.mem t).1 (hrun.mem t).2.1 (hrun.2.2 t).1 (hrun.2.2 t).2.1 (hrun.2.2 t).2.2.1
    (hrun.2.2 t).2.2.2 hs.1 hs.2.1
  have hg := fun t => saddle_gap_nonneg hs (hrun.mem t).2.2.1 (hrun.mem t).2.2.2
  have hc0 : 0 < 1 / (2 * η) := by positivity
  have hA : ∀ t, dist (x t) xs ^ 2 + dist (y t) ys ^ 2 ≤
      ((1 + μ * η)⁻¹) ^ t * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 := nonneg_of_mul_nonneg_right ((hg t).trans (hstep t)) hc0
      have h2 : dist (x (t + 1)) xs ^ 2 + dist (y (t + 1)) ys ^ 2 ≤
          (1 + μ * η)⁻¹ * (dist (x t) xs ^ 2 + dist (y t) ys ^ 2) := by
        rw [le_inv_mul_iff₀ hq]
        linarith
      have h3 := mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ (1 + μ * η)⁻¹)
      have h4 : ((1 + μ * η)⁻¹) ^ (t + 1) * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) =
          (1 + μ * η)⁻¹ * (((1 + μ * η)⁻¹) ^ t * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2)) := by
        rw [pow_succ]
        ring
      rw [h4]
      exact h2.trans h3
  refine ⟨hA, fun t => ?_⟩
  have h1 := hstep t
  have h2 : 0 ≤ (1 + μ * η) * (dist (x (t + 1)) xs ^ 2 + dist (y (t + 1)) ys ^ 2) := by
    positivity
  have h3 : 1 / (2 * η) * (dist (x t) xs ^ 2 + dist (y t) ys ^ 2 -
      (1 + μ * η) * (dist (x (t + 1)) xs ^ 2 + dist (y (t + 1)) ys ^ 2)) ≤
      1 / (2 * η) * (dist (x t) xs ^ 2 + dist (y t) ys ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hc0.le
  exact h1.trans (h3.trans (mul_le_mul_of_nonneg_left (hA t) hc0.le))

end Lemmata.RiemannianOptimism
