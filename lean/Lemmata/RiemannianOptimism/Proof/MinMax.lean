module

public import Lemmata.RiemannianOptimism.Proof.Regret

@[expose] public section

/-!
# From online learning to min-max problems

The inequality of one round of RIOD is applied to both players of a min-max problem, with the
saddle point as comparator. The two optimism terms are bounded through the Lipschitz condition
on the partial gradients in the other variable, and for `η ≤ 1 / (4 L)` they are absorbed by
the negative terms of the two steps.
-/

namespace Lemmata.RiemannianOptimism

open Lemmata.Riemannian
open scoped RealInnerProductSpace

universe u v u' v'

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
  {N : Type u'} [MetricSpace N] {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)]
  [∀ x, InnerProductSpace ℝ (S x)] [GeodesicSpace N S]

/-- A field with an `L`-Lipschitz gradient stays so under a change of sign. -/
theorem lipschitzGrad_neg {X : Set M} {g : ∀ x, T x} {L : ℝ} (h : GLipschitzGradOn X g L) :
    GLipschitzGradOn X (fun x => -g x) L := fun x hx y hy => by
  have h1 := h x hx y hy
  have h2 : -g x - transport y x (-g y) = -(g x - transport y x (g y)) := by
    rw [map_neg]
    abel
  rw [h2, norm_neg]
  exact h1

omit [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] in
/-- The two distances from the played point, in terms of the distances from the exact proximal
point of the hint. -/
theorem sq_dist_add_sq_dist_le {e : ℝ} {x q a b : M} (haq : dist a q ^ 2 ≤ e * dist q x ^ 2) :
    dist a b ^ 2 + dist a x ^ 2 ≤ 4 * e * dist q x ^ 2 + 2 * dist q x ^ 2 + 2 * dist q b ^ 2 := by
  have h1 : dist a b ≤ dist a q + dist q b := dist_triangle a q b
  have h2 : dist a x ≤ dist a q + dist q x := dist_triangle a q x
  nlinarith [pow_le_pow_left₀ (dist_nonneg (x := a) (y := b)) h1 2,
    pow_le_pow_left₀ (dist_nonneg (x := a) (y := x)) h2 2, sq_nonneg (dist a q - dist q b),
    sq_nonneg (dist a q - dist q x)]

/-- The arithmetic of the reduction: the two step inequalities and the bounds for the two
optimism terms give the inequality of Lemma 8. -/
theorem reduction_assembly {c L e Δ m Cx Cy Ex Ey fa fb fxs fys ox oy Xu Xu' Yu Yu' Qxb Qxx Qyb
    Qyx dby dax' dxa dby' : ℝ} (hL : 0 ≤ L)
    (hx : fa - fxs ≤ ox + c * (Xu + (Δ - 1 - m / 2) * Xu') +
      c * ((Cx - 3 / 4) * Qxb + (Cx - 1) * Qxx) + Ex * Δ / 2)
    (hy : fys - fb ≤ oy + c * (Yu + (Δ - 1 - m / 2) * Yu') +
      c * ((Cy - 3 / 4) * Qyb + (Cy - 1) * Qyx) + Ey * Δ / 2)
    (hfab : fa = fb) (hox : ox ≤ L * dby * dax') (hoy : oy ≤ L * dxa * dby')
    (h1 : dax' ^ 2 + dxa ^ 2 ≤ 4 * e * Qxx + 2 * Qxx + 2 * Qxb)
    (h2 : dby' ^ 2 + dby ^ 2 ≤ 4 * e * Qyx + 2 * Qyx + 2 * Qyb) :
    fys - fxs ≤ c * (Xu + Yu + (Δ - 1 - m / 2) * (Xu' + Yu')) +
      (L + c * (Cx - 3 / 4)) * Qxb + (L + c * (Cy - 3 / 4)) * Qyb +
      (L * (1 + 2 * e) + c * (Cx - 1)) * Qxx + (L * (1 + 2 * e) + c * (Cy - 1)) * Qyx +
      (Ex + Ey) * Δ / 2 := by
  have h3 : L * dby * dax' + L * dxa * dby' ≤
      L / 2 * (dax' ^ 2 + dxa ^ 2 + (dby' ^ 2 + dby ^ 2)) := by
    nlinarith [mul_nonneg hL (sq_nonneg (dby - dax')), mul_nonneg hL (sq_nonneg (dxa - dby'))]
  have h4 : L / 2 * (dax' ^ 2 + dxa ^ 2 + (dby' ^ 2 + dby ^ 2)) ≤
      L / 2 * (4 * e * Qxx + 2 * Qxx + 2 * Qxb + (4 * e * Qyx + 2 * Qyx + 2 * Qyb)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

/-- **Lemma 8, the online-to-min-max reduction.** For a step of RIODA and a point
`(xs, ys) ∈ X × Y`,
`f(a, ys) - f(xs, b) ≤ (d(x, xs)² + d(y, ys)² + (Δ - 1 - μη/2) (d(x', xs)² + d(y', ys)²)) / (2η)
  + (L + (Cx - 3/4)/(2η)) d(qx, x')² + (L + (Cy - 3/4)/(2η)) d(qy, y')²
  + (L (1 + 2ε') + (Cx - 1)/(2η)) d(qx, x)² + (L (1 + 2ε') + (Cy - 1)/(2η)) d(qy, y)²
  + (Ex + Ey) Δ / 2`
with `ε' = 2 η ε` and the constants `Cx`, `Cy` of the two steps. -/
theorem reduction_aux {κmin κmax : ℝ} (hUM : CosineUpper M κmin) (hLM : CosineLower M κmax)
    (hHM : HessianBound M κmin κmax) (hUN : CosineUpper N κmin) (hLN : CosineLower N κmax)
    (hHN : HessianBound N κmin κmax) (hκmin : κmin ≤ 0) (hκ : κmax ≤ 0) {X : Set M}
    {Y : Set N} (hX : GConvexSet X) (hY : GConvexSet Y) {f : M → N → ℝ}
    {gx : ∀ x : M, N → T x} {gy : M → ∀ y : N, S y} {μ L η ε Δ Ex Ey : ℝ} (hη : 0 < η)
    (hμ : 0 ≤ μ) (hμη : μ * η ≤ 1) (hL0 : 0 ≤ L)
    (hf : StronglyConvexConcaveOn X Y f gx gy μ) (hlip : SaddleLipschitzOn X Y gx gy L)
    {x : M} {y : N} {qx px : M} {qy py : N} {a : M} {b : N} {x' : M} {y' : N} (hx : x ∈ X)
    (hy : y ∈ Y) (hstep : IsRIODAStep X Y f η ε x y qx px qy py a b x' y') (hε : 0 ≤ ε)
    (hε4 : 2 * η * ε < 1 / 4) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hEx : 0 < Ex) (hEy : 0 < Ey)
    {xs : M} {ys : N} (hxs : xs ∈ X) (hys : ys ∈ Y) :
    f a ys - f xs b ≤
      1 / (2 * η) * (dist x xs ^ 2 + dist y ys ^ 2 +
        (Δ - 1 - μ * η / 2) * (dist x' xs ^ 2 + dist y' ys ^ 2)) +
      (L + 1 / (2 * η) * (riodConstant η L κmin (2 * η * ε) Δ Ex ‖gx a y‖ - 3 / 4)) *
        dist qx x' ^ 2 +
      (L + 1 / (2 * η) * (riodConstant η L κmin (2 * η * ε) Δ Ey ‖gy x b‖ - 3 / 4)) *
        dist qy y' ^ 2 +
      (L * (1 + 2 * (2 * η * ε)) +
        1 / (2 * η) * (riodConstant η L κmin (2 * η * ε) Δ Ex ‖gx a y‖ - 1)) * dist qx x ^ 2 +
      (L * (1 + 2 * (2 * η * ε)) +
        1 / (2 * η) * (riodConstant η L κmin (2 * η * ε) Δ Ey ‖gy x b‖ - 1)) * dist qy y ^ 2 +
      (Ex + Ey) * Δ / 2 := by
  obtain ⟨hsx, hsy⟩ := hstep
  have ha : a ∈ X := hsx.2.2.1
  have hb : b ∈ Y := hsy.2.2.1
  have hx' : x' ∈ X := hsx.2.2.2.1
  have hy' : y' ∈ Y := hsy.2.2.2.1
  -- the two steps
  have h1 := riod_step_aux hUM hLM hHM hκmin hκ hX hη hμ hμη (hf.1 b hb)
    ((hf.1 y hy).gConvexOn hμ) (hlip.1 y hy) hsx hε hε4 hΔ hΔ1 hEx hxs
  have h2 := riod_step_aux hUN hLN hHN hκmin hκ hY hη hμ hμη (hf.2 a ha)
    ((hf.2 x hx).gConvexOn hμ) (lipschitzGrad_neg (hlip.2.1 x hx)) hsy hε hε4 hΔ hΔ1 hEy hys
  rw [norm_neg] at h2
  beta_reduce at h1 h2
  rw [neg_sub_neg (f a b) (f a ys)] at h2
  -- the optimism terms
  have o1 : ⟪gx a b - gx a y, -logMap a x'⟫ ≤ L * dist b y * dist a x' := by
    have h3 := real_inner_le_norm (gx a b - gx a y) (-logMap a x')
    rw [norm_neg, norm_logMap] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right (hlip.2.2.1 a ha b hb y hy) dist_nonneg)
  have o2 : ⟪-gy a b - -gy x b, -logMap b y'⟫ ≤ L * dist x a * dist b y' := by
    have h3 := real_inner_le_norm (-gy a b - -gy x b) (-logMap b y')
    have h4 : ‖-gy a b - -gy x b‖ = ‖gy x b - gy a b‖ := by
      rw [neg_sub_neg]
    rw [norm_neg, norm_logMap, h4] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right (hlip.2.2.2 b hb x hx a ha) dist_nonneg)
  -- the distances from the played points
  have F2x := sq_dist_le_of_isProximalPoint hUM hLM hκ hX
    (((hf.1 y hy).gConvexOn hμ).geodesicallyConvexOn hX) hη hsx.1 ha hsx.2.2.2.2.1
  have F2y := sq_dist_le_of_isProximalPoint hUN hLN hκ hY
    (((hf.2 x hx).gConvexOn hμ).geodesicallyConvexOn hY) hη hsy.1 hb hsy.2.2.2.2.1
  rw [dist_comm x qx] at F2x
  rw [dist_comm y qy] at F2y
  have d1 := sq_dist_add_sq_dist_le (b := x') F2x
  have d2 := sq_dist_add_sq_dist_le (b := y') F2y
  rw [dist_comm a x] at d1
  rw [dist_comm b y] at d2
  rw [dist_comm b y] at o1
  have h := reduction_assembly (c := 1 / (2 * η)) (m := μ * η) hL0 h1 h2 (by ring) o1 o2 d1 d2
  linarith

end Lemmata.RiemannianOptimism
