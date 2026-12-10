module

public import Lemmata.RiemannianGD.Defs

@[expose] public section

/-!
# One step of the proximal point method

The proximal point method solves, in step `t`, the regularized problem around the current point
`z`, exactly or up to an error. The solution `z*` of the original problem enters through one
inequality for the new point `z'` and a vector `v` at `z'`: for an exact step,
`η • v = logMap z' z`, and for an inexact step this holds up to the error
`r = η • v - logMap z' z`. The lower cosine inequality for the triangle `z'`, `z`, `z*` turns
this into a bound for `⟪-v, logMap z' z*⟫`:

`2 η ⟪-v, logMap z' z*⟫ ≤ d(z, z*)² - (1 - Δ) d(z', z*)²`  if `‖r‖² ≤ Δ δ d(z', z)²`.

For a minimization problem `v` is a subgradient at `z'`, and the left side bounds the gap.
-/

namespace Lemmata.RiemannianGD

open Lemmata.Riemannian
open scoped RealInnerProductSpace

universe u v

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- Young's inequality in the form used for inexact steps: if `a² ≤ Δ b`, then
`2 a d ≤ b + Δ d²`. -/
theorem two_mul_mul_le_of_sq_le {a b d Δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hΔ : 0 ≤ Δ) (h : a ^ 2 ≤ Δ * b) : 2 * a * d ≤ b + Δ * d ^ 2 := by
  have h1 : (2 * a * d) ^ 2 ≤ (b + Δ * d ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (b - Δ * d ^ 2), mul_le_mul_of_nonneg_right h (sq_nonneg d)]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h1

/-- `√2 ≤ 10 / 7`. -/
theorem sqrt_two_le : (√2 : ℝ) ≤ 10 / 7 := by
  have h : (√2 : ℝ) ≤ √((10 / 7) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
  rwa [Real.sqrt_sq (by norm_num)] at h

/-- From `d² ≤ 2 R²` to `d ≤ (10 / 7) R`. -/
theorem le_of_sq_le_two_mul_sq {d R : ℝ} (hR : 0 ≤ R) (h : d ^ 2 ≤ 2 * R ^ 2) :
    d ≤ 10 / 7 * R := by
  have h1 : d ^ 2 ≤ (10 / 7 * R) ^ 2 := by nlinarith [sq_nonneg R]
  exact (abs_le_of_sq_le_sq' h1 (by positivity)).2

/-! ### An exact step -/

/-- **An exact proximal step.** Let `⟪logMap p z, logMap p zs⟫ ≤ 0`, as for the proximal point
`p` of `z` and a solution `zs`, and let `D` bound the distances from `zs` along the geodesic
from `p` to `z`. Then `δ_D d(p, z)² + d(p, zs)² ≤ d(z, zs)²`. -/
theorem prox_step_exact_aux {κ : ℝ} (hL : CosineLower M κ) {z p zs : M} {D : ℝ}
    (hD : ∀ s ∈ Set.Icc (0 : ℝ) 1, dist zs (geodesic p z s) ≤ D)
    (hπ : 0 < κ → D * √κ < Real.pi) (hobt : ⟪logMap p z, logMap p zs⟫ ≤ 0) :
    delta κ D * dist p z ^ 2 + dist p zs ^ 2 ≤ dist z zs ^ 2 := by
  have h := hL p z zs D hD hπ
  linarith

/-- The exact proximal point is at most as far from the solution as the point, if it is at most
as far from the point as the solution is. -/
theorem dist_prox_le_of_obtuse {κ : ℝ} (hL : CosineLower M κ) {z p zs : M}
    (hfej : dist p z ≤ dist zs z) (hobt : ⟪logMap p z, logMap p zs⟫ ≤ 0)
    (hπ : 0 < κ → 2 * dist z zs * √κ < Real.pi) (hδ : 0 ≤ delta κ (2 * dist z zs)) :
    dist p zs ≤ dist z zs := by
  have hD : ∀ s ∈ Set.Icc (0 : ℝ) 1, dist zs (geodesic p z s) ≤ 2 * dist z zs := fun s hs => by
    have h := dist_geodesic_le_add_right p z zs hs
    rw [dist_comm zs z] at h hfej
    linarith
  have h1 := prox_step_exact_aux hL hD hπ hobt
  have h2 : dist p zs ^ 2 ≤ dist z zs ^ 2 := by
    nlinarith [mul_nonneg hδ (sq_nonneg (dist p z))]
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).mp h2

/-- The proximal point `p` of `z` for a geodesically convex function and a minimizer `zs`:
`⟪logMap p z, logMap p zs⟫ ≤ 0`. -/
theorem inner_le_zero_of_isProximalPoint {κ : ℝ} (hU : CosineUpper M κ) {X : Set M}
    (hX : GConvexSet X) {f : M → ℝ} (hf : GeodesicallyConvexOn X f) {zs : M} (hzs : zs ∈ X)
    (hmin : ∀ y ∈ X, f zs ≤ f y) {η : ℝ} (hη : 0 < η) {z p : M}
    (hp : IsProximalPoint X f η z p) : ⟪logMap p z, logMap p zs⟫ ≤ 0 := by
  have hsub := hU.isSubgradientOn_of_isProximalPoint hX (geodesicallyConvexOn_iff.mp hf) hη hp
  have h1 := hsub zs hzs
  have h2 := hmin p hp.1
  rw [real_inner_smul_left] at h1
  have h3 : η⁻¹ * ⟪logMap p z, logMap p zs⟫ ≤ 0 := by linarith
  by_contra hpos
  rw [not_le] at hpos
  have := mul_pos (inv_pos.mpr hη) hpos
  linarith

/-- **Proposition 6, one step.** The proximal point of `z` for a geodesically convex function
is at most as far from a minimizer `zs` as `z` is. -/
theorem dist_isProximalPoint_le {κmin κmax : ℝ} (hU : CosineUpper M κmin)
    (hL : CosineLower M κmax) {X : Set M} (hX : GConvexSet X) {f : M → ℝ}
    (hf : GeodesicallyConvexOn X f) {zs : M} (hzs : zs ∈ X) (hmin : ∀ y ∈ X, f zs ≤ f y)
    {η : ℝ} (hη : 0 < η) {z p : M} (hp : IsProximalPoint X f η z p)
    (hπ : 0 < κmax → 2 * dist z zs * √κmax < Real.pi)
    (hδ : 0 ≤ delta κmax (2 * dist z zs)) : dist p zs ≤ dist z zs :=
  dist_prox_le_of_obtuse hL (hp.dist_le hη hzs (hmin p hp.1))
    (inner_le_zero_of_isProximalPoint hU hX hf hzs hmin hη hp) hπ hδ

/-- **Proposition 6.** The points of the exact proximal point method do not move away from a
minimizer. -/
theorem rppa_dist_le {κmin κmax : ℝ} (hU : CosineUpper M κmin) (hL : CosineLower M κmax)
    {X : Set M} (hX : GConvexSet X) {f : M → ℝ} (hf : GeodesicallyConvexOn X f) {zs : M}
    (hzs : zs ∈ X) (hmin : ∀ y ∈ X, f zs ≤ f y) {η R : ℝ} (hη : 0 < η) {z : ℕ → M}
    (hp : ∀ t, IsProximalPoint X f η (z t) (z (t + 1))) (h0 : dist (z 0) zs ≤ R)
    (hπ : 0 < κmax → 2 * R * √κmax < Real.pi) (hδ : 0 ≤ delta κmax (2 * R)) (t : ℕ) :
    dist (z (t + 1)) zs ≤ dist (z t) zs ∧ dist (z t) zs ≤ R := by
  have key : ∀ t, dist (z t) zs ≤ R → dist (z (t + 1)) zs ≤ dist (z t) zs := fun t ht => by
    have h2 : 2 * dist (z t) zs ≤ 2 * R := by linarith
    refine dist_isProximalPoint_le hU hL hX hf hzs hmin hη (hp t) (fun hκ => ?_) ?_
    · exact (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)).trans_lt (hπ hκ)
    · exact hδ.trans (delta_anti κmax (by positivity) h2 hπ)
  have hR : ∀ t, dist (z t) zs ≤ R := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih => exact (key t ih).trans ih
  exact ⟨key t (hR t), hR t⟩

/-! ### An inexact step -/

/-- **An inexact proximal step.** Let `D` bound the distances from `zs` along the geodesic from
the new point `z'` to `z`, let `0 ≤ β ≤ δ_D` and `Δ ≥ 0`, and let the error of the step satisfy
`‖η • v - logMap z' z‖² ≤ Δ β d(z', z)²`. Then
`2 η ⟪-v, logMap z' zs⟫ ≤ d(z, zs)² - (1 - Δ) d(z', zs)²`. -/
theorem prox_step_inexact_aux {κ : ℝ} (hL : CosineLower M κ) {z z' zs : M} {v : T z'}
    {η Δ β D : ℝ} (hD : ∀ s ∈ Set.Icc (0 : ℝ) 1, dist zs (geodesic z' z s) ≤ D)
    (hπ : 0 < κ → D * √κ < Real.pi) (hβ0 : 0 ≤ β) (hβ : β ≤ delta κ D) (hΔ : 0 ≤ Δ)
    (hcrit : ‖η • v - logMap z' z‖ ^ 2 ≤ Δ * β * dist z' z ^ 2) :
    2 * η * ⟪-v, logMap z' zs⟫ ≤ dist z zs ^ 2 - (1 - Δ) * dist z' zs ^ 2 := by
  have h1 := hL z' z zs D hD hπ
  obtain ⟨r, hr⟩ : ∃ r, r = η • v - logMap z' z := ⟨_, rfl⟩
  have hv : η • v = logMap z' z + r := by rw [hr]; abel
  have h2 : 2 * η * ⟪-v, logMap z' zs⟫ =
      -(2 * ⟪logMap z' z, logMap z' zs⟫) - 2 * ⟪r, logMap z' zs⟫ := by
    have h := congrArg (fun w => ⟪w, logMap z' zs⟫) hv
    simp only [real_inner_smul_left, inner_add_left] at h
    rw [inner_neg_left]
    linarith
  have h3 : -⟪r, logMap z' zs⟫ ≤ ‖r‖ * dist z' zs := by
    have h := abs_real_inner_le_norm r (logMap z' zs)
    rw [norm_logMap] at h
    linarith [neg_abs_le ⟪r, logMap z' zs⟫]
  rw [← hr, mul_assoc] at hcrit
  have h4 := two_mul_mul_le_of_sq_le (norm_nonneg r)
    (mul_nonneg hβ0 (sq_nonneg (dist z' z))) (dist_nonneg (x := z') (y := zs)) hΔ hcrit
  have h5 : β * dist z' z ^ 2 ≤ delta κ D * dist z' z ^ 2 :=
    mul_le_mul_of_nonneg_right hβ (sq_nonneg _)
  rw [h2]
  linarith

/-- An inexact proximal step for an upper curvature bound `κ ≤ 0`: no bound on distances is
needed, and the error is measured against `Δ d(z', z)²`. -/
theorem prox_step_inexact_of_nonpos {κ : ℝ} (hL : CosineLower M κ) (hκ : κ ≤ 0) {z z' zs : M}
    {v : T z'} {η Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hcrit : ‖η • v - logMap z' z‖ ^ 2 ≤ Δ * dist z' z ^ 2) :
    2 * η * ⟪-v, logMap z' zs⟫ ≤ dist z zs ^ 2 - (1 - Δ) * dist z' zs ^ 2 := by
  refine prox_step_inexact_aux hL (β := 1) (D := max (dist zs z') (dist zs z))
    (fun s hs => hL.dist_geodesic_le_max hκ z' z zs hs) (fun h => absurd h (not_lt.mpr hκ))
    zero_le_one (delta_of_nonpos hκ _).ge hΔ ?_
  rwa [mul_one]

/-- The new point of an inexact step that is close to the exact proximal point `p` is at most
`3/2` times as far from the solution as the old point. -/
theorem dist_le_of_prox_criterion {κ : ℝ} (hL : CosineLower M κ) {z z' p zs : M}
    (hfej : dist p z ≤ dist zs z) (hobt : ⟪logMap p z, logMap p zs⟫ ≤ 0)
    (hc1 : dist z' p ≤ dist z p / 2) (hπ : 0 < κ → 2 * dist z zs * √κ < Real.pi)
    (hδ : 0 ≤ delta κ (2 * dist z zs)) : dist z' zs ≤ 3 / 2 * dist z zs := by
  have h1 := dist_prox_le_of_obtuse hL hfej hobt hπ hδ
  have h2 := dist_triangle z' p zs
  rw [dist_comm zs z] at hfej
  rw [dist_comm z p] at hc1
  linarith

/-- **One step of the inexact proximal point method.** If `d(z, zs)² ≤ 2 R²`, the new point is
in the ball of radius `5 R` around `zs`, and the inequality of an inexact step holds with the
constant `δ_{5R}`. -/
theorem rippa_step {κ : ℝ} (hL : CosineLower M κ) {z z' p zs : M} {v : T z'} {η Δ R : ℝ}
    (hπ : 0 < κ → 5 * R * √κ < Real.pi) (hδ : 0 ≤ delta κ (5 * R)) (hR : 0 ≤ R)
    (hz : dist z zs ^ 2 ≤ 2 * R ^ 2) (hfej : dist p z ≤ dist zs z)
    (hobt : ⟪logMap p z, logMap p zs⟫ ≤ 0) (hc1 : dist z' p ≤ dist z p / 2) (hΔ : 0 ≤ Δ)
    (hc2 : ‖η • v - logMap z' z‖ ^ 2 ≤ Δ * delta κ (5 * R) * dist z' z ^ 2) :
    dist z' zs ≤ 5 * R ∧
      2 * η * ⟪-v, logMap z' zs⟫ ≤ dist z zs ^ 2 - (1 - Δ) * dist z' zs ^ 2 := by
  have hzr := le_of_sq_le_two_mul_sq hR hz
  have h2 : 2 * dist z zs ≤ 5 * R := by linarith
  have hloc : dist z' zs ≤ 3 / 2 * dist z zs :=
    dist_le_of_prox_criterion hL hfej hobt hc1
      (fun hκ => (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)).trans_lt (hπ hκ))
      (hδ.trans (delta_anti κ (by positivity) h2 hπ))
  refine ⟨by linarith, ?_⟩
  refine prox_step_inexact_aux hL (D := 5 * R) (fun s hs => ?_) hπ hδ le_rfl hΔ hc2
  have h3 := dist_geodesic_le_add_right z' z zs hs
  have h4 := dist_triangle z' zs z
  rw [dist_comm zs z] at h3 h4
  linarith

end Lemmata.RiemannianGD
