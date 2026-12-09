module

public import Lemmata.Riemannian.Proof.Comparison

@[expose] public section

/-!
# Moving quadratics

Let `y` be the point with `logMap x y = r • zx` for a tangent vector `zx` at `x`, and let
`zy = transport x y zx + logMap y x` be the vector at `y` that points to the same place, seen
from `y`. The lemmas compare the quadratic `‖zy + ay - logMap y p‖² + (ξ - 1) ‖zy + ay‖²` in the
tangent space at `y` with the corresponding quadratic at `x`. For `ay = 0` the two cosine
inequalities suffice; for a transported vector `ay = transport x y ax` the Hessian bound is
needed, and the quadratics differ by at most a multiple of `‖ax‖²`.
-/

namespace Lemmata.Riemannian

open scoped RealInnerProductSpace

universe u v

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- The vector `zy` is `(1 - r)` times the transported vector `zx`. -/
theorem transport_add_logMap {x y : M} {zx : T x} {r : ℝ} (hy : logMap x y = r • zx) :
    transport x y zx + logMap y x = (1 - r) • transport x y zx := by
  have h := transport_logMap x y
  rw [hy, map_smul] at h
  rw [← neg_eq_iff_eq_neg] at h
  rw [← h]
  module

/-- For `r ≠ 0` the transported vector `zx` is a multiple of `logMap y x`. -/
theorem transport_eq_of_logMap {x y : M} {zx : T x} {r : ℝ} (hy : logMap x y = r • zx)
    (hr : r ≠ 0) : transport x y zx = -(r⁻¹ • logMap y x) := by
  have h := transport_logMap x y
  rw [hy, map_smul] at h
  have h2 : logMap y x = -(r • transport x y zx) := by rw [h, neg_neg]
  rw [h2, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hr, one_smul]

/-- A transported vector `zy + ay` is the transport of `(1 - r) • zx + ax`. -/
theorem transport_add_logMap_add {x y : M} {zx ax : T x} {r : ℝ} (hy : logMap x y = r • zx) :
    transport x y zx + logMap y x + transport x y ax = transport x y ((1 - r) • zx + ax) := by
  rw [transport_add_logMap hy, map_add, map_smul]

/-- The square of the distance, in the tangent space at `y`, from a transported vector to
`logMap y p`. -/
theorem norm_transport_sub_logMap_sq (x y p : M) (w : T x) :
    ‖transport x y w - logMap y p‖ ^ 2 =
      ‖w‖ ^ 2 - 2 * ⟪w, transport y x (logMap y p)⟫ + dist y p ^ 2 := by
  rw [norm_sub_sq_real, norm_transport, inner_transport, norm_logMap]

/-! ### The exact case -/

/-- **Moving quadratics, upper bound.** Let `logMap x y = r • zx` with `0 ≤ r ≤ 1` and
`zy = transport x y zx + logMap y x`. If the upper cosine inequality holds and `ξ` is at least
`ζ` at the distances `d(x, p)` and `d(y, p)`, then
`‖zy - logMap y p‖² + (ξ - 1) ‖zy‖² ≤ ‖zx - logMap x p‖² + (ξ - 1) ‖zx‖²`. -/
theorem CosineUpper.moving_quadratics {κ : ℝ} (hU : CosineUpper M κ) (x y p : M) (zx : T x)
    {r ξ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hy : logMap x y = r • zx)
    (hξx : zeta κ (dist x p) ≤ ξ) (hξy : zeta κ (dist y p) ≤ ξ) :
    ‖transport x y zx + logMap y x - logMap y p‖ ^ 2 +
        (ξ - 1) * ‖transport x y zx + logMap y x‖ ^ 2 ≤
      ‖zx - logMap x p‖ ^ 2 + (ξ - 1) * ‖zx‖ ^ 2 := by
  rcases eq_or_lt_of_le hr.1 with h0 | h0
  · -- `r = 0`: the two points agree
    rw [← h0, zero_smul] at hy
    obtain rfl : y = x := logMap_eq_zero_iff.mp hy
    rw [transport_self, logMap_self, add_zero]
  have hU1 := hU x y p
  have hU2 := hU y x p
  rw [dist_comm y x] at hU2
  have hd : dist x y ^ 2 = r ^ 2 * ‖zx‖ ^ 2 := by
    rw [← norm_logMap, hy, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  -- the transported vector in terms of `logMap y x`
  have ht : transport x y zx = -(r⁻¹ • logMap y x) := transport_eq_of_logMap hy h0.ne'
  have hzy : transport x y zx + logMap y x = (1 - r) • transport x y zx :=
    transport_add_logMap hy
  have e1 : ‖(1 - r) • transport x y zx - logMap y p‖ ^ 2 =
      (1 - r) ^ 2 * ‖zx‖ ^ 2 + 2 * (1 - r) * r⁻¹ * ⟪logMap y x, logMap y p⟫ + dist y p ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_transport,
      norm_logMap, real_inner_smul_left, ht, inner_neg_left, real_inner_smul_left]
    ring
  have e2 : ‖(1 - r) • transport x y zx‖ ^ 2 = (1 - r) ^ 2 * ‖zx‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_transport]
  have e3 : ‖zx - logMap x p‖ ^ 2 =
      ‖zx‖ ^ 2 - 2 * r⁻¹ * ⟪logMap x y, logMap x p⟫ + dist x p ^ 2 := by
    rw [norm_sub_sq_real, norm_logMap, hy, real_inner_smul_left, ← mul_assoc, mul_assoc 2,
      inv_mul_cancel₀ h0.ne', mul_one]
  rw [hzy, e1, e2, e3]
  have hZ : 0 ≤ ‖zx‖ ^ 2 := sq_nonneg _
  have hr1 : 0 ≤ 1 - r := sub_nonneg.mpr hr.2
  have hri : 0 < r⁻¹ := inv_pos.mpr h0
  -- the two cosine inequalities with the constant `ξ`
  have c1 : 2 * ⟪logMap x y, logMap x p⟫ ≤
      ξ * (r ^ 2 * ‖zx‖ ^ 2) + dist x p ^ 2 - dist y p ^ 2 := by
    rw [hd] at hU1
    nlinarith [mul_nonneg (sq_nonneg r) hZ]
  have c2 : 2 * ⟪logMap y x, logMap y p⟫ ≤
      ξ * (r ^ 2 * ‖zx‖ ^ 2) + dist y p ^ 2 - dist x p ^ 2 := by
    rw [hd] at hU2
    nlinarith [mul_nonneg (sq_nonneg r) hZ]
  have c1' := mul_le_mul_of_nonneg_left c1 hri.le
  have c2' := mul_le_mul_of_nonneg_left c2 (mul_nonneg hr1 hri.le)
  have hrr : r⁻¹ * r = 1 := inv_mul_cancel₀ h0.ne'
  have k1 : r⁻¹ * (ξ * (r ^ 2 * ‖zx‖ ^ 2)) = ξ * r * ‖zx‖ ^ 2 := by
    calc r⁻¹ * (ξ * (r ^ 2 * ‖zx‖ ^ 2)) = (r⁻¹ * r) * (ξ * r * ‖zx‖ ^ 2) := by ring
      _ = ξ * r * ‖zx‖ ^ 2 := by rw [hrr, one_mul]
  have k2 : (1 - r) * r⁻¹ * (dist y p ^ 2 - dist x p ^ 2) =
      r⁻¹ * (dist y p ^ 2 - dist x p ^ 2) - (dist y p ^ 2 - dist x p ^ 2) := by
    calc (1 - r) * r⁻¹ * (dist y p ^ 2 - dist x p ^ 2) =
          r⁻¹ * (dist y p ^ 2 - dist x p ^ 2) - (r⁻¹ * r) * (dist y p ^ 2 - dist x p ^ 2) := by
          ring
      _ = _ := by rw [hrr, one_mul]
  nlinarith [k1, k2, c1', c2']

/-- **Moving quadratics, lower bound.** In the same situation, if the lower cosine inequality
holds and `D` bounds the distances from `p` along the geodesic from `x` to `y`, then
`‖zx - logMap x p‖² + (δ_D - 1) ‖zx‖² ≤ ‖zy - logMap y p‖² + (δ_D - 1) ‖zy‖²`. -/
theorem CosineLower.moving_quadratics {κ : ℝ} (hL : CosineLower M κ) (x y p : M) (zx : T x)
    {r D : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hy : logMap x y = r • zx)
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist p (geodesic x y t) ≤ D)
    (hπ : 0 < κ → D * √κ < Real.pi) :
    ‖zx - logMap x p‖ ^ 2 + (delta κ D - 1) * ‖zx‖ ^ 2 ≤
      ‖transport x y zx + logMap y x - logMap y p‖ ^ 2 +
        (delta κ D - 1) * ‖transport x y zx + logMap y x‖ ^ 2 := by
  rcases eq_or_lt_of_le hr.1 with h0 | h0
  · rw [← h0, zero_smul] at hy
    obtain rfl : y = x := logMap_eq_zero_iff.mp hy
    rw [transport_self, logMap_self, add_zero]
  have hL1 := hL x y p D hD hπ
  have hL2 := hL y x p D (bound_geodesic_symm hD) hπ
  rw [dist_comm y x] at hL2
  have hd : dist x y ^ 2 = r ^ 2 * ‖zx‖ ^ 2 := by
    rw [← norm_logMap, hy, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have ht : transport x y zx = -(r⁻¹ • logMap y x) := transport_eq_of_logMap hy h0.ne'
  have hzy : transport x y zx + logMap y x = (1 - r) • transport x y zx :=
    transport_add_logMap hy
  have e1 : ‖(1 - r) • transport x y zx - logMap y p‖ ^ 2 =
      (1 - r) ^ 2 * ‖zx‖ ^ 2 + 2 * (1 - r) * r⁻¹ * ⟪logMap y x, logMap y p⟫ + dist y p ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_transport,
      norm_logMap, real_inner_smul_left, ht, inner_neg_left, real_inner_smul_left]
    ring
  have e2 : ‖(1 - r) • transport x y zx‖ ^ 2 = (1 - r) ^ 2 * ‖zx‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_transport]
  have e3 : ‖zx - logMap x p‖ ^ 2 =
      ‖zx‖ ^ 2 - 2 * r⁻¹ * ⟪logMap x y, logMap x p⟫ + dist x p ^ 2 := by
    rw [norm_sub_sq_real, norm_logMap, hy, real_inner_smul_left, ← mul_assoc, mul_assoc 2,
      inv_mul_cancel₀ h0.ne', mul_one]
  rw [hzy, e1, e2, e3]
  have hr1 : 0 ≤ 1 - r := sub_nonneg.mpr hr.2
  have hri : 0 < r⁻¹ := inv_pos.mpr h0
  rw [hd] at hL1 hL2
  have c1' := mul_le_mul_of_nonneg_left hL1 hri.le
  have c2' := mul_le_mul_of_nonneg_left hL2 (mul_nonneg hr1 hri.le)
  have hrr : r⁻¹ * r = 1 := inv_mul_cancel₀ h0.ne'
  have k1 : r⁻¹ * (delta κ D * (r ^ 2 * ‖zx‖ ^ 2)) = delta κ D * r * ‖zx‖ ^ 2 := by
    calc r⁻¹ * (delta κ D * (r ^ 2 * ‖zx‖ ^ 2)) = (r⁻¹ * r) * (delta κ D * r * ‖zx‖ ^ 2) := by
          ring
      _ = delta κ D * r * ‖zx‖ ^ 2 := by rw [hrr, one_mul]
  have k2 : (1 - r) * r⁻¹ * (dist y p ^ 2 - dist x p ^ 2) =
      r⁻¹ * (dist y p ^ 2 - dist x p ^ 2) - (dist y p ^ 2 - dist x p ^ 2) := by
    calc (1 - r) * r⁻¹ * (dist y p ^ 2 - dist x p ^ 2) =
          r⁻¹ * (dist y p ^ 2 - dist x p ^ 2) - (r⁻¹ * r) * (dist y p ^ 2 - dist x p ^ 2) := by
          ring
      _ = _ := by rw [hrr, one_mul]
  nlinarith [k1, k2, c1', c2']

/-! ### Transported vectors -/

/-- For `0 ≤ r < 1`, the vector `u = (1 - r) • zx + ax` satisfies
`(1 - r) (‖u‖ ‖zx‖ - ⟪u, zx⟫) ≤ ‖ax‖² / 2`. -/
theorem mul_norm_mul_norm_sub_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (zx ax : E) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    (1 - r) * (‖(1 - r) • zx + ax‖ * ‖zx‖ - ⟪(1 - r) • zx + ax, zx⟫) ≤ ‖ax‖ ^ 2 / 2 := by
  obtain ⟨w, hw⟩ : ∃ w, w = (1 - r) • zx + ax := ⟨_, rfl⟩
  have hr1 : 0 < 1 - r := sub_pos.mpr hr.2
  have h1 : (1 - r) • zx = w - ax := by rw [hw]; abel
  have h2 : (1 - r) * ‖zx‖ = ‖w - ax‖ := by
    rw [← h1, norm_smul, Real.norm_eq_abs, abs_of_pos hr1]
  have h3 : (1 - r) * ⟪w, zx⟫ = ‖w‖ ^ 2 - ⟪w, ax⟫ := by
    rw [← real_inner_smul_right, h1, inner_sub_right, real_inner_self_eq_norm_sq]
  have h4 : ‖w - ax‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪w, ax⟫ + ‖ax‖ ^ 2 := norm_sub_sq_real w ax
  rw [← hw]
  have h5 : (1 - r) * (‖w‖ * ‖zx‖ - ⟪w, zx⟫) = ‖w‖ * ‖w - ax‖ - (‖w‖ ^ 2 - ⟪w, ax⟫) := by
    rw [← h2, ← h3]
    ring
  rw [h5]
  nlinarith [sq_nonneg (‖w‖ - ‖w - ax‖)]

/-- The common estimate of the two bounds for transported vectors: with
`E = transport y x (logMap y p) - logMap x p + ((ξ + δ) / 2) • logMap x y`, `u = (1 - r) • zx + ax`
and `‖E‖ ≤ ((ξ - δ) / 2) r ‖zx‖`,
`2 |⟪u, E⟫| ≤ (ξ - δ) r ⟪u, zx⟫ + ((ξ - δ) / 2) (r / (1 - r)) ‖ax‖²`. -/
theorem two_mul_abs_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (zx ax e : E) {r c : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (hc : 0 ≤ c)
    (he : ‖e‖ ≤ c / 2 * (r * ‖zx‖)) :
    2 * |⟪(1 - r) • zx + ax, e⟫| ≤
      c * r * ⟪(1 - r) • zx + ax, zx⟫ + c / 2 * (r / (1 - r)) * ‖ax‖ ^ 2 := by
  obtain ⟨w, hw⟩ : ∃ w, w = (1 - r) • zx + ax := ⟨_, rfl⟩
  have hr1 : 0 < 1 - r := sub_pos.mpr hr.2
  have key := mul_norm_mul_norm_sub_inner_le zx ax hr
  rw [← hw] at key ⊢
  have h1 : |⟪w, e⟫| ≤ ‖w‖ * ‖e‖ := abs_real_inner_le_norm w e
  have h2 : ‖w‖ * ‖e‖ ≤ ‖w‖ * (c / 2 * (r * ‖zx‖)) :=
    mul_le_mul_of_nonneg_left he (norm_nonneg w)
  -- `‖w‖ ‖zx‖ - ⟪w, zx⟫ ≤ ‖ax‖² / (2 (1 - r))`
  have h3 : ‖w‖ * ‖zx‖ - ⟪w, zx⟫ ≤ ‖ax‖ ^ 2 / 2 / (1 - r) := by
    rw [le_div_iff₀ hr1]
    linarith
  have h4 : c * r * (‖w‖ * ‖zx‖ - ⟪w, zx⟫) ≤ c * r * (‖ax‖ ^ 2 / 2 / (1 - r)) :=
    mul_le_mul_of_nonneg_left h3 (mul_nonneg hc hr.1)
  have h5 : c * r * (‖ax‖ ^ 2 / 2 / (1 - r)) = c / 2 * (r / (1 - r)) * ‖ax‖ ^ 2 := by
    field_simp
  nlinarith

section Inexact

variable {κmin κmax : ℝ} (x y p : M) (zx ax : T x) {r ξ D : ℝ}

/-- The inner product of `u = (1 - r) • zx + ax` with the transported logarithm. -/
theorem inner_transport_logMap_eq (hy : logMap x y = r • zx) (c : ℝ) (w : T x) :
    ⟪w, transport y x (logMap y p)⟫ = ⟪w, logMap x p⟫ - c * r * ⟪w, zx⟫ +
      ⟪w, transport y x (logMap y p) - logMap x p + c • logMap x y⟫ := by
  rw [hy, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  ring

/-- **Moving quadratics for transported vectors, upper bound.** Let `logMap x y = r • zx` with
`0 ≤ r < 1`, let `zy = transport x y zx + logMap y x` and `ay = transport x y ax`. If the upper
cosine inequality and the Hessian bound hold, `D` bounds the distances from `p` along the
geodesic from `x` to `y`, and `ξ ≥ ζ_D`, then
`‖zy + ay - logMap y p‖² + (ξ - 1) ‖zy + ay‖² ≤ ‖zx + ax - logMap x p‖² + (ξ - 1) ‖zx + ax‖² +
((ξ - δ_D)/2) (r/(1 - r)) ‖ax‖²`. -/
theorem moving_quadratics_inexact_le (hU : CosineUpper M κmin)
    (hH : HessianBound M κmin κmax) (hr : r ∈ Set.Ico (0 : ℝ) 1) (hy : logMap x y = r • zx)
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist p (geodesic x y t) ≤ D)
    (hπ : 0 < κmax → D * √κmax < Real.pi) (hξ : zeta κmin D ≤ ξ) :
    ‖transport x y zx + logMap y x + transport x y ax - logMap y p‖ ^ 2 +
        (ξ - 1) * ‖transport x y zx + logMap y x + transport x y ax‖ ^ 2 ≤
      ‖zx + ax - logMap x p‖ ^ 2 + (ξ - 1) * ‖zx + ax‖ ^ 2 +
        (ξ - delta κmax D) / 2 * (r / (1 - r)) * ‖ax‖ ^ 2 := by
  obtain ⟨w, hw⟩ : ∃ w, w = (1 - r) • zx + ax := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = transport y x (logMap y p) - logMap x p +
      ((ξ + delta κmax D) / 2) • logMap x y := ⟨_, rfl⟩
  have hE := hH.of_le x y p hD hπ hξ
  rw [← he] at hE
  have hd : dist x y = r * ‖zx‖ := by
    rw [← norm_logMap, hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
  rw [hd] at hE
  have hδ : delta κmax D ≤ ξ := (delta_le_zeta κmin κmax (bound_nonneg hD) hπ).trans hξ
  have hab := two_mul_abs_inner_le zx ax e hr (sub_nonneg.mpr hδ) hE
  rw [← hw] at hab
  -- the upper cosine inequality with the constant `ξ`
  have hc := hU.le_of_le x y p (bound_left hD)
  rw [hd, hy, real_inner_smul_left] at hc
  have hc' : 2 * (r * ⟪zx, logMap x p⟫) ≤ ξ * (r * ‖zx‖) ^ 2 + dist x p ^ 2 - dist y p ^ 2 := by
    nlinarith [sq_nonneg (r * ‖zx‖)]
  -- the quadratics
  rw [transport_add_logMap_add hy, ← hw, norm_transport_sub_logMap_sq, norm_transport,
    inner_transport_logMap_eq x y p zx hy ((ξ + delta κmax D) / 2) w, ← he]
  have hzw : zx + ax = w + r • zx := by rw [hw]; module
  have e1 : ‖zx + ax‖ ^ 2 = ‖w‖ ^ 2 + 2 * r * ⟪w, zx⟫ + (r * ‖zx‖) ^ 2 := by
    rw [hzw, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    ring
  have e2 : ‖zx + ax - logMap x p‖ ^ 2 =
      ‖zx + ax‖ ^ 2 - 2 * (⟪w, logMap x p⟫ + r * ⟪zx, logMap x p⟫) + dist x p ^ 2 := by
    rw [norm_sub_sq_real, norm_logMap, hzw, inner_add_left, real_inner_smul_left]
  rw [e2, e1]
  have habs := neg_abs_le ⟪w, e⟫
  nlinarith

/-- **Moving quadratics for transported vectors, lower bound.** In the same situation, with the
lower cosine inequality in place of the upper one,
`‖zx + ax - logMap x p‖² + (δ_D - 1) ‖zx + ax‖² - ((ξ - δ_D)/2) (r/(1 - r)) ‖ax‖² ≤
‖zy + ay - logMap y p‖² + (δ_D - 1) ‖zy + ay‖²`. -/
theorem moving_quadratics_inexact_ge (hL : CosineLower M κmax)
    (hH : HessianBound M κmin κmax) (hr : r ∈ Set.Ico (0 : ℝ) 1) (hy : logMap x y = r • zx)
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist p (geodesic x y t) ≤ D)
    (hπ : 0 < κmax → D * √κmax < Real.pi) (hξ : zeta κmin D ≤ ξ) :
    ‖zx + ax - logMap x p‖ ^ 2 + (delta κmax D - 1) * ‖zx + ax‖ ^ 2 -
        (ξ - delta κmax D) / 2 * (r / (1 - r)) * ‖ax‖ ^ 2 ≤
      ‖transport x y zx + logMap y x + transport x y ax - logMap y p‖ ^ 2 +
        (delta κmax D - 1) * ‖transport x y zx + logMap y x + transport x y ax‖ ^ 2 := by
  obtain ⟨w, hw⟩ : ∃ w, w = (1 - r) • zx + ax := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = transport y x (logMap y p) - logMap x p +
      ((ξ + delta κmax D) / 2) • logMap x y := ⟨_, rfl⟩
  have hE := hH.of_le x y p hD hπ hξ
  rw [← he] at hE
  have hd : dist x y = r * ‖zx‖ := by
    rw [← norm_logMap, hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
  rw [hd] at hE
  have hδ : delta κmax D ≤ ξ := (delta_le_zeta κmin κmax (bound_nonneg hD) hπ).trans hξ
  have hab := two_mul_abs_inner_le zx ax e hr (sub_nonneg.mpr hδ) hE
  rw [← hw] at hab
  have hc := hL x y p D hD hπ
  rw [hd, hy, real_inner_smul_left] at hc
  rw [transport_add_logMap_add hy, ← hw, norm_transport_sub_logMap_sq, norm_transport,
    inner_transport_logMap_eq x y p zx hy ((ξ + delta κmax D) / 2) w, ← he]
  have hzw : zx + ax = w + r • zx := by rw [hw]; module
  have e1 : ‖zx + ax‖ ^ 2 = ‖w‖ ^ 2 + 2 * r * ⟪w, zx⟫ + (r * ‖zx‖) ^ 2 := by
    rw [hzw, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    ring
  have e2 : ‖zx + ax - logMap x p‖ ^ 2 =
      ‖zx + ax‖ ^ 2 - 2 * (⟪w, logMap x p⟫ + r * ⟪zx, logMap x p⟫) + dist x p ^ 2 := by
    rw [norm_sub_sq_real, norm_logMap, hzw, inner_add_left, real_inner_smul_left]
  rw [e2, e1]
  have habs := le_abs_self ⟪w, e⟫
  nlinarith

end Inexact

end Lemmata.Riemannian
