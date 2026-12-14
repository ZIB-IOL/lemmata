module

public import Lemmata.ConstantCurvature.Defs.Scaled
public import Lemmata.ConstantCurvature.Proof.Comparison

@[expose] public section

/-!
# Scaling and the comparison inequalities

If `M` satisfies the comparison inequalities for the curvature bounds `κmin` and `κmax`, then the
space with the distances multiplied by `s` satisfies them for `κmin / s²` and `κmax / s²`.
-/

namespace Lemmata.ConstantCurvature

open scoped RealInnerProductSpace
open Lemmata.Riemannian

universe u v

theorem sqrt_div_sq {s : ℝ} (hs : 0 < s) (κ : ℝ) : √(κ / s ^ 2) = √κ / s := by
  rw [Real.sqrt_div' _ (sq_nonneg s), Real.sqrt_sq hs.le]

/-- The constant `ζ` of the scaled space. -/
theorem zeta_div_sq {s : ℝ} (hs : 0 < s) (κ r : ℝ) : zeta (κ / s ^ 2) r = zeta κ (r / s) := by
  have h2 : (0 : ℝ) < s ^ 2 := by positivity
  rw [zeta_eq, zeta_eq]
  by_cases hκ : κ < 0
  · have h1 : κ / s ^ 2 < 0 := div_neg_of_neg_of_pos hκ h2
    rw [ite_eq_left h1, ite_eq_left hκ, ← neg_div, sqrt_div_sq hs]
    congr 1
    field_simp
  · have h1 : ¬κ / s ^ 2 < 0 := by
      rw [not_lt] at hκ ⊢
      positivity
    rw [ite_eq_right h1, ite_eq_right hκ]

/-- The constant `δ` of the scaled space. -/
theorem delta_div_sq {s : ℝ} (hs : 0 < s) (κ r : ℝ) :
    delta (κ / s ^ 2) r = delta κ (r / s) := by
  have h2 : (0 : ℝ) < s ^ 2 := by positivity
  rw [delta_eq, delta_eq]
  by_cases hκ : 0 < κ
  · have h1 : 0 < κ / s ^ 2 := div_pos hκ h2
    rw [ite_eq_left h1, ite_eq_left hκ, sqrt_div_sq hs]
    congr 1
    field_simp
  · have h1 : ¬0 < κ / s ^ 2 := by
      rw [not_lt] at hκ ⊢
      exact div_nonpos_of_nonpos_of_nonneg hκ h2.le
    rw [ite_eq_right h1, ite_eq_right hκ]

namespace Scaled

variable {s : ℝ} [hs : Fact (0 < s)] {M : Type u} [MetricSpace M] {T : M → Type v}
  [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- The hypotheses on the bound `D` in the scaled space give those in `M` for `D / s`. -/
theorem bound_point {x y p : Scaled s M} {D : ℝ}
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist p (geodesic x y t) ≤ D) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, dist p.point (geodesic x.point y.point t) ≤ D / s := by
  intro t ht
  have h := hD t ht
  rw [dist_eq, geodesic_point] at h
  rw [le_div_iff₀ hs.out]
  linarith

omit [MetricSpace M] in
theorem pi_point {κ D : ℝ} (hπ : 0 < κ / s ^ 2 → D * √(κ / s ^ 2) < Real.pi) :
    0 < κ → D / s * √κ < Real.pi := by
  intro hκ
  have h := hπ (div_pos hκ (by have := hs.out; positivity))
  rw [sqrt_div_sq hs.out] at h
  calc D / s * √κ = D * (√κ / s) := by ring
    _ < Real.pi := h

/-- **Scaling the upper cosine inequality.** -/
theorem cosineUpper {κ : ℝ} (h : CosineUpper M κ) : CosineUpper (Scaled s M) (κ / s ^ 2) := by
  intro x y p
  have h1 := h x.point y.point p.point
  have hs0 := hs.out
  rw [logMap_eq, logMap_eq, real_inner_smul_left, real_inner_smul_right, dist_eq, dist_eq,
    dist_eq, zeta_div_sq hs0, mul_div_cancel_left₀ _ hs0.ne']
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg s)]

/-- **Scaling the lower cosine inequality.** -/
theorem cosineLower {κ : ℝ} (h : CosineLower M κ) : CosineLower (Scaled s M) (κ / s ^ 2) := by
  intro x y p D hD hπ
  have h1 := h x.point y.point p.point (D / s) (bound_point hD) (pi_point hπ)
  have hs0 := hs.out
  rw [logMap_eq, logMap_eq, real_inner_smul_left, real_inner_smul_right, dist_eq, dist_eq,
    dist_eq, delta_div_sq hs0]
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg s)]

/-- **Scaling the Hessian bound.** -/
theorem hessianBound {κmin κmax : ℝ} (h : HessianBound M κmin κmax) :
    HessianBound (Scaled s M) (κmin / s ^ 2) (κmax / s ^ 2) := by
  intro x y p D hD hπ
  have h1 := h x.point y.point p.point (D / s) (bound_point hD) (pi_point hπ)
  have hs0 := hs.out
  rw [logMap_eq, logMap_eq, logMap_eq, transport_eq, map_smul, dist_eq, zeta_div_sq hs0,
    delta_div_sq hs0, smul_comm _ s, ← smul_sub, ← smul_add, norm_smul,
    Real.norm_of_nonneg hs0.le]
  calc s * ‖transport y.point x.point (logMap y.point p.point) - logMap x.point p.point +
        ((zeta κmin (D / s) + delta κmax (D / s)) / 2) • logMap x.point y.point‖
      ≤ s * ((zeta κmin (D / s) - delta κmax (D / s)) / 2 * dist x.point y.point) :=
        mul_le_mul_of_nonneg_left h1 hs0.le
    _ = (zeta κmin (D / s) - delta κmax (D / s)) / 2 * (s * dist x.point y.point) := by ring

/-- **Scaling the curvature bounds**: distances multiplied by `s`, curvature divided by `s²`. -/
theorem curvatureBounds {κmin κmax : ℝ} (h : CurvatureBounds M κmin κmax) :
    CurvatureBounds (Scaled s M) (κmin / s ^ 2) (κmax / s ^ 2) :=
  ⟨cosineUpper h.1, cosineLower h.2.1, hessianBound h.2.2⟩

end Scaled

/-! ### Hyperbolic spaces of every negative curvature -/

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The hyperbolic space of curvature `-1 / s²`** satisfies the comparison inequalities for all
curvature bounds `κmin ≤ -1 / s² ≤ κmax`. -/
theorem hyperbolic_scaled {s : ℝ} [hs : Fact (0 < s)] {κmin κmax : ℝ}
    (hmin : κmin ≤ -(1 / s ^ 2)) (hmax : -(1 / s ^ 2) ≤ κmax) :
    CurvatureBounds (Scaled s (Hyperbolic V)) κmin κmax := by
  have h : CurvatureBounds (Scaled s (Hyperbolic V)) (-1 / s ^ 2) (-1 / s ^ 2) :=
    Scaled.curvatureBounds ⟨Hyperbolic.cosineUpper, Hyperbolic.cosineLower,
      Hyperbolic.hessianBound⟩
  rw [neg_div] at h
  exact (curvatureBounds_mono _ _ _ _ hmin hmax).2.2.2 h

/-- **For every `κ ≤ 0` there is a geodesic space with an exponential map**, with the tangent
space `V` at every point, that satisfies the comparison inequalities for the curvature bounds
`κ` and `κ`. -/
theorem exists_space {κ : ℝ} (hκ : κ ≤ 0) :
    ∃ (M : Type u) (_ : MetricSpace M) (_ : GeodesicSpace M (fun _ => V))
      (_ : HasExpMap M (fun _ => V)), CurvatureBounds M κ κ := by
  rcases hκ.lt_or_eq with h | h
  · have hs : 0 < √(-κ) := Real.sqrt_pos.mpr (neg_pos.mpr h)
    have hfact : Fact (0 < (√(-κ))⁻¹) := ⟨inv_pos.mpr hs⟩
    have hk : -(1 / (√(-κ))⁻¹ ^ 2) = κ := by
      rw [inv_pow, one_div, inv_inv, Real.sq_sqrt (neg_pos.mpr h).le, neg_neg]
    exact ⟨Scaled (√(-κ))⁻¹ (Hyperbolic V), inferInstance, inferInstance, inferInstance,
      hyperbolic_scaled hk.ge hk.le⟩
  · rw [h]
    exact ⟨V, inferInstance, inferInstance, inferInstance, euclidean_curvatureBounds⟩

end Lemmata.ConstantCurvature
