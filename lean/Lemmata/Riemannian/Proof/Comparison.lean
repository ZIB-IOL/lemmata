module

public import Lemmata.Riemannian.Defs.Comparison
public import Lemmata.Riemannian.Proof.Constants
public import Lemmata.Riemannian.Proof.Geodesics

@[expose] public section

/-!
# Consequences of the comparison inequalities

* For an upper curvature bound `κ ≤ 0` the lower cosine inequality needs no bound on the
  distances, the squared distance to a point is strongly convex along geodesics, balls are
  geodesically convex, and the logarithm at a point does not increase distances.
* The two cosine inequalities at the two ends of a geodesic add up to bounds on the change of the
  gradient of the squared distance along the geodesic ("moving hyperplanes").
* The Hessian bound gives a Lipschitz bound for the transported logarithm.
-/

namespace Lemmata.Riemannian

open scoped RealInnerProductSpace

universe u v

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- The distance from `p` to a point of the geodesic from `x` to `y`. -/
theorem dist_geodesic_le_add (x y p : M) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist p (geodesic x y t) ≤ dist p x + dist x y := by
  have h1 := dist_triangle p x (geodesic x y t)
  rw [dist_left_geodesic x y ht] at h1
  nlinarith [mul_le_mul_of_nonneg_right ht.2 (dist_nonneg (x := x) (y := y))]

/-- The distance from `p` to a point of the geodesic from `x` to `y`, through the end `y`. -/
theorem dist_geodesic_le_add_right (x y p : M) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist p (geodesic x y t) ≤ dist p y + dist x y := by
  have h1 := dist_triangle p y (geodesic x y t)
  rw [dist_comm y, dist_geodesic_right x y ht] at h1
  nlinarith [mul_le_mul_of_nonneg_right ht.1 (dist_nonneg (x := x) (y := y))]

/-- A bound for the distances from `p` along the geodesic from `x` to `y` is one for the reversed
geodesic. -/
theorem bound_geodesic_symm {x y p : M} {D : ℝ}
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist p (geodesic x y t) ≤ D) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, dist p (geodesic y x t) ≤ D := fun t ht => by
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have h := geodesic_symm x y ht'
  rw [sub_sub_cancel] at h
  rw [h]
  exact hD _ ht'

theorem bound_nonneg {x y p : M} {D : ℝ}
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist p (geodesic x y t) ≤ D) : 0 ≤ D :=
  dist_nonneg.trans (hD 0 ⟨le_rfl, zero_le_one⟩)

theorem bound_left {x y p : M} {D : ℝ}
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist p (geodesic x y t) ≤ D) : dist x p ≤ D := by
  have h := hD 0 ⟨le_rfl, zero_le_one⟩
  rwa [geodesic_zero, dist_comm] at h

theorem bound_right {x y p : M} {D : ℝ}
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist p (geodesic x y t) ≤ D) : dist y p ≤ D := by
  have h := hD 1 ⟨zero_le_one, le_rfl⟩
  rwa [geodesic_one, dist_comm] at h

/-- **Intermediate distances along a geodesic.** If `d(x, p) ≤ ρ ≤ d(y, p)`, some point of the
geodesic from `x` to `y` has distance exactly `ρ` from `p`. -/
theorem exists_dist_geodesic_eq (x y p : M) {ρ : ℝ} (h0 : dist x p ≤ ρ) (h1 : ρ ≤ dist y p) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, dist (geodesic x y s) p = ρ := by
  have hc : ContinuousOn (fun s : ℝ => dist (geodesic x y s) p) (Set.Icc (0 : ℝ) 1) :=
    (continuous_id.dist continuous_const).comp_continuousOn (continuousOn_geodesic x y)
  have h := intermediate_value_Icc zero_le_one hc
  simp only [geodesic_zero, geodesic_one] at h
  obtain ⟨s, hs, hsρ⟩ := h ⟨h0, h1⟩
  exact ⟨s, hs, hsρ⟩

/-! ### The upper cosine inequality with a common constant -/

/-- The upper cosine inequality with the constant of any bound for `d(x, p)`. -/
theorem CosineUpper.le_of_le {κ : ℝ} (hU : CosineUpper M κ) (x y p : M) {D : ℝ}
    (hD : dist x p ≤ D) :
    2 * ⟪logMap x y, logMap x p⟫ ≤ zeta κ D * dist x y ^ 2 + dist x p ^ 2 - dist y p ^ 2 := by
  have h := hU x y p
  have hz := zeta_mono κ dist_nonneg hD
  nlinarith [sq_nonneg (dist x y)]

/-! ### Nonpositive curvature -/

/-- **The lower cosine inequality for `κ ≤ 0`.** No bound on the distances is needed. -/
theorem CosineLower.of_nonpos {κ : ℝ} (hL : CosineLower M κ) (hκ : κ ≤ 0) (x y p : M) :
    dist x y ^ 2 + dist x p ^ 2 - dist y p ^ 2 ≤ 2 * ⟪logMap x y, logMap x p⟫ := by
  have h := hL x y p (dist p x + dist x y) (fun t ht => dist_geodesic_le_add x y p ht)
    (fun h => absurd h (not_lt.mpr hκ))
  rwa [delta_of_nonpos hκ, one_mul] at h

/-- **Strong convexity of the squared distance along geodesics**, for `κ ≤ 0`:
`d(p, γ(t))² ≤ (1 - t) d(p, x)² + t d(p, y)² - t (1 - t) d(x, y)²`. -/
theorem CosineLower.sq_dist_geodesic_le {κ : ℝ} (hL : CosineLower M κ) (hκ : κ ≤ 0)
    (x y p : M) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist p (geodesic x y t) ^ 2 ≤
      (1 - t) * dist p x ^ 2 + t * dist p y ^ 2 - t * (1 - t) * dist x y ^ 2 := by
  obtain ⟨z, hz⟩ : ∃ z, z = geodesic x y t := ⟨_, rfl⟩
  have h1 := hL.of_nonpos hκ z x p
  have h2 := hL.of_nonpos hκ z y p
  have hzx : dist z x = t * dist x y := by rw [hz, dist_comm, dist_left_geodesic x y ht]
  have hzy : dist z y = (1 - t) * dist x y := by rw [hz, dist_geodesic_right x y ht]
  have h0 : (1 - t) * ⟪logMap z x, logMap z p⟫ + t * ⟪logMap z y, logMap z p⟫ = 0 := by
    have h := smul_logMap_geodesic_add x y ht
    rw [← hz] at h
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, add_comm, h,
      inner_zero_left]
  rw [← hz, dist_comm p z, dist_comm p x, dist_comm p y]
  rw [hzx] at h1
  rw [hzy] at h2
  nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht.2), mul_le_mul_of_nonneg_left h2 ht.1]

/-- For `κ ≤ 0`, the distance to a point along a geodesic is at most its larger value at the
ends. -/
theorem CosineLower.dist_geodesic_le_max {κ : ℝ} (hL : CosineLower M κ) (hκ : κ ≤ 0)
    (x y p : M) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist p (geodesic x y t) ≤ max (dist p x) (dist p y) := by
  have h := hL.sq_dist_geodesic_le hκ x y p ht
  have hm : 0 ≤ max (dist p x) (dist p y) := le_max_of_le_left dist_nonneg
  have h1 : dist p x ^ 2 ≤ max (dist p x) (dist p y) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (le_max_left _ _) 2
  have h2 : dist p y ^ 2 ≤ max (dist p x) (dist p y) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (le_max_right _ _) 2
  have h3 : dist p (geodesic x y t) ^ 2 ≤ max (dist p x) (dist p y) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left h2 ht.1,
      mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg (dist x y))]
  exact (pow_le_pow_iff_left₀ dist_nonneg hm two_ne_zero).mp h3

/-- **The logarithm does not increase distances**, for `κ ≤ 0`. -/
theorem CosineLower.norm_logMap_sub_le {κ : ℝ} (hL : CosineLower M κ) (hκ : κ ≤ 0)
    (z x y : M) : ‖logMap z x - logMap z y‖ ≤ dist x y := by
  have h := hL.of_nonpos hκ z x y
  have h1 : ‖logMap z x - logMap z y‖ ^ 2 ≤ dist x y ^ 2 := by
    rw [norm_logMap_sub_sq]
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) dist_nonneg two_ne_zero).mp h1

/-- **The quadrilateral inequality**, for `κ ≤ 0`: the squares of the two diagonals of a
quadrilateral add up to at most the squares of its four sides. -/
theorem CosineLower.quadrilateral {κ : ℝ} (hL : CosineLower M κ) (hκ : κ ≤ 0) (a b c d : M) :
    dist a c ^ 2 + dist b d ^ 2 ≤
      dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
  have hh : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨m, hm⟩ : ∃ m, m = geodesic b d (1 / 2) := ⟨_, rfl⟩
  have h1 := hL.sq_dist_geodesic_le hκ b d a hh
  have h2 := hL.sq_dist_geodesic_le hκ b d c hh
  rw [← hm] at h1 h2
  have h3 := dist_triangle a m c
  have h4 : dist a c ^ 2 ≤ (dist a m + dist m c) ^ 2 := pow_le_pow_left₀ dist_nonneg h3 2
  rw [dist_comm m c] at h4
  rw [dist_comm c b] at h2
  rw [dist_comm d a]
  nlinarith [sq_nonneg (dist a m - dist c m)]

/-! ### Moving hyperplanes -/

/-- **Moving hyperplanes, lower bound.** The lower cosine inequalities at the two ends of the
geodesic from `x` to `y` add up to
`δ_D d(x,y)² ≤ ⟪logMap x y, logMap x p⟫ + ⟪logMap y x, logMap y p⟫`. -/
theorem CosineLower.moving_hyperplanes {κ : ℝ} (hL : CosineLower M κ) (x y p : M) {D : ℝ}
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist p (geodesic x y t) ≤ D)
    (hπ : 0 < κ → D * √κ < Real.pi) :
    delta κ D * dist x y ^ 2 ≤
      ⟪logMap x y, logMap x p⟫ + ⟪logMap y x, logMap y p⟫ := by
  have h1 := hL x y p D hD hπ
  have h2 := hL y x p D (bound_geodesic_symm hD) hπ
  rw [dist_comm y x] at h2
  linarith

/-- **Moving hyperplanes, upper bound.** The upper cosine inequalities at the two ends of the
geodesic from `x` to `y` add up to
`⟪logMap x y, logMap x p⟫ + ⟪logMap y x, logMap y p⟫ ≤ ζ_D d(x,y)²`
for every `D` that bounds `d(x, p)` and `d(y, p)`. -/
theorem CosineUpper.moving_hyperplanes {κ : ℝ} (hU : CosineUpper M κ) (x y p : M) {D : ℝ}
    (hx : dist x p ≤ D) (hy : dist y p ≤ D) :
    ⟪logMap x y, logMap x p⟫ + ⟪logMap y x, logMap y p⟫ ≤ zeta κ D * dist x y ^ 2 := by
  have h1 := hU.le_of_le x y p hx
  have h2 := hU.le_of_le y x p hy
  rw [dist_comm y x] at h2
  linarith

/-! ### The Hessian bound -/

/-- The Hessian bound with a constant `ξ ≥ ζ_D` in place of `ζ_D`. -/
theorem HessianBound.of_le {κmin κmax : ℝ} (hH : HessianBound M κmin κmax) (x y p : M)
    {D ξ : ℝ} (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist p (geodesic x y t) ≤ D)
    (hπ : 0 < κmax → D * √κmax < Real.pi) (hξ : zeta κmin D ≤ ξ) :
    ‖transport y x (logMap y p) - logMap x p + ((ξ + delta κmax D) / 2) • logMap x y‖ ≤
      (ξ - delta κmax D) / 2 * dist x y := by
  have h := hH x y p D hD hπ
  have h1 : transport y x (logMap y p) - logMap x p + ((ξ + delta κmax D) / 2) • logMap x y =
      (transport y x (logMap y p) - logMap x p +
        ((zeta κmin D + delta κmax D) / 2) • logMap x y) +
          ((ξ - zeta κmin D) / 2) • logMap x y := by
    module
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), norm_logMap]
  nlinarith

/-- **The transported logarithm is Lipschitz**, for `κmax ≤ 0`:
`‖transport y x (logMap y p) - logMap x p‖ ≤ ζ_D d(x, y)`. -/
theorem HessianBound.norm_transport_logMap_sub_le {κmin κmax : ℝ}
    (hH : HessianBound M κmin κmax) (hκ : κmax ≤ 0) (x y p : M) {D : ℝ}
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist p (geodesic x y t) ≤ D) :
    ‖transport y x (logMap y p) - logMap x p‖ ≤ zeta κmin D * dist x y := by
  have h := hH x y p D hD (fun h => absurd h (not_lt.mpr hκ))
  rw [delta_of_nonpos hκ] at h
  have hz := one_le_zeta κmin (bound_nonneg hD)
  have h1 : transport y x (logMap y p) - logMap x p =
      (transport y x (logMap y p) - logMap x p + ((zeta κmin D + 1) / 2) • logMap x y) -
        ((zeta κmin D + 1) / 2) • logMap x y := by
    module
  rw [h1]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), norm_logMap]
  nlinarith

/-- **The transported logarithm is Lipschitz**, for any curvature bounds, with the constant
`max ζ_D (-δ_D)`. If `δ_D ≥ -ζ_D`, in particular if `δ_D ≥ 0`, the constant is `ζ_D`. -/
theorem HessianBound.norm_transport_logMap_sub_le_max {κmin κmax : ℝ}
    (hH : HessianBound M κmin κmax) (x y p : M) {D : ℝ}
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist p (geodesic x y t) ≤ D)
    (hπ : 0 < κmax → D * √κmax < Real.pi) :
    ‖transport y x (logMap y p) - logMap x p‖ ≤
      max (zeta κmin D) (-delta κmax D) * dist x y := by
  have h := hH x y p D hD hπ
  have h1 : transport y x (logMap y p) - logMap x p =
      (transport y x (logMap y p) - logMap x p +
        ((zeta κmin D + delta κmax D) / 2) • logMap x y) -
          ((zeta κmin D + delta κmax D) / 2) • logMap x y := by
    module
  rw [h1]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, norm_logMap]
  have h2 : (zeta κmin D - delta κmax D) / 2 + |(zeta κmin D + delta κmax D) / 2| ≤
      max (zeta κmin D) (-delta κmax D) := by
    rcases abs_cases ((zeta κmin D + delta κmax D) / 2) with ⟨he, _⟩ | ⟨he, _⟩
    · rw [he]
      exact le_max_of_le_left (by linarith)
    · rw [he]
      exact le_max_of_le_right (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right h2 (dist_nonneg (x := x) (y := y))]

/-! ### Weaker curvature bounds -/

/-- The condition on `D` for a larger upper curvature bound implies the one for a smaller
bound. -/
theorem mul_sqrt_lt_pi_of_le {κ κ' D : ℝ} (hκ : κ ≤ κ') (hD : 0 ≤ D)
    (hπ : 0 < κ' → D * √κ' < Real.pi) : 0 < κ → D * √κ < Real.pi := fun h =>
  (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hκ) hD).trans_lt (hπ (lt_of_lt_of_le h hκ))

/-- The upper cosine inequality for a lower curvature bound holds for every smaller bound. -/
theorem CosineUpper.mono {κ κ' : ℝ} (hU : CosineUpper M κ) (hκ : κ' ≤ κ) :
    CosineUpper M κ' := fun x y p => by
  have h := hU x y p
  have hz := zeta_anti_curvature hκ (dist_nonneg (x := x) (y := p))
  nlinarith [sq_nonneg (dist x y)]

/-- The lower cosine inequality for an upper curvature bound holds for every larger bound. -/
theorem CosineLower.mono {κ κ' : ℝ} (hL : CosineLower M κ) (hκ : κ ≤ κ') :
    CosineLower M κ' := fun x y p D hD hπ => by
  have hD0 := bound_nonneg hD
  have h := hL x y p D hD (mul_sqrt_lt_pi_of_le hκ hD0 hπ)
  have hd := delta_anti_curvature hκ hD0 hπ
  nlinarith [sq_nonneg (dist x y)]

/-- The Hessian bound with any constants `β ≤ δ_D` and `ξ ≥ ζ_D` in place of `δ_D` and `ζ_D`. -/
theorem HessianBound.of_le_of_le {κmin κmax : ℝ} (hH : HessianBound M κmin κmax) (x y p : M)
    {D ξ β : ℝ} (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist p (geodesic x y t) ≤ D)
    (hπ : 0 < κmax → D * √κmax < Real.pi) (hξ : zeta κmin D ≤ ξ) (hβ : β ≤ delta κmax D) :
    ‖transport y x (logMap y p) - logMap x p + ((ξ + β) / 2) • logMap x y‖ ≤
      (ξ - β) / 2 * dist x y := by
  have h := hH x y p D hD hπ
  have h1 : transport y x (logMap y p) - logMap x p + ((ξ + β) / 2) • logMap x y =
      (transport y x (logMap y p) - logMap x p +
        ((zeta κmin D + delta κmax D) / 2) • logMap x y) +
          ((ξ - zeta κmin D - (delta κmax D - β)) / 2) • logMap x y := by
    module
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, norm_logMap]
  have h2 : |(ξ - zeta κmin D - (delta κmax D - β)) / 2| ≤
      (ξ - zeta κmin D + (delta κmax D - β)) / 2 := by
    rw [abs_le]
    constructor <;> linarith
  nlinarith [mul_le_mul_of_nonneg_right h2 (dist_nonneg (x := x) (y := y))]

/-- The Hessian bound for curvature in an interval holds for every larger interval. -/
theorem HessianBound.mono {κmin κmax κmin' κmax' : ℝ} (hH : HessianBound M κmin κmax)
    (hmin : κmin' ≤ κmin) (hmax : κmax ≤ κmax') : HessianBound M κmin' κmax' :=
  fun x y p D hD hπ => by
    have hD0 := bound_nonneg hD
    exact hH.of_le_of_le x y p hD (mul_sqrt_lt_pi_of_le hmax hD0 hπ)
      (zeta_anti_curvature hmin hD0) (delta_anti_curvature hmax hD0 hπ)

/-- Curvature bounds for an interval hold for every larger interval. -/
theorem CurvatureBounds.mono {κmin κmax κmin' κmax' : ℝ} (h : CurvatureBounds M κmin κmax)
    (hmin : κmin' ≤ κmin) (hmax : κmax ≤ κmax') : CurvatureBounds M κmin' κmax' :=
  ⟨h.1.mono hmin, h.2.1.mono hmax, h.2.2.mono hmin hmax⟩

end Lemmata.Riemannian
