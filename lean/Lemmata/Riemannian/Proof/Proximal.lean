module

public import Lemmata.Riemannian.Proof.Functions

@[expose] public section

/-!
# Proximal points and projections

* A proximal point of `z` is at most as far from `z` as any minimizer of the function.
* A point `p` at which `η⁻¹ • logMap p z` is a subgradient is a proximal point of `z`.
* The projection `p` of a point `x` onto a geodesically convex set makes an obtuse angle with
  the set: `⟪logMap p x, logMap p y⟫ ≤ 0`. For an upper curvature bound `κ ≤ 0` this gives
  `d(p, y)² + d(p, x)² ≤ d(x, y)²`, so the projection is unique and does not increase the
  distance to the points of the set.
-/

namespace Lemmata.Riemannian

open scoped RealInnerProductSpace

universe u v

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-! ### Proximal points -/

/-- **A proximal point is not farther than a minimizer.** If `p` is a proximal point of `z` and
`f(zs) ≤ f(p)` for a point `zs` of the set, then `d(p, z) ≤ d(zs, z)`. -/
theorem IsProximalPoint.dist_le {X : Set M} {f : M → ℝ} {η : ℝ} {z p : M} (hη : 0 < η)
    (hp : IsProximalPoint X f η z p) {zs : M} (hzs : zs ∈ X) (hmin : f zs ≤ f p) :
    dist p z ≤ dist zs z := by
  have h := hp.2 zs hzs
  have h1 : dist p z ^ 2 / (2 * η) ≤ dist zs z ^ 2 / (2 * η) := by linarith
  have h2 : dist p z ^ 2 ≤ dist zs z ^ 2 := by
    rwa [div_le_div_iff_of_pos_right (by positivity)] at h1
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).mp h2

/-- The value of the proximal problem at a proximal point is at most its value at any point of
the set. -/
theorem IsProximalPoint.le {X : Set M} {f : M → ℝ} {η : ℝ} {z p : M}
    (hp : IsProximalPoint X f η z p) {y : M} (hy : y ∈ X) :
    f p + dist p z ^ 2 / (2 * η) ≤ f y + dist y z ^ 2 / (2 * η) := hp.2 y hy

/-- **The optimality condition gives a proximal point.** Let the lower cosine inequality hold,
and let `η⁻¹ • logMap p z` be a subgradient of `f` at `p ∈ X`. If `D` bounds the distances from
`z` along the geodesics from `p` to the points of `X` and `δ_D ≥ 0`, then
`f(p) + d(p, z)²/(2η) + (δ_D/(2η)) d(p, y)² ≤ f(y) + d(y, z)²/(2η)` for all `y ∈ X`. -/
theorem CosineLower.prox_add_le {κ : ℝ} (hL : CosineLower M κ) {X : Set M} {f : M → ℝ} {η : ℝ}
    {z p : M} (hη : 0 < η) (hsub : IsSubgradientOn X f 0 p (η⁻¹ • logMap p z)) {y : M}
    (hy : y ∈ X) {D : ℝ} (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist z (geodesic p y t) ≤ D)
    (hπ : 0 < κ → D * √κ < Real.pi) :
    f p + dist p z ^ 2 / (2 * η) + delta κ D / (2 * η) * dist p y ^ 2 ≤
      f y + dist y z ^ 2 / (2 * η) := by
  have h1 := hsub y hy
  have h2 := hL p y z D hD hπ
  rw [real_inner_smul_left, real_inner_comm] at h1
  have h3 : η⁻¹ * (delta κ D * dist p y ^ 2 + dist p z ^ 2 - dist y z ^ 2) ≤
      η⁻¹ * (2 * ⟪logMap p y, logMap p z⟫) :=
    mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hη).le
  have e1 : dist p z ^ 2 / (2 * η) = η⁻¹ * dist p z ^ 2 / 2 := by
    field_simp
  have e2 : dist y z ^ 2 / (2 * η) = η⁻¹ * dist y z ^ 2 / 2 := by
    field_simp
  have e3 : delta κ D / (2 * η) * dist p y ^ 2 = η⁻¹ * (delta κ D * dist p y ^ 2) / 2 := by
    field_simp
  rw [e1, e2, e3]
  linarith

theorem CosineLower.isProximalPoint_of_isSubgradientOn {κ : ℝ} (hL : CosineLower M κ)
    {X : Set M} {f : M → ℝ} {η : ℝ} {z p : M} (hη : 0 < η) (hp : p ∈ X)
    (hsub : IsSubgradientOn X f 0 p (η⁻¹ • logMap p z)) {D : ℝ}
    (hD : ∀ y ∈ X, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist z (geodesic p y t) ≤ D)
    (hπ : 0 < κ → D * √κ < Real.pi) (hδ : 0 ≤ delta κ D) : IsProximalPoint X f η z p :=
  ⟨hp, fun y hy => by
    have h := hL.prox_add_le hη hsub hy (hD y hy) hπ
    have h0 : 0 ≤ delta κ D / (2 * η) * dist p y ^ 2 :=
      mul_nonneg (div_nonneg hδ (by positivity)) (sq_nonneg _)
    linarith⟩

/-- For an upper curvature bound `κ ≤ 0`, a point `p` at which `η⁻¹ • logMap p z` is a
subgradient is a proximal point of `z`, and the proximal problem grows quadratically around
it. -/
theorem CosineLower.prox_add_le_of_nonpos {κ : ℝ} (hL : CosineLower M κ) (hκ : κ ≤ 0)
    {X : Set M} {f : M → ℝ} {η : ℝ} {z p : M} (hη : 0 < η)
    (hsub : IsSubgradientOn X f 0 p (η⁻¹ • logMap p z)) {y : M} (hy : y ∈ X) :
    f p + dist p z ^ 2 / (2 * η) + dist p y ^ 2 / (2 * η) ≤ f y + dist y z ^ 2 / (2 * η) := by
  have h := hL.prox_add_le hη hsub hy (D := max (dist z p) (dist z y))
    (fun t ht => hL.dist_geodesic_le_max hκ p y z ht) (fun h => absurd h (not_lt.mpr hκ))
  rw [delta_of_nonpos hκ] at h
  have e : (1 : ℝ) / (2 * η) * dist p y ^ 2 = dist p y ^ 2 / (2 * η) := by ring
  rwa [e] at h

/-- **The optimality condition of the proximal problem.** Under the upper cosine inequality,
let `f` be strongly geodesically convex with modulus `μ` on the geodesically convex set `X`.
If `p` is a proximal point of `z`, then `η⁻¹ • logMap p z` is a subgradient of `f` at `p` with
modulus `μ`. -/
theorem CosineUpper.isSubgradientOn_of_isProximalPoint {κ : ℝ} (hU : CosineUpper M κ)
    {X : Set M} (hX : GConvexSet X) {f : M → ℝ} {μ : ℝ}
    (hf : StronglyGeodesicallyConvexOn X f μ) {η : ℝ} (hη : 0 < η) {z p : M}
    (hp : IsProximalPoint X f η z p) : IsSubgradientOn X f μ p (η⁻¹ • logMap p z) := by
  intro y hy
  rw [real_inner_smul_left]
  have key : 0 ≤ f y - f p - η⁻¹ * ⟪logMap p z, logMap p y⟫ - μ / 2 * dist p y ^ 2 :=
    nonneg_of_forall_add_mul_nonneg
      (K := zeta κ (dist p z) * dist p y ^ 2 / (2 * η) + μ / 2 * dist p y ^ 2) fun t ht => by
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      have h1 := hp.2 _ (hX p hp.1 y hy t ht')
      have h2 := hf p hp.1 y hy t ht'
      have h3 := hU p (geodesic p y t) z
      rw [logMap_geodesic p y ht', real_inner_smul_left, dist_left_geodesic p y ht',
        real_inner_comm] at h3
      -- `d(p_t, z)² ≤ ζ t² d(p, y)² + d(p, z)² - 2 t ⟪logMap p z, logMap p y⟫`
      have h4 : dist (geodesic p y t) z ^ 2 / (2 * η) ≤
          (zeta κ (dist p z) * (t * dist p y) ^ 2 + dist p z ^ 2 -
            2 * (t * ⟪logMap p z, logMap p y⟫)) / (2 * η) := by
        rw [div_le_div_iff_of_pos_right (by positivity)]
        linarith
      have e1 : (zeta κ (dist p z) * (t * dist p y) ^ 2 + dist p z ^ 2 -
            2 * (t * ⟪logMap p z, logMap p y⟫)) / (2 * η) =
          t ^ 2 * (zeta κ (dist p z) * dist p y ^ 2 / (2 * η)) + dist p z ^ 2 / (2 * η) -
            t * (η⁻¹ * ⟪logMap p z, logMap p y⟫) := by
        field_simp
      rw [e1] at h4
      have h5 : 0 ≤ t * (f y - f p - η⁻¹ * ⟪logMap p z, logMap p y⟫ - μ / 2 * dist p y ^ 2 +
          t * (zeta κ (dist p z) * dist p y ^ 2 / (2 * η) + μ / 2 * dist p y ^ 2)) := by
        nlinarith
      exact nonneg_of_mul_nonneg_right h5 ht.1
  linarith

/-- **The proximal map does not increase distances**, for an upper curvature bound `κ ≤ 0`: if
`η⁻¹ • logMap px x` and `η⁻¹ • logMap py y` are subgradients of `f` at `px` and `py`, then
`d(px, py) ≤ d(x, y)`. -/
theorem CosineLower.dist_prox_le {κ : ℝ} (hL : CosineLower M κ) (hκ : κ ≤ 0) {X : Set M}
    {f : M → ℝ} {η : ℝ} (hη : 0 < η) {x y px py : M} (hpx : px ∈ X) (hpy : py ∈ X)
    (hx : IsSubgradientOn X f 0 px (η⁻¹ • logMap px x))
    (hy : IsSubgradientOn X f 0 py (η⁻¹ • logMap py y)) : dist px py ≤ dist x y := by
  have h1 := hx py hpy
  have h2 := hy px hpx
  rw [real_inner_smul_left] at h1 h2
  have h3 : η⁻¹ * (⟪logMap px x, logMap px py⟫ + ⟪logMap py y, logMap py px⟫) ≤ 0 := by
    linarith
  have h4 : ⟪logMap px x, logMap px py⟫ + ⟪logMap py y, logMap py px⟫ ≤ 0 := by
    by_contra hpos
    rw [not_le] at hpos
    have := mul_pos (inv_pos.mpr hη) hpos
    linarith
  have c1 := hL.of_nonpos hκ px x py
  have c2 := hL.of_nonpos hκ py y px
  have q := hL.quadrilateral hκ x px py y
  rw [dist_comm py px] at c2
  rw [dist_comm px x] at c1
  rw [dist_comm py y] at c2
  rw [dist_comm y px] at c2
  rw [dist_comm py y, dist_comm y x] at q
  have h5 : dist px py ^ 2 ≤ dist x y ^ 2 := by linarith
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).mp h5

/-- For curvature bounds with `κmax ≤ 0` and a geodesically convex function on a geodesically
convex set, the proximal points of two points are at most as far apart as the points. -/
theorem IsProximalPoint.dist_le_dist {κmin κmax : ℝ} (hU : CosineUpper M κmin)
    (hL : CosineLower M κmax) (hκ : κmax ≤ 0) {X : Set M} (hX : GConvexSet X) {f : M → ℝ}
    (hf : GeodesicallyConvexOn X f) {η : ℝ} (hη : 0 < η) {x y px py : M}
    (hx : IsProximalPoint X f η x px) (hy : IsProximalPoint X f η y py) :
    dist px py ≤ dist x y :=
  hL.dist_prox_le hκ hη hx.1 hy.1
    (hU.isSubgradientOn_of_isProximalPoint hX (geodesicallyConvexOn_iff.mp hf) hη hx)
    (hU.isSubgradientOn_of_isProximalPoint hX (geodesicallyConvexOn_iff.mp hf) hη hy)

/-! ### Projections -/

/-- **The projection makes an obtuse angle with the set.** Under the upper cosine inequality,
if `p` is a point of the geodesically convex set `X` nearest to `x`, then
`⟪logMap p x, logMap p y⟫ ≤ 0` for all `y ∈ X`. -/
theorem CosineUpper.inner_le_zero_of_isProjection {κ : ℝ} (hU : CosineUpper M κ) {X : Set M}
    (hX : GConvexSet X) {x p : M} (hp : IsProjection X x p) {y : M} (hy : y ∈ X) :
    ⟪logMap p x, logMap p y⟫ ≤ 0 := by
  have key : 0 ≤ -(2 * ⟪logMap p x, logMap p y⟫) :=
    nonneg_of_forall_add_mul_nonneg (K := zeta κ (dist p x) * dist p y ^ 2) fun t ht => by
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      have hz := hX p hp.1 y hy t ht'
      have h1 := hU p (geodesic p y t) x
      have h2 := hp.2 _ hz
      have h3 : dist p x ^ 2 ≤ dist (geodesic p y t) x ^ 2 :=
        pow_le_pow_left₀ dist_nonneg h2 2
      rw [logMap_geodesic p y ht', real_inner_smul_left, dist_left_geodesic p y ht',
        real_inner_comm] at h1
      have h4 : 0 ≤ t * (-(2 * ⟪logMap p x, logMap p y⟫) +
          t * (zeta κ (dist p x) * dist p y ^ 2)) := by
        nlinarith
      exact nonneg_of_mul_nonneg_right h4 ht.1
  linarith

/-- **The projection inequality.** For an upper curvature bound `κ ≤ 0`, if
`⟪logMap p x, logMap p y⟫ ≤ 0` then `d(p, y)² + d(p, x)² ≤ d(x, y)²`. -/
theorem CosineLower.sq_dist_add_sq_dist_le {κ : ℝ} (hL : CosineLower M κ) (hκ : κ ≤ 0)
    {x p y : M} (h : ⟪logMap p x, logMap p y⟫ ≤ 0) :
    dist p y ^ 2 + dist p x ^ 2 ≤ dist x y ^ 2 := by
  have h1 := hL.of_nonpos hκ p x y
  linarith

/-- For curvature bounds with `κmax ≤ 0`, the projection onto a geodesically convex set does
not increase the distance to the points of the set. -/
theorem dist_le_of_isProjection {κmin κmax : ℝ} (hU : CosineUpper M κmin)
    (hL : CosineLower M κmax) (hκ : κmax ≤ 0) {X : Set M} (hX : GConvexSet X) {x p : M}
    (hp : IsProjection X x p) {y : M} (hy : y ∈ X) : dist p y ≤ dist x y := by
  have h := hL.sq_dist_add_sq_dist_le hκ (hU.inner_le_zero_of_isProjection hX hp hy)
  have h1 : dist p y ^ 2 ≤ dist x y ^ 2 := by nlinarith [sq_nonneg (dist p x)]
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).mp h1

/-- For curvature bounds with `κmax ≤ 0`, the projection onto a geodesically convex set is
unique. -/
theorem IsProjection.eq {κmin κmax : ℝ} (hU : CosineUpper M κmin) (hL : CosineLower M κmax)
    (hκ : κmax ≤ 0) {X : Set M} (hX : GConvexSet X) {x p q : M} (hp : IsProjection X x p)
    (hq : IsProjection X x q) : p = q := by
  have h1 := hL.sq_dist_add_sq_dist_le hκ (hU.inner_le_zero_of_isProjection hX hp hq.1)
  have h2 := hL.sq_dist_add_sq_dist_le hκ (hU.inner_le_zero_of_isProjection hX hq hp.1)
  have h3 : dist p x = dist q x := le_antisymm (hp.2 q hq.1) (hq.2 p hp.1)
  rw [dist_comm q p] at h2
  rw [dist_comm x q] at h1
  rw [dist_comm x p] at h2
  have h4 : dist p q ^ 2 ≤ 0 := by nlinarith
  have h5 : dist p q = 0 := by
    have := sq_nonneg (dist p q)
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h4 this)
  exact dist_eq_zero.mp h5

end Lemmata.Riemannian
