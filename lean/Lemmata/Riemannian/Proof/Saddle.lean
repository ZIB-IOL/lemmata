module

public import Lemmata.Riemannian.Defs.Saddle
public import Lemmata.Riemannian.Proof.Product
public import Lemmata.Riemannian.Proof.Proximal

@[expose] public section

/-!
# Saddle functions

Saddle points and `ε`-saddle points, the gap inequality for saddle subgradients, saddle
proximal points (they are not farther from the point than a saddle point, and they satisfy the
optimality condition), and Jensen's inequality for geodesic averages in two variables.
-/

namespace Lemmata.Riemannian

open scoped RealInnerProductSpace

universe u v u' v'

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
  {N : Type u'} [MetricSpace N] {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)]
  [∀ x, InnerProductSpace ℝ (S x)] [GeodesicSpace N S]

variable {X : Set M} {Y : Set N} {f : M → N → ℝ}

/-! ### Saddle points -/

omit [MetricSpace M] [MetricSpace N] in
/-- A saddle point is exactly a `0`-saddle point. -/
theorem isSaddlePointOn_iff {xs : M} {ys : N} :
    IsSaddlePointOn X Y f xs ys ↔ IsApproxSaddlePointOn X Y f 0 xs ys := by
  constructor
  · rintro ⟨hx, hy, h1, h2⟩
    exact ⟨hx, hy, fun a ha b hb => by linarith [h1 a ha, h2 b hb]⟩
  · rintro ⟨hx, hy, h⟩
    exact ⟨hx, hy, fun a ha => by linarith [h a ha ys hy], fun b hb => by linarith [h xs hx b hb]⟩

omit [MetricSpace M] [MetricSpace N] in
/-- The gap against a saddle point is nonnegative. -/
theorem IsSaddlePointOn.gap_nonneg {xs : M} {ys : N} (h : IsSaddlePointOn X Y f xs ys) {x : M}
    {y : N} (hx : x ∈ X) (hy : y ∈ Y) : 0 ≤ f x ys - f xs y := by
  linarith [h.2.2.1 x hx, h.2.2.2 y hy]

/-! ### Saddle subgradients -/

/-- **The gap inequality.** For a saddle subgradient `w` with modulus `μ` at `z` and a
comparator `c` in `X × Y`:
`f(z.fst, c.snd) - f(c.fst, z.snd) + (μ/2) d(z, c)² ≤ ⟪-w, logMap z c⟫`. -/
theorem IsSaddleSubgradientOn.gap_le {μ : ℝ} {z : GProd M N} {w : ProdTangent T S z}
    (hw : IsSaddleSubgradientOn X Y f μ z w) {c : GProd M N} (hc : c ∈ prodSet X Y) :
    f z.fst c.snd - f c.fst z.snd + μ / 2 * dist z c ^ 2 ≤ ⟪-w, logMap z c⟫ := by
  have h1 := hw.1 c.fst hc.1
  have h2 := hw.2 c.snd hc.2
  rw [inner_neg_left, prod_inner, prod_logMap_fst, prod_logMap_snd, prod_dist_sq]
  linarith

/-! ### Saddle proximal points -/

omit [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
  [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)] [GeodesicSpace N S] in
/-- A saddle proximal point lies in the product set. -/
theorem IsSaddleProximalPoint.mem {η : ℝ} {z p : GProd M N}
    (hp : IsSaddleProximalPoint X Y f η z p) : p ∈ prodSet X Y := ⟨hp.1.1, hp.2.1⟩

omit [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
  [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)] [GeodesicSpace N S] in
/-- **A saddle proximal point is not farther than a saddle point.** -/
theorem IsSaddleProximalPoint.dist_le {η : ℝ} (hη : 0 < η) {z p : GProd M N}
    (hp : IsSaddleProximalPoint X Y f η z p) {zs : GProd M N}
    (hzs : IsSaddlePointOn X Y f zs.fst zs.snd) : dist p z ≤ dist zs z := by
  have h1 := hp.1.2 zs.fst hzs.1
  have h2 := hp.2.2 zs.snd hzs.2.1
  have h3 := hzs.2.2.1 p.fst hp.1.1
  have h4 := hzs.2.2.2 p.snd hp.2.1
  have h5 : (dist p.fst z.fst ^ 2 + dist p.snd z.snd ^ 2) / (2 * η) ≤
      (dist zs.fst z.fst ^ 2 + dist zs.snd z.snd ^ 2) / (2 * η) := by
    rw [add_div, add_div]
    linarith
  rw [div_le_div_iff_of_pos_right (by positivity), ← prod_dist_sq, ← prod_dist_sq] at h5
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).mp h5

/-- **The optimality condition of a saddle proximal point.** Under the upper cosine inequality
in both factors, for a convex-concave function on a product of geodesically convex sets:
`η⁻¹ • logMap p z` is a saddle subgradient at a saddle proximal point `p` of `z`. -/
theorem isSaddleSubgradientOn_of_isSaddleProximalPoint {κ κ' : ℝ} (hM : CosineUpper M κ)
    (hN : CosineUpper N κ') (hX : GConvexSet X) (hY : GConvexSet Y)
    (hf : ConvexConcaveOn X Y f) {η : ℝ} (hη : 0 < η) {z p : GProd M N}
    (hp : IsSaddleProximalPoint X Y f η z p) :
    IsSaddleSubgradientOn X Y f 0 p (η⁻¹ • logMap p z) :=
  ⟨hM.isSubgradientOn_of_isProximalPoint hX (geodesicallyConvexOn_iff.mp (hf.1 _ hp.2.1)) hη
      hp.1,
    hN.isSubgradientOn_of_isProximalPoint hY (geodesicallyConvexOn_iff.mp (hf.2 _ hp.1.1)) hη
      hp.2⟩

/-- A saddle proximal point `p` of `z` and a saddle point `zs`:
`⟪logMap p z, logMap p zs⟫ ≤ 0`. -/
theorem inner_le_zero_of_isSaddleProximalPoint {κ κ' : ℝ} (hM : CosineUpper M κ)
    (hN : CosineUpper N κ') (hX : GConvexSet X) (hY : GConvexSet Y)
    (hf : ConvexConcaveOn X Y f) {η : ℝ} (hη : 0 < η) {z p zs : GProd M N}
    (hp : IsSaddleProximalPoint X Y f η z p) (hzs : IsSaddlePointOn X Y f zs.fst zs.snd) :
    ⟪logMap p z, logMap p zs⟫ ≤ 0 := by
  have hsub := isSaddleSubgradientOn_of_isSaddleProximalPoint hM hN hX hY hf hη hp
  have h1 := hsub.gap_le (c := zs) ⟨hzs.1, hzs.2.1⟩
  have h2 := hzs.gap_nonneg hp.1.1 hp.2.1
  rw [inner_neg_left, real_inner_smul_left] at h1
  have h3 : η⁻¹ * ⟪logMap p z, logMap p zs⟫ ≤ 0 := by
    nlinarith [sq_nonneg (dist p zs)]
  by_contra hpos
  rw [not_le] at hpos
  have := mul_pos (inv_pos.mpr hη) hpos
  linarith

/-! ### Averages -/

/-- **Jensen's inequality for geodesic averages in two variables.** For a convex-concave
function, points `z 0, …, z t` of `X × Y` and a comparator `c` in `X × Y`, the uniform geodesic
average `z̄` satisfies
`(t + 1) (f(z̄.fst, c.snd) - f(c.fst, z̄.snd)) ≤
Σ_{i ≤ t} (f((z i).fst, c.snd) - f(c.fst, (z i).snd))`. -/
theorem ConvexConcaveOn.geodesicAverage_gap_le (hf : ConvexConcaveOn X Y f) (hX : GConvexSet X)
    (hY : GConvexSet Y) {z : ℕ → GProd M N} (t : ℕ) (hz : ∀ i ≤ t, z i ∈ prodSet X Y)
    {c : GProd M N} (hc : c ∈ prodSet X Y) :
    ((t : ℝ) + 1) * (f (geodesicAverage (fun _ => 1) z t).fst c.snd -
        f c.fst (geodesicAverage (fun _ => 1) z t).snd) ≤
      ∑ i ∈ Finset.range (t + 1), (f (z i).fst c.snd - f c.fst (z i).snd) := by
  have h1 := (hf.1 c.snd hc.2).geodesicAverage_uniform_le hX (x := fun i => (z i).fst) t
    (fun i hi => (hz i hi).1)
  have h2 := (hf.2 c.fst hc.1).geodesicAverage_uniform_le hY (x := fun i => (z i).snd) t
    (fun i hi => (hz i hi).2)
  rw [geodesicAverage_fst, geodesicAverage_snd, Finset.sum_sub_distrib]
  simp only [Finset.sum_neg_distrib] at h2
  nlinarith

/-- The uniform geodesic average of points of `X × Y` lies in `X × Y`. -/
theorem geodesicAverage_mem_prodSet (hX : GConvexSet X) (hY : GConvexSet Y) {z : ℕ → GProd M N}
    (t : ℕ) (hz : ∀ i ≤ t, z i ∈ prodSet X Y) :
    geodesicAverage (fun _ => (1 : ℝ)) z t ∈ prodSet X Y :=
  geodesicAverage_mem (hX.prod hY) (fun _ => zero_lt_one) t hz

end Lemmata.Riemannian
