module

public import Lemmata.Riemannian.Defs.Product
public import Lemmata.Riemannian.Proof.Functions

@[expose] public section

/-!
# The product of two geodesic spaces

The components of the logarithm, of the geodesics, of the transport and of geodesic averages in
the product; the inner product and the distance; and the three comparison inequalities, which
hold in the product for the curvature bounds for which they hold in both factors.
-/

namespace Lemmata.Riemannian

open scoped RealInnerProductSpace

universe u v u' v'

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
  {N : Type u'} [MetricSpace N] {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)]
  [∀ x, InnerProductSpace ℝ (S x)] [GeodesicSpace N S]

/-! ### Components -/

theorem prod_logMap_fst (z w : GProd M N) : (logMap z w).fst = logMap z.fst w.fst := rfl

theorem prod_logMap_snd (z w : GProd M N) : (logMap z w).snd = logMap z.snd w.snd := rfl

theorem prod_geodesic_fst (z w : GProd M N) (t : ℝ) :
    (geodesic z w t).fst = geodesic z.fst w.fst t := rfl

theorem prod_geodesic_snd (z w : GProd M N) (t : ℝ) :
    (geodesic z w t).snd = geodesic z.snd w.snd t := rfl

theorem prod_transport_fst (z w : GProd M N) (a : ProdTangent T S z) :
    (transport z w a).fst = transport z.fst w.fst a.fst := rfl

theorem prod_transport_snd (z w : GProd M N) (a : ProdTangent T S z) :
    (transport z w a).snd = transport z.snd w.snd a.snd := rfl

omit [MetricSpace M] [MetricSpace N] [GeodesicSpace M T] [GeodesicSpace N S] in
/-- The inner product of the product is the sum of the inner products of the components. -/
theorem prod_inner (z : GProd M N) (a b : ProdTangent T S z) :
    ⟪a, b⟫ = ⟪a.fst, b.fst⟫ + ⟪a.snd, b.snd⟫ := rfl

omit [MetricSpace M] [MetricSpace N] [GeodesicSpace M T] [GeodesicSpace N S]
  [∀ x, InnerProductSpace ℝ (T x)] [∀ x, InnerProductSpace ℝ (S x)] in
theorem prod_norm_sq (z : GProd M N) (a : ProdTangent T S z) :
    ‖a‖ ^ 2 = ‖a.fst‖ ^ 2 + ‖a.snd‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 a

/-- The distance of the first components is at most the distance in the product. -/
theorem dist_fst_le (z w : GProd M N) : dist z.fst w.fst ≤ dist z w := by
  have h := prod_dist_sq z w
  have h1 : dist z.fst w.fst ^ 2 ≤ dist z w ^ 2 := by nlinarith [sq_nonneg (dist z.snd w.snd)]
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).mp h1

/-- The distance of the second components is at most the distance in the product. -/
theorem dist_snd_le (z w : GProd M N) : dist z.snd w.snd ≤ dist z w := by
  have h := prod_dist_sq z w
  have h1 : dist z.snd w.snd ^ 2 ≤ dist z w ^ 2 := by nlinarith [sq_nonneg (dist z.fst w.fst)]
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).mp h1

/-- A bound for the distances along a geodesic of the product bounds them in the first
component. -/
theorem bound_fst {z w p : GProd M N} {D : ℝ}
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist p (geodesic z w t) ≤ D) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, dist p.fst (geodesic z.fst w.fst t) ≤ D := fun t ht =>
  (dist_fst_le p (geodesic z w t)).trans (hD t ht)

/-- A bound for the distances along a geodesic of the product bounds them in the second
component. -/
theorem bound_snd {z w p : GProd M N} {D : ℝ}
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist p (geodesic z w t) ≤ D) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, dist p.snd (geodesic z.snd w.snd t) ≤ D := fun t ht =>
  (dist_snd_le p (geodesic z w t)).trans (hD t ht)

/-! ### The comparison inequalities -/

/-- The upper cosine inequality holds in the product if it holds in both factors. -/
theorem CosineUpper.prod {κ : ℝ} (hM : CosineUpper M κ) (hN : CosineUpper N κ) :
    CosineUpper (GProd M N) κ := fun z w p => by
  have h1 := hM z.fst w.fst p.fst
  have h2 := hN z.snd w.snd p.snd
  have z1 := zeta_mono κ dist_nonneg (dist_fst_le z p)
  have z2 := zeta_mono κ dist_nonneg (dist_snd_le z p)
  rw [prod_inner, prod_logMap_fst, prod_logMap_snd, prod_logMap_fst, prod_logMap_snd,
    prod_dist_sq z w, prod_dist_sq z p, prod_dist_sq w p]
  nlinarith [mul_le_mul_of_nonneg_right z1 (sq_nonneg (dist z.fst w.fst)),
    mul_le_mul_of_nonneg_right z2 (sq_nonneg (dist z.snd w.snd))]

/-- The lower cosine inequality holds in the product if it holds in both factors. -/
theorem CosineLower.prod {κ : ℝ} (hM : CosineLower M κ) (hN : CosineLower N κ) :
    CosineLower (GProd M N) κ := fun z w p D hD hπ => by
  have h1 := hM z.fst w.fst p.fst D (bound_fst hD) hπ
  have h2 := hN z.snd w.snd p.snd D (bound_snd hD) hπ
  rw [prod_inner, prod_logMap_fst, prod_logMap_snd, prod_logMap_fst, prod_logMap_snd,
    prod_dist_sq z w, prod_dist_sq z p, prod_dist_sq w p]
  linarith

/-- The Hessian bound holds in the product if it holds in both factors. -/
theorem HessianBound.prod {κmin κmax : ℝ} (hM : HessianBound M κmin κmax)
    (hN : HessianBound N κmin κmax) : HessianBound (GProd M N) κmin κmax :=
  fun z w p D hD hπ => by
    have h1 := hM z.fst w.fst p.fst D (bound_fst hD) hπ
    have h2 := hN z.snd w.snd p.snd D (bound_snd hD) hπ
    have hρ : 0 ≤ (zeta κmin D - delta κmax D) / 2 := by
      have := delta_le_zeta κmin κmax (bound_nonneg hD) hπ
      linarith
    have hsq : ‖transport w z (logMap w p) - logMap z p +
        ((zeta κmin D + delta κmax D) / 2) • logMap z w‖ ^ 2 ≤
        ((zeta κmin D - delta κmax D) / 2 * dist z w) ^ 2 := by
      rw [prod_norm_sq, mul_pow, prod_dist_sq z w]
      have e1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have e2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      rw [mul_pow] at e1 e2
      have e3 : (transport w z (logMap w p) - logMap z p +
          ((zeta κmin D + delta κmax D) / 2) • logMap z w).fst =
          transport w.fst z.fst (logMap w.fst p.fst) - logMap z.fst p.fst +
            ((zeta κmin D + delta κmax D) / 2) • logMap z.fst w.fst := rfl
      have e4 : (transport w z (logMap w p) - logMap z p +
          ((zeta κmin D + delta κmax D) / 2) • logMap z w).snd =
          transport w.snd z.snd (logMap w.snd p.snd) - logMap z.snd p.snd +
            ((zeta κmin D + delta κmax D) / 2) • logMap z.snd w.snd := rfl
      rw [e3, e4]
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hρ dist_nonneg) two_ne_zero).mp hsq

/-- Curvature bounds hold in the product if they hold in both factors. -/
theorem CurvatureBounds.prod {κmin κmax : ℝ} (hM : CurvatureBounds M κmin κmax)
    (hN : CurvatureBounds N κmin κmax) : CurvatureBounds (GProd M N) κmin κmax :=
  ⟨hM.1.prod hN.1, hM.2.1.prod hN.2.1, hM.2.2.prod hN.2.2⟩

/-! ### Sets and averages -/

/-- The product of two geodesically convex sets is geodesically convex. -/
theorem GConvexSet.prod {X : Set M} {Y : Set N} (hX : GConvexSet X) (hY : GConvexSet Y) :
    GConvexSet (prodSet X Y) := fun _ hz _ hw t ht =>
  ⟨hX _ hz.1 _ hw.1 t ht, hY _ hz.2 _ hw.2 t ht⟩

/-- The first component of a geodesic average is the geodesic average of the first
components. -/
theorem geodesicAverage_fst (w : ℕ → ℝ) (z : ℕ → GProd M N) (t : ℕ) :
    (geodesicAverage w z t).fst = geodesicAverage w (fun i => (z i).fst) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [geodesicAverage_succ, geodesicAverage_succ, prod_geodesic_fst, ih]

/-- The second component of a geodesic average is the geodesic average of the second
components. -/
theorem geodesicAverage_snd (w : ℕ → ℝ) (z : ℕ → GProd M N) (t : ℕ) :
    (geodesicAverage w z t).snd = geodesicAverage w (fun i => (z i).snd) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [geodesicAverage_succ, geodesicAverage_succ, prod_geodesic_snd, ih]

end Lemmata.Riemannian
