module

public import Lemmata.Riemannian.Defs.Exponential
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public section

/-!
# The product of two geodesic spaces

For min-max problems the variable is a pair `(x, y)` of points of two geodesic spaces. The
product `GProd M N` is a type of its own, with the two components `fst` and `snd`, the distance
`√(d(x, x')² + d(y, y')²)`, the tangent spaces `T x × S y` with the inner product of the two
factors added, and the logarithm, the geodesics and the transport taken in each component.

The product is not written `M × N` or `WithLp 2 (M × N)`, because for two inner product spaces
the latter already is a geodesic space, by the Euclidean instance.
-/

namespace Lemmata.Riemannian

universe u v u' v'

/-- The product of two spaces, as a type of its own: a pair of a point of `M` and a point of
`N`. -/
structure GProd (M : Type u) (N : Type u') where
  /-- The first component. -/
  fst : M
  /-- The second component. -/
  snd : N

namespace GProd

variable {M : Type u} {N : Type u'}

theorem ext' {z w : GProd M N} (h1 : z.fst = w.fst) (h2 : z.snd = w.snd) : z = w := by
  cases z
  cases w
  simp_all

/-- The pair as an element of the `L²` product. -/
def toLp (z : GProd M N) : WithLp 2 (M × N) := WithLp.toLp 2 (z.fst, z.snd)

theorem toLp_injective : Function.Injective (toLp : GProd M N → WithLp 2 (M × N)) := by
  intro z w h
  have h' := congrArg WithLp.ofLp h
  simp only [toLp, WithLp.ofLp_toLp, Prod.mk.injEq] at h'
  exact ext' h'.1 h'.2

end GProd

/-- **The tangent spaces of the product**: the `L²` product of the tangent spaces of the two
components. -/
abbrev ProdTangent {M : Type u} {N : Type u'} (T : M → Type v) (S : N → Type v')
    (z : GProd M N) : Type (max v v') :=
  WithLp 2 (T z.fst × S z.snd)

/-- Two tangent vectors of the product are equal if their components are. -/
theorem prodTangent_ext {M : Type u} {N : Type u'} {T : M → Type v} {S : N → Type v'}
    {z : GProd M N} {a b : ProdTangent T S z} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) :
    a = b :=
  (WithLp.ext_iff 2).mpr (Prod.ext h1 h2)

variable {M : Type u} [MetricSpace M] {N : Type u'} [MetricSpace N]

/-- **The product metric**: `d((x, y), (x', y'))² = d(x, x')² + d(y, y')²`. -/
noncomputable instance prodMetricSpace : MetricSpace (GProd M N) :=
  MetricSpace.induced GProd.toLp GProd.toLp_injective inferInstance

/-- The square of the distance in the product. -/
theorem prod_dist_sq (z w : GProd M N) :
    dist z w ^ 2 = dist z.fst w.fst ^ 2 + dist z.snd w.snd ^ 2 := by
  change dist (GProd.toLp z) (GProd.toLp w) ^ 2 = _
  rw [WithLp.prod_dist_eq_add (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, GProd.toLp, WithLp.toLp_fst,
    WithLp.toLp_snd]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]

variable {T : M → Type v} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]

variable [GeodesicSpace M T] [GeodesicSpace N S]

/-- **The product of two geodesic spaces.** The logarithm, the points of geodesics and the
transport are taken in each component. -/
noncomputable instance prodGeodesicSpace : GeodesicSpace (GProd M N) (ProdTangent T S) where
  logMap z w := WithLp.toLp 2 (logMap z.fst w.fst, logMap z.snd w.snd)
  geodesic z w t := ⟨geodesic z.fst w.fst t, geodesic z.snd w.snd t⟩
  transport z w := LinearIsometry.withLpProdMap 2 (transport z.fst w.fst) (transport z.snd w.snd)
  laws := by
    have lM := GeodesicSpace.laws (M := M) (T := T)
    have lN := GeodesicSpace.laws (M := N) (T := S)
    refine ⟨fun z w => ?_, fun z w w' h => ?_, fun z w t ht => ?_, fun z w t ht => ?_,
      fun z w t ht => ?_, fun z w => ?_, fun z w a => ?_, fun z a => ?_⟩
    · have h1 : ‖(WithLp.toLp 2 (logMap z.fst w.fst, logMap z.snd w.snd) :
          ProdTangent T S z)‖ ^ 2 = dist z w ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, prod_dist_sq, WithLp.toLp_fst, WithLp.toLp_snd,
          lM.1, lN.1]
      exact (pow_left_inj₀ (norm_nonneg _) dist_nonneg two_ne_zero).mp h1
    · have h1 : logMap z.fst w.fst = logMap z.fst w'.fst := congrArg WithLp.fst h
      have h2 : logMap z.snd w.snd = logMap z.snd w'.snd := congrArg WithLp.snd h
      exact GProd.ext' (lM.2.1 _ h1) (lN.2.1 _ h2)
    · exact prodTangent_ext (lM.2.2.1 _ _ t ht) (lN.2.2.1 _ _ t ht)
    · exact prodTangent_ext (lM.2.2.2.1 _ _ t ht) (lN.2.2.2.1 _ _ t ht)
    · exact prodTangent_ext (lM.2.2.2.2.1 _ _ t ht) (lN.2.2.2.2.1 _ _ t ht)
    · exact prodTangent_ext (lM.2.2.2.2.2.1 _ _) (lN.2.2.2.2.2.1 _ _)
    · exact prodTangent_ext (lM.2.2.2.2.2.2.1 _ _ _) (lN.2.2.2.2.2.2.1 _ _ _)
    · exact prodTangent_ext (lM.2.2.2.2.2.2.2 _ _) (lN.2.2.2.2.2.2.2 _ _)

/-- **The exponential map of the product**, taken in each component. -/
noncomputable instance prodExp [HasExpMap M T] [HasExpMap N S] :
    HasExpMap (GProd M N) (ProdTangent T S) where
  expMap z a := ⟨expMap z.fst a.fst, expMap z.snd a.snd⟩
  logMap_expMap z a :=
    prodTangent_ext (HasExpMap.logMap_expMap z.fst a.fst) (HasExpMap.logMap_expMap z.snd a.snd)

omit [MetricSpace M] [MetricSpace N] in
/-- **The product of two sets**: the pairs with first component in `X` and second component in
`Y`. -/
def prodSet (X : Set M) (Y : Set N) : Set (GProd M N) := {z | z.fst ∈ X ∧ z.snd ∈ Y}

end Lemmata.Riemannian
