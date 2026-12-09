module

public import Lemmata.Riemannian.Defs.Space
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

/-!
# Geodesics

Consequences of the laws of a geodesic space: distances along a geodesic, the reversed geodesic,
parts of a geodesic, the logarithms at a point of a geodesic, and the adjoint of the transport.
-/

namespace Lemmata.Riemannian

open scoped RealInnerProductSpace

universe u v

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-! ### The laws -/

theorem norm_logMap (x y : M) : ‖logMap x y‖ = dist x y := GeodesicSpace.laws.1 x y

theorem logMap_injective (x : M) : Function.Injective (logMap x) := GeodesicSpace.laws.2.1 x

theorem logMap_geodesic (x y : M) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    logMap x (geodesic x y t) = t • logMap x y := GeodesicSpace.laws.2.2.1 x y t ht

theorem logMap_geodesic_right (x y : M) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    logMap y (geodesic x y t) = (1 - t) • logMap y x := GeodesicSpace.laws.2.2.2.1 x y t ht

theorem smul_logMap_geodesic_add (x y : M) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t • logMap (geodesic x y t) y + (1 - t) • logMap (geodesic x y t) x = 0 :=
  GeodesicSpace.laws.2.2.2.2.1 x y t ht

theorem transport_logMap (x y : M) : transport x y (logMap x y) = -logMap y x :=
  GeodesicSpace.laws.2.2.2.2.2.1 x y

theorem transport_transport (x y : M) (v : T x) : transport y x (transport x y v) = v :=
  GeodesicSpace.laws.2.2.2.2.2.2.1 x y v

theorem transport_self (x : M) (v : T x) : transport x x v = v :=
  GeodesicSpace.laws.2.2.2.2.2.2.2 x v

/-! ### The logarithm -/

theorem logMap_self (x : M) : logMap x x = 0 := by
  rw [← norm_eq_zero, norm_logMap, dist_self]

theorem logMap_eq_zero_iff {x y : M} : logMap x y = 0 ↔ y = x := by
  rw [← norm_eq_zero, norm_logMap, dist_eq_zero, eq_comm]

theorem norm_logMap_symm (x y : M) : ‖logMap y x‖ = ‖logMap x y‖ := by
  rw [norm_logMap, norm_logMap, dist_comm]

/-- The law of cosines in the tangent space at `x`. -/
theorem norm_logMap_sub_sq (x y p : M) :
    ‖logMap x y - logMap x p‖ ^ 2 =
      dist x y ^ 2 - 2 * ⟪logMap x y, logMap x p⟫ + dist x p ^ 2 := by
  rw [norm_sub_sq_real, norm_logMap, norm_logMap]

/-! ### Points of a geodesic -/

theorem geodesic_zero (x y : M) : geodesic x y 0 = x := by
  apply logMap_injective x
  rw [logMap_geodesic x y ⟨le_rfl, zero_le_one⟩, zero_smul, logMap_self]

theorem geodesic_one (x y : M) : geodesic x y 1 = y := by
  apply logMap_injective x
  rw [logMap_geodesic x y ⟨zero_le_one, le_rfl⟩, one_smul]

theorem geodesic_self (x : M) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : geodesic x x t = x := by
  apply logMap_injective x
  rw [logMap_geodesic x x ht, logMap_self, smul_zero]

/-- The distance from the start of a geodesic. -/
theorem dist_left_geodesic (x y : M) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist x (geodesic x y t) = t * dist x y := by
  rw [← norm_logMap, logMap_geodesic x y ht, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1,
    norm_logMap]

/-- The distance to the end of a geodesic. -/
theorem dist_geodesic_right (x y : M) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (geodesic x y t) y = (1 - t) * dist x y := by
  rw [dist_comm, ← norm_logMap, logMap_geodesic_right x y ht, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht.2), norm_logMap, dist_comm]

/-- The geodesic from `y` to `x` is the geodesic from `x` to `y`, reversed. -/
theorem geodesic_symm (x y : M) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    geodesic y x (1 - t) = geodesic x y t := by
  apply logMap_injective y
  rw [logMap_geodesic y x ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩, logMap_geodesic_right x y ht]

/-- The part of a geodesic up to parameter `t` is a geodesic. -/
theorem geodesic_geodesic (x y : M) {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : geodesic x (geodesic x y t) s = geodesic x y (s * t) := by
  apply logMap_injective x
  have hst : s * t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hs.1 ht.1, by nlinarith [hs.1, hs.2, ht.1, ht.2]⟩
  rw [logMap_geodesic x _ hs, logMap_geodesic x y ht, logMap_geodesic x y hst, smul_smul]

/-- The distance between two points of a geodesic. -/
theorem dist_geodesic_geodesic (x y : M) {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (geodesic x y s) (geodesic x y t) = |s - t| * dist x y := by
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, this ht hs (le_of_not_ge hst), abs_sub_comm]
  rw [abs_of_nonpos (sub_nonpos.mpr hst)]
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · have hs0 : s = 0 := le_antisymm (h0 ▸ hst) hs.1
    rw [← h0, hs0, sub_zero, neg_zero, zero_mul, dist_self]
  have hr : s / t ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1 ht.1, (div_le_one h0).mpr hst⟩
  have h1 : geodesic x y s = geodesic x (geodesic x y t) (s / t) := by
    rw [geodesic_geodesic x y hr ht, div_mul_cancel₀ s h0.ne']
  rw [h1, dist_geodesic_right x _ hr, dist_left_geodesic x y ht]
  field_simp
  ring

/-- A geodesic is a Lipschitz curve. -/
theorem continuousOn_geodesic (x y : M) : ContinuousOn (geodesic x y) (Set.Icc (0 : ℝ) 1) := by
  refine Metric.continuousOn_iff.mpr fun t ht ε hε => ?_
  refine ⟨ε / (dist x y + 1), by positivity, fun s hs hst => ?_⟩
  rw [dist_geodesic_geodesic x y hs ht]
  have h1 : |s - t| < ε / (dist x y + 1) := by rwa [Real.dist_eq] at hst
  have h2 : (0 : ℝ) < dist x y + 1 := by positivity
  calc |s - t| * dist x y ≤ |s - t| * (dist x y + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ < ε / (dist x y + 1) * (dist x y + 1) := mul_lt_mul_of_pos_right h1 h2
    _ = ε := div_mul_cancel₀ ε h2.ne'

/-! ### The transport -/

/-- The transport back is the adjoint of the transport. -/
theorem inner_transport (x y : M) (u : T x) (w : T y) :
    ⟪transport x y u, w⟫ = ⟪u, transport y x w⟫ := by
  rw [← (transport y x).inner_map_map (transport x y u) w, transport_transport]

theorem norm_transport (x y : M) (u : T x) : ‖transport x y u‖ = ‖u‖ :=
  (transport x y).norm_map u

theorem transport_logMap_symm (x y : M) : transport y x (logMap y x) = -logMap x y :=
  transport_logMap y x

/-- The transport of the final velocity back to the start. -/
theorem transport_neg_logMap (x y : M) : transport y x (-logMap y x) = logMap x y := by
  rw [map_neg, transport_logMap, neg_neg]

/-! ### The logarithms at a point of a geodesic -/

/-- From a point of the geodesic from `x` to `y`, the logarithm of `x`. -/
theorem logMap_geodesic_start (x y : M) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    logMap (geodesic x y t) x = -(t • transport x (geodesic x y t) (logMap x y)) := by
  have h := transport_logMap x (geodesic x y t)
  rw [logMap_geodesic x y ht, map_smul] at h
  rw [h, neg_neg]

/-- From a point of the geodesic from `x` to `y`, the logarithm of `y`. -/
theorem logMap_geodesic_end (x y : M) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    logMap (geodesic x y t) y = (1 - t) • transport x (geodesic x y t) (logMap x y) := by
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0, geodesic_zero, sub_zero, one_smul, transport_self]
  have h := smul_logMap_geodesic_add x y ht
  rw [logMap_geodesic_start x y ht] at h
  have h2 : t • (logMap (geodesic x y t) y -
      (1 - t) • transport x (geodesic x y t) (logMap x y)) = 0 := by
    rw [smul_sub, ← h]
    module
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 h0.ne'
  · exact sub_eq_zero.mp h3

end Lemmata.Riemannian
