module

public import Lemmata.ThreeSpaceColorBounds.Spheres.Completion
public import Lemmata.ThreeSpaceColorBounds.Spheres.Ordinary
public import Lemmata.ThreeSpaceColorBounds.Spheres.SphericalPolytopes

/-! Positive-length contacts, countable exceptional sets, and a direct space-to-sphere comparison. -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Spheres
open Metric Set MeasureTheory
open Lemmata.ThreeSpaceColoring (AngularCircle)
open scoped Classical

/-- The angular parametrization is a similarity from the ordinary unit circle of the stated physical radius. -/
theorem terminal_circle_metric {n : ℕ} (l : ℕ) (F : Flag n) (s t : AngularCircle) :
    radius (l+1) * dist (F.curve l s) (F.curve l t) =
      radius (l+n+1) * dist (angularPoint s) (angularPoint t) := by
  induction F generalizing l with
  | tip U => exact congrArg (radius (l+1) * ·) (dist_rotate U _ _)
  | @step n U F ih =>
    change radius (l+1) * dist (chart l U _) (chart l U _) = _
    rw [chart_dist]
    simpa only [show l+(n+1)+1 = (l+1)+n+1 by omega] using ih (l+1)

/-- On the unit sphere an independent Borel palette below the spherical triangular threshold forces positive length in one color incident at a chosen vertex. -/
theorem positive_spherical_contact {n k : ℕ} (hn : 1 ≤ n) (A : Fin k → Set (S (n+2)))
    (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (hi : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1) (hc : ∀ u, ∃ i, u ∈ A i)
    (hk : k < triangular (n+1)) : ∃ (F : Flag n) (i : Fin k) (b : Fin n),
      F.vertex 0 b ∈ closure (A i) ∧ 0 < volume ((F.curve 0) ⁻¹' A i) := by
  by_contra! h
  apply (not_le.mpr hk)
  apply sphere_bound_of_null_contacts 0 (by omega) A hm hd
    (fun i u hu v hv h => hi i u hu v hv (by simpa using h)) (fun F => .of_forall fun t => hc (F.curve 0 t))
  exact fun F i b hb => nonpos_iff_eq_zero.mp (h F i b hb)

/-- The spatial positive-contact theorem tolerates countably many uncovered points in the closed neighborhood. -/
theorem positive_contact_of_countable_holes {n k : ℕ} (hn : 1 ≤ n) (a : E (n+2)) (A : Fin k → Set (E (n+2)))
    (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (hi : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1)
    (holes : (cthickening 1 (closedUnitCube a) \ ⋃ i, A i).Countable) (hk : k < triangular (n+2)) :
    ∃ x ∈ closedUnitCube a, ∃ (F : Flag n) (i : Fin k) (b : Fin (n+1)), spatialVertex x F b ∈ closure (A i) ∧
      0 < volume ((spatialCurve x F) ⁻¹' A i) := by
  let H := cthickening 1 (closedUnitCube a) \ ⋃ i, A i
  have covered {z} (hz : z ∉ H) (hD : z ∈ cthickening 1 (closedUnitCube a)) : ∃ i, z ∈ A i := by
    apply mem_iUnion.mp
    by_contra h
    exact hz ⟨hD,h⟩
  by_contra! h
  apply (not_le.mpr hk)
  apply spatial_bound_of_null_contacts hn a A hm hd hi
  · exact (measure_eq_zero_iff_ae_notMem.mp (holes.measure_zero volume)).mono fun _ hz hD => covered hz hD
  · intro x hx F
    have hinj := (onSphere_injective x).comp (F.injective_curve 0)
    have hz : volume ((spatialCurve x F) ⁻¹' H) = 0 := angular_countable_null (holes.preimage hinj)
    exact (measure_eq_zero_iff_ae_notMem.mp hz).mono fun t ht => covered ht
      (closedBall_subset_cthickening hx 1 (spatialCurve_unit x F t 0).le)
  · exact fun x hx F i b hb => nonpos_iff_eq_zero.mp (h x hx F i b hb)

/-- A spatial convex-piece coloring with k colors gives a completed-area-measurable, everywhere proper spherical coloring with k−(d+1) colors. -/
theorem measurable_sphere_of_convex_pieces {n k : ℕ} (a : E (n+2)) (A : Fin k → Set (E (n+2)))
    (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (hi : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1)
    (hc : ∀ z ∈ cthickening 1 (closedUnitCube a), ∃ i, z ∈ A i)
    (P : Fin k → ℕ → Set (E (n+2))) (pieces : ∀ i, A i = ⋃ t, P i t)
    (cv : ∀ i t, Convex ℝ (P i t)) (ext : ∀ i t, ((P i t).extremePoints ℝ).Countable) :
    ∃ c : S (n+2) → Fin (k-(n+3)), (∀ u v, dist u v = 1 → c u ≠ c v) ∧
      ∀ i, NullMeasurableSet {u | c u = i} (area (n+1)) :=
  sphere_after_deleting_spatial_colors a A hm hd hi hc
    (fun i _ hx => countable_contact (hi i) (P i) (pieces i) (cv i) (ext i) hx)

end Lemmata.ThreeSpaceColorBounds.Spheres
