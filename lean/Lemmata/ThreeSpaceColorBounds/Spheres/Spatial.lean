module

public import Lemmata.ThreeSpaceColorBounds.Spheres.Induction
public import Lemmata.ThreeSpaceColorBounds.Spheres.Cube
public import Lemmata.ThreeSpaceColorBounds.Spheres.Convex

/-! Local triangular lower bounds for unit-distance colorings in every dimension d ≥ 3. -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Spheres
open Metric Set Filter MeasureTheory
open Lemmata.ThreeSpaceColoring (AngularCircle)
open scoped Classical
noncomputable section

variable {d n k : ℕ}

def onSphere (x : E d) (u : S d) : E d := x + u.val

theorem onSphere_continuous (x : E d) : Continuous (onSphere x) := continuous_const.add continuous_subtype_val

theorem onSphere_injective (x : E d) : Function.Injective (onSphere x) :=
  fun _ _ h => Subtype.ext (add_left_cancel h)

def spatialCurve (x : E (n+2)) (F : Flag n) (t : AngularCircle) : E (n+2) := onSphere x (F.curve 0 t)

def spatialVertex (x : E (n+2)) (F : Flag n) : Fin (n+1) → E (n+2) :=
  Fin.cases x (fun i => onSphere x (F.vertex 0 i))

theorem spatialCurve_unit (x : E (n+2)) (F : Flag n) (t : AngularCircle) (b : Fin (n+1)) :
    dist (spatialCurve x F t) (spatialVertex x F b) = 1 := by
  refine Fin.cases ?_ (fun i => ?_) b
  · change dist (x+(F.curve 0 t).val) x = 1
    simp
  · change dist (x+_) (x+_) = 1
    rw [dist_add_left]
    change dist (F.curve 0 t) (F.vertex 0 i) = 1
    simpa using F.curve_vertex_unit 0 t i

theorem spatialVertex_pair_unit (x : E (n+2)) (F : Flag n) {i j : Fin (n+1)} (h : i ≠ j) :
    dist (spatialVertex x F i) (spatialVertex x F j) = 1 := by
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact False.elim (h rfl)
    | succ b => change dist x (x+_) = 1; simp
  | succ a =>
    cases j using Fin.cases with
    | zero => change dist (x+_) x = 1; simp
    | succ b =>
      change dist (x+_) (x+_) = 1
      rw [dist_add_left]
      change dist (F.vertex 0 a) (F.vertex 0 b) = 1
      simpa using F.vertex_pair_unit 0 (fun he => h (congrArg Fin.succ he))

theorem angular_countable_null {B : Set AngularCircle} (h : B.Countable) : volume B = 0 := by
  let T := 2*Real.pi
  let g (t : AngularCircle) : ℝ := (AddCircle.equivIoc T 0 t).val
  have law : MeasurePreserving g volume (volume.restrict (Ioc 0 (0+T))) :=
    (measurePreserving_subtype_coe measurableSet_Ioc).comp (AddCircle.measurePreserving_equivIoc T)
  exact measure_mono_null (subset_preimage_image g B)
    (law.quasiMeasurePreserving.preimage_null ((h.image g).measure_zero _))

/-- The nonterminal colors meeting in the cube and on successive spheres have to leave three terminal colors. -/
theorem spatial_bound_of_null_contacts (hn : 1 ≤ n) (a : E (n+2)) (A : Fin k → Set (E (n+2)))
    (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (hi : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1)
    (hc : ∀ᵐ z ∂volume, z ∈ cthickening 1 (closedUnitCube a) → ∃ i, z ∈ A i)
    (hcircle : ∀ x ∈ closedUnitCube a, ∀ F : Flag n, ∀ᵐ t ∂volume, ∃ i, spatialCurve x F t ∈ A i)
    (hnull : ∀ x ∈ closedUnitCube a, ∀ (F : Flag n) i (b : Fin (n+1)),
      spatialVertex x F b ∈ closure (A i) → volume ((spatialCurve x F) ⁻¹' A i) = 0) :
    triangular (n+2) ≤ k := by
  obtain ⟨x,hx,I,hI,hxI⟩ := spatial_closures_in_cube a A hm hd hi hc
  let D := Finset.univ \ I
  let e : Fin D.card ≃ D := Fintype.equivOfCardEq (by simp)
  let B (i : Fin D.card) := (onSphere x) ⁻¹' A (e i).val
  have Bm (i) : MeasurableSet (B i) := (hm _).preimage (onSphere_continuous x).measurable
  have Bd : Pairwise (Function.onFun Disjoint B) := fun _ _ hij =>
    (hd (fun he => hij (e.injective (Subtype.ext he)))).preimage _
  have Bi (i) (v) (hv : v ∈ B i) (w) (hw : w ∈ B i) : radius (0+1) * dist v w ≠ 1 := by
    intro H
    apply hi _ _ hv _ hw
    change dist (x+v.val) (x+w.val) = 1
    rw [dist_add_left]
    change dist v w = 1
    simpa using H
  have Bc (F : Flag n) : ∀ᵐ t ∂volume, ∃ i, F.curve 0 t ∈ B i := by
    have null (i : I) := hnull x hx F i.val 0 (hxI _ i.prop)
    filter_upwards [hcircle x hx F, ae_all_iff.mpr (fun i : I => measure_eq_zero_iff_ae_notMem.mp (null i))] with t ht ht'
    obtain ⟨a,ha⟩ := ht
    have haD : a ∈ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ht' ⟨a,h⟩ ha⟩
    exact ⟨e.symm ⟨a,haD⟩, by simpa [B,spatialCurve] using ha⟩
  have Bn (F : Flag n) (i) (b : Fin n) (hv : F.vertex 0 b ∈ closure (B i)) :
      volume ((F.curve 0) ⁻¹' B i) = 0 :=
    hnull x hx F (e i).val b.succ (maps_closure (onSphere_continuous x) hv)
  have hrest := sphere_bound_of_null_contacts 0 (by omega) B Bm Bd Bi Bc Bn
  have hsize : D.card = k-I.card := by simp [D, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  have hle : I.card ≤ k := (Finset.card_le_card (Finset.subset_univ I)).trans_eq (by simp)
  rw [triangular_succ]
  omega

/-- Every palette below the triangular bound, covering the closed unit neighborhood, has a positive-length same-color contact at a simplex vertex. -/
theorem positive_contact (hn : 1 ≤ n) (a : E (n+2)) (A : Fin k → Set (E (n+2)))
    (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (hi : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1)
    (hc : ∀ z ∈ cthickening 1 (closedUnitCube a), ∃ i, z ∈ A i) (hk : k < triangular (n+2)) :
    ∃ x ∈ closedUnitCube a, ∃ (F : Flag n) (i : Fin k) (b : Fin (n+1)), spatialVertex x F b ∈ closure (A i) ∧
      0 < volume ((spatialCurve x F) ⁻¹' A i) := by
  by_contra! h
  apply (not_le.mpr hk)
  apply spatial_bound_of_null_contacts hn a A hm hd hi (.of_forall hc)
  · intro x hx F
    apply Eventually.of_forall
    intro t
    apply hc
    apply closedBall_subset_cthickening hx 1
    exact (spatialCurve_unit x F t 0).le
  · intro x hx F i b hb
    exact nonpos_iff_eq_zero.mp (h x hx F i b hb)

/-- Countably many convex pieces with countably many extreme points per color force the local triangular bound. -/
theorem triangular_for_convex_pieces (hn : 1 ≤ n) (a : E (n+2)) (A : Fin k → Set (E (n+2)))
    (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (hi : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1)
    (hc : ∀ z ∈ cthickening 1 (closedUnitCube a), ∃ i, z ∈ A i)
    (P : Fin k → ℕ → Set (E (n+2))) (pieces : ∀ i, A i = ⋃ t, P i t)
    (cv : ∀ i t, Convex ℝ (P i t)) (ext : ∀ i t, ((P i t).extremePoints ℝ).Countable) : triangular (n+2) ≤ k := by
  by_contra! hk
  obtain ⟨x,_,F,i,b,hb,hpos⟩ := positive_contact hn a A hm hd hi hc hk
  apply hpos.ne'
  apply angular_countable_null
  have cnt := countable_contact (hi i) (P i) (pieces i) (cv i) (ext i) hb
  apply (cnt.preimage ((onSphere_injective x).comp (F.injective_curve 0))).mono
  intro t ht
  exact ⟨ht,spatialCurve_unit x F t b⟩

/-- Countable unions of polytopes need 10, 15, 21, 28, ... colors in dimensions 3, 4, 5, 6, ... . -/
theorem triangular_for_polytopes (hn : 1 ≤ n) (a : E (n+2)) (A : Fin k → Set (E (n+2)))
    (hd : Pairwise (Function.onFun Disjoint A)) (hi : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1)
    (hc : ∀ z ∈ cthickening 1 (closedUnitCube a), ∃ i, z ∈ A i)
    (pieces : ∀ i, ∃ v : ℕ → Finset (E (n+2)), A i = ⋃ t, convexHull ℝ (v t : Set (E (n+2)))) : triangular (n+2) ≤ k := by
  choose v hv using pieces
  have hm (i) : MeasurableSet (A i) := by
    rw [hv i]
    exact MeasurableSet.iUnion fun t => ((v i t).finite_toSet.isCompact_convexHull ℝ).isClosed.measurableSet
  exact triangular_for_convex_pieces hn a A hm hd hi hc _ hv (fun _ _ => convex_convexHull ℝ _)
    (fun i t => (v i t).finite_toSet.countable.mono (extremePoints_convexHull_subset (𝕜 := ℝ)))

/-- The triangular spatial bound already holds on a closed cube of side three. -/
theorem triangular_for_polytopes_on_cube (hn : 1 ≤ n) (a : E (n + 2))
    (A : Fin k → Set (E (n + 2))) (hd : Pairwise (Function.onFun Disjoint A))
    (hi : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1)
    (cover : ∀ z : E (n + 2), (∀ j, z j ∈ Icc (a j - 1) (a j + 2)) → ∃ i, z ∈ A i)
    (pieces : ∀ i, ∃ v : ℕ → Finset (E (n + 2)), A i = ⋃ t, convexHull ℝ (v t : Set (E (n + 2)))) :
    triangular (n + 2) ≤ k := by
  apply triangular_for_polytopes hn a A hd hi _ pieces
  intro z hz
  have cl : IsClosed (closedUnitCube a) := by
    change IsClosed {u : E (n + 2) | ∀ j, u j ∈ Icc (a j) (a j + 1)}
    simp only [ofPred_forall]
    exact isClosed_iInter fun j => isClosed_Icc.preimage (PiLp.continuous_apply 2 _ j)
  rw [cl.cthickening_eq_biUnion_closedBall (by norm_num : (0 : ℝ) ≤ 1)] at hz
  obtain ⟨x, hx, hr⟩ := mem_iUnion₂.mp hz
  apply cover z
  intro j
  have h := (PiLp.dist_apply_le z x j).trans (show dist z x ≤ 1 from hr)
  rw [Real.dist_eq, abs_le] at h
  exact ⟨by linarith [(hx j).1, h.1], by linarith [(hx j).2, h.2]⟩

end
end Lemmata.ThreeSpaceColorBounds.Spheres
