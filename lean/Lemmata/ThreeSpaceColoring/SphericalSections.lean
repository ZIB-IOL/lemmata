module

public import Lemmata.ThreeSpaceColoring.ColorClasses
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Restriction to almost every translate of the unit sphere -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped ENNReal

abbrev UnitSphere := sphere (0 : Space) 1

/-- Normalized angular measure obtained from three-dimensional volume by radial projection. -/
@[expose] noncomputable def surface : Measure UnitSphere :=
  let σ := (volume : Measure Space).toSphere
  (σ univ)⁻¹ • σ

instance : IsProbabilityMeasure surface := by
  let σ := (volume : Measure Space).toSphere
  have hn : σ univ ≠ 0 := measure_univ_ne_zero.mpr (by simp [σ])
  refine ⟨?_⟩
  change ((σ univ)⁻¹ • σ) univ = 1
  simpa only [Measure.smul_apply, smul_eq_mul] using
    (ENNReal.inv_mul_cancel hn (measure_ne_top σ univ))

/-- The color visible in a direction from a given center. -/
@[expose] def sectionClass (A : Set Space) (x : Space) : Set UnitSphere :=
  {u | x + (u : Space) ∈ A}

theorem measurableSet_sectionClass {A : Set Space} (hA : MeasurableSet A) (x : Space) :
    MeasurableSet (sectionClass A x) :=
  hA.preimage (measurable_const.add measurable_subtype_coe)

/-- Spatial null sets miss almost every direction for almost every center. -/
theorem ColorClasses.ae_cover_sections {k : ℕ} (C : ColorClasses k) :
    ∀ᵐ x ∂volume, ∀ᵐ u ∂surface, ∃ i, u ∈ sectionClass (C.carrier i) x := by
  apply (ae_ae_comm ?_).mpr
  · apply Eventually.of_forall
    intro u
    exact (eventually_add_right_iff volume (u : Space)).mpr C.cover
  · change MeasurableSet {q : Space × UnitSphere | ∃ i, q.1 + (q.2 : Space) ∈ C.carrier i}
    simp_rw [ofPred_exists]
    exact MeasurableSet.iUnion fun i => (C.measurable i).preimage
      (measurable_fst.add (measurable_subtype_coe.comp measurable_snd))

/-- Unit-distance independence survives restriction at every center. -/
theorem ColorClasses.section_independent {k : ℕ} (C : ColorClasses k) (x : Space) (i : Fin k)
    (u v : UnitSphere) (hu : u ∈ sectionClass (C.carrier i) x)
    (hv : v ∈ sectionClass (C.carrier i) x) : dist u v ≠ 1 := by
  intro h
  change dist (u : Space) (v : Space) = 1 at h
  exact C.independent i _ hu _ hv (by simpa using h)

@[expose] noncomputable def sphereAverage (A : Set Space) (x : Space) : ℝ :=
  surface.real (sectionClass A x)

/-- A proper color has zero spherical average at each of its own points. -/
theorem ColorClasses.sphereAverage_eq_zero {k : ℕ} (C : ColorClasses k) {x : Space}
    {i : Fin k} (hx : x ∈ C.carrier i) : sphereAverage (C.carrier i) x = 0 := by
  have he : sectionClass (C.carrier i) x = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun u hu => C.independent i x hx _ hu ?_
    simp [dist_eq_norm]
  simp [sphereAverage, he]

theorem measurable_sphereAverage {A : Set Space} (hA : MeasurableSet A) :
    Measurable (sphereAverage A) :=
  (measurable_measure_prodMk_left (ν := surface)
    (hA.preimage (measurable_fst.add (measurable_subtype_coe.comp measurable_snd)))).ennreal_toReal

theorem sphereAverage_nonneg (A : Set Space) (x : Space) : 0 ≤ sphereAverage A x :=
  measureReal_nonneg

theorem sphereAverage_le_one (A : Set Space) (x : Space) : sphereAverage A x ≤ 1 := by
  simpa [sphereAverage, measureReal_def] using
    (measureReal_mono (μ := surface) (subset_univ (sectionClass A x)))

/-- Quantitative spherical exclusion as required by the ambient argument. -/
@[expose] def UniformSphereExclusion : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ A : Fin 7 → Set UnitSphere,
    (∀ i, MeasurableSet (A i)) → Pairwise (Function.onFun Disjoint A) →
    (∀ᵐ u ∂surface, ∃ i, u ∈ A i) →
    (∀ i, ∀ u ∈ A i, ∀ v ∈ A i, dist u v ≠ 1) →
    ∀ i j l, i ≠ j → i ≠ l → j ≠ l → η ≤ surface.real (A i) + surface.real (A j) + surface.real (A l)

theorem ae_sphereAverage_triples (h : UniformSphereExclusion) (C : ColorClasses 7) :
    ∃ η : ℝ, 0 < η ∧ ∀ᵐ x ∂volume, ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      η ≤ sphereAverage (C.carrier i) x + sphereAverage (C.carrier j) x + sphereAverage (C.carrier l) x := by
  obtain ⟨η, hη, hall⟩ := h
  refine ⟨η, hη, ?_⟩
  filter_upwards [C.ae_cover_sections] with x hx
  exact hall (fun i => sectionClass (C.carrier i) x) (fun i => measurableSet_sectionClass (C.measurable i) x)
    (fun i j hij => (C.disjoint hij).preimage _) hx
    (fun i u hu v hv => C.section_independent x i u v hu hv)

end Lemmata.ThreeSpaceColoring
