module

public import Lemmata.ThreeSpaceNine.HaarChords
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Metric Filter Set MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ENNReal RealInnerProductSpace Topology

/-- Points with an open neighborhood on which the set has full measure. -/
noncomputable def essentialInterior {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X) (A : Set X) : Set X :=
  (μ.restrict Aᶜ).supportᶜ

theorem isOpen_essentialInterior {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X) (A : Set X) :
    IsOpen (essentialInterior μ A) := Measure.isOpen_compl_support

theorem ae_mem_of_essentialInterior {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [SecondCountableTopology X] [OpensMeasurableSpace X] (μ : Measure X) (A : Set X) :
    ∀ᵐ x ∂μ, x ∈ essentialInterior μ A → x ∈ A := by
  have H := Measure.measure_compl_support (μ := μ.restrict Aᶜ)
  rw [Measure.restrict_apply Measure.isOpen_compl_support.measurableSet] at H
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp H] with x hx he
  by_contra hn
  exact hx ⟨he,hn⟩

theorem mem_essentialInterior_of_mem_open {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {A O : Set X} (ho : IsOpen O) {x : X} (hx : x ∈ O)
    (h : ∀ᵐ y ∂μ, y ∈ O → y ∈ A) : x ∈ essentialInterior μ A := by
  apply Measure.subset_compl_support_of_isOpen ho _ hx
  rw [Measure.restrict_apply ho.measurableSet]
  exact measure_eq_zero_iff_ae_notMem.mpr (h.mono fun y hy hmem => hmem.2 (hy hmem.1))

/-- The locally full part of a spherical independent class is pointwise independent. -/
theorem independent_essentialInterior (A : Set UnitSphere)
    (hi : ∀ u ∈ A, ∀ v ∈ A, dist u v ≠ 1) {u v : UnitSphere}
    (hu : u ∈ essentialInterior surface A) (hv : v ∈ essentialInterior surface A) : dist u v ≠ 1 := by
  have hc (z : UnitSphere) : Continuous (fun U : FrameGroup => rotate U z) := continuous_rotate.comp
    (continuous_id.prodMk continuous_const)
  let O := (fun U => rotate U u) ⁻¹' essentialInterior surface A ∩ (fun U => rotate U v) ⁻¹' essentialInterior surface A
  have ho : IsOpen O := ((isOpen_essentialInterior ..).preimage (hc u)).inter ((isOpen_essentialInterior ..).preimage (hc v))
  have hm : 0 < frameLaw O := ho.measure_pos _ ⟨1,hu,hv⟩
  have H (z : UnitSphere) := (measurePreserving_orbit z).quasiMeasurePreserving.ae (ae_mem_of_essentialInterior surface A)
  obtain ⟨U,hU,hg⟩ := exists_mem_of_measure_ne_zero_of_ae hm.ne' (ae_restrict_of_ae ((H u).and (H v)))
  exact (dist_rotate U u v) ▸ hi _ (hg.1 hU.1) _ (hg.2 hU.2)

private theorem norm_latitudeRadius_sq {b : ℝ} (hb : b ∈ Ioo (-1:ℝ) 1) :
    0 < 1-b^2 := by nlinarith [mul_pos (sub_pos.mpr hb.2) (show 0 < 1+b by linarith [hb.1])]

theorem latitude_injective_at {b : ℝ} (hb : b ∈ Ioo (-1:ℝ) 1) : Function.Injective (latitude b) := by
  intro t s he
  have H := inner_latitudes b b t s
  rw [he,real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp (latitude_mem (Ioo_subset_Icc_self hb) s)] at H
  have hr : latitudeRadius b * latitudeRadius b = 1-b^2 := by
    rw [← sq,latitudeRadius,sq_sqrt (norm_latitudeRadius_sq hb).le]
  rw [hr] at H
  have h : Angle.cos (t-s) = Angle.cos (0:Angle) := by
    rw [Angle.cos_zero]
    apply mul_left_cancel₀ (norm_latitudeRadius_sq hb).ne'
    linarith
  apply sub_eq_zero.mp
  rcases Angle.cos_eq_iff_eq_or_eq_neg.mp h with h | h
  · exact h
  · exact h.trans (neg_zero : -(0:Angle) = 0)

noncomputable def sphericalCoordinates (u : UnitSphere) : ℝ × AngularCircle := ((u:Space) 2,longitude u)

theorem measurable_sphericalCoordinates : Measurable sphericalCoordinates :=
  (by fun_prop : Measurable (fun u : UnitSphere => (u:Space) 2)).prodMk measurable_longitude

theorem coordinates_latitude {b : ℝ} (hb : b ∈ Ioo (-1:ℝ) 1) (t : AngularCircle) :
    sphericalCoordinates (sphereLatitude (b,t)) = (b,t) := by
  have he : (sphereLatitude (b,t):Space) = latitude b t := by
    change latitude (max (-1:ℝ) (min 1 b)) t = latitude b t
    rw [min_eq_right hb.2.le,max_eq_right hb.1.le]
  have hh : ((sphereLatitude (b,t):Space) 2) = b := he ▸ rfl
  apply Prod.ext hh
  apply latitude_injective_at hb
  have h := latitude_height_longitude (sphereLatitude (b,t))
  rwa [hh,he] at h

theorem sphericalCoordinates_law : MeasurePreserving sphericalCoordinates surface (heightLaw.prod angleLaw) := by
  refine ⟨measurable_sphericalCoordinates,?_⟩
  rw [← sphereLatitude_law.map_eq,Measure.map_map measurable_sphericalCoordinates continuous_sphereLatitude.measurable]
  have he : sphericalCoordinates ∘ sphereLatitude =ᵐ[heightLaw.prod angleLaw] id :=
    ((measurePreserving_fst (μ := heightLaw) (ν := angleLaw)).quasiMeasurePreserving.ae heightLaw_interior).mono
      fun p hp => coordinates_latitude hp p.2
  rw [Measure.map_congr he,Measure.map_id]

theorem continuousAt_sphericalCoordinates {u : UnitSphere} (h : (u:Space) 2 ∈ Ioo (-1:ℝ) 1) :
    ContinuousAt sphericalCoordinates u := by
  have hc : Continuous (fun v : UnitSphere => (⟨(v:Space) 0,(v:Space) 1⟩ : ℂ)) := by
    simp_rw [Complex.mk_eq_add_mul_I]; fun_prop
  have hn : (⟨(u:Space) 0,(u:Space) 1⟩ : ℂ) ≠ 0 := by
    intro he
    have H := EuclideanSpace.real_norm_sq_eq (u:Space)
    rw [mem_sphere_zero_iff_norm.mp u.prop,Fin.sum_univ_three] at H
    have hx := congrArg Complex.re he
    have hy := congrArg Complex.im he
    change (u:Space) 0 = 0 at hx
    change (u:Space) 1 = 0 at hy
    simp only [hx,hy,zero_pow (by decide : 2 ≠ 0),zero_add,one_pow] at H
    linarith [norm_latitudeRadius_sq h]
  let f (v : UnitSphere) : ℂ := ⟨(v:Space) 0,(v:Space) 1⟩
  have ha : ContinuousAt (((↑) : ℝ → Angle) ∘ Complex.arg) (f u) := Complex.continuousAt_arg_coe_angle hn
  have hl : ContinuousAt longitude u := ha.comp (show ContinuousAt f u from hc.continuousAt)
  exact (by fun_prop : ContinuousAt (fun v : UnitSphere => (v:Space) 2) u).prodMk hl

end Lemmata.ThreeSpaceNine
