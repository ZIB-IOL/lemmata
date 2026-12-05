module

public import Lemmata.ThreeSpaceNine.SlopeCoordinates
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal NNReal Topology

/-- Signed horizontal displacement from p to the intersection of its
slope-a line with the slope-b line through q. -/
noncomputable def crossParameter (p q : ℂ) (a b : ℝ) : ℝ :=
  ((q.im-p.im)-b*(q.re-p.re))/(a-b)

noncomputable def pencilIntersection (p q : ℂ) (a b : ℝ) : ℂ :=
  slopePoint p a (crossParameter p q a b)

theorem pencilIntersection_comm (p q : ℂ) {a b : ℝ} (h : a ≠ b) :
    pencilIntersection p q a b = pencilIntersection q p b a := by
  apply Complex.ext <;> simp only [pencilIntersection,slopePoint,Complex.add_re,Complex.add_im,crossParameter]
  all_goals field_simp [sub_ne_zero.mpr h,sub_ne_zero.mpr h.symm]; ring

theorem volume_ac_radial : (volume : Measure ℝ) ≪ radialLaw := by
  apply withDensity_absolutelyContinuous' (by fun_prop)
  filter_upwards [ae_ne (μ := (volume : Measure ℝ)) 0] with t ht
  exact ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr ht)

private theorem nonsingular_crossParameter (p q : ℂ) {a : ℝ} (h : q.im-p.im ≠ a*(q.re-p.re)) :
    QuasiMeasurePreserving (crossParameter p q a) volume radialLaw := by
  let dx := q.re-p.re
  let dy := q.im-p.im
  let f := crossParameter p q a
  let g (t : ℝ) := (dy-a*t)/(dx-t)
  have hm : Measurable f := by unfold f crossParameter; fun_prop
  refine ⟨hm,Measure.AbsolutelyContinuous.trans ?_ volume_ac_radial⟩
  apply Measure.AbsolutelyContinuous.mk
  intro S hs hz
  rw [Measure.map_apply hm hs]
  have hg : DifferentiableOn ℝ g (S \ {dx}) := by
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    unfold g
    fun_prop (disch := exact sub_ne_zero.mpr (Ne.symm hx.2))
  have hg0 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hg (measure_mono_null sdiff_subset hz)
  apply measure_mono_null _ (measure_union_null (measure_singleton a) hg0)
  intro b hb
  by_cases hab : a=b
  · exact Or.inl (mem_singleton_iff.mpr hab.symm)
  · have H : f b * (a-b) = dy-b*dx := div_mul_cancel₀ _ (sub_ne_zero.mpr hab)
    have hne : f b ≠ dx := by intro hf; rw [hf] at H; apply h; change dy = a*dx; linarith
    have hg' : g (f b) = b := by
      apply (div_eq_iff (sub_ne_zero.mpr hne.symm)).mpr; linarith
    exact Or.inr ⟨f b,⟨hb,hne⟩,hg'⟩

private theorem ae_not_baseline {p q : ℂ} (h : p ≠ q) :
    ∀ᵐ a ∂(volume : Measure ℝ), q.im-p.im ≠ a*(q.re-p.re) := by
  by_cases hx : q.re-p.re=0
  · exact .of_forall fun a ha => h (Complex.ext (by linarith) (by rwa [hx,mul_zero,sub_eq_zero,eq_comm] at ha))
  · filter_upwards [ae_ne (μ := (volume : Measure ℝ)) ((q.im-p.im)/(q.re-p.re))] with a ha he
    exact ha ((eq_div_iff hx).mpr he.symm)

theorem nonsingular_pencil_coordinates {p q : ℂ} (h : p ≠ q) :
    QuasiMeasurePreserving (fun z : ℝ × ℝ => (z.1,crossParameter p q z.1 z.2))
      (volume.prod volume) (volume.prod radialLaw) := by
  let f (z : ℝ × ℝ) := (z.1,crossParameter p q z.1 z.2)
  have hm : Measurable f := by unfold f crossParameter; fun_prop
  refine ⟨hm,Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_⟩
  rw [Measure.map_apply hm hS,measure_eq_zero_iff_ae_notMem]
  have H := ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.mp h0)
  apply (ae_prod_iff_ae_ae (hm hS).compl).mpr
  filter_upwards [H,ae_not_baseline h] with a ha hreg
  exact (nonsingular_crossParameter p q hreg).ae ha

/-- At almost every pair of slopes the intersection point, when it lies
in the covered region, supplies a common label to the two line profiles. -/
theorem profiles_meet_at_intersection {k : ℕ} {A : Fin k → Set ℂ} (hm : ∀ i, MeasurableSet (A i))
    {D : Set ℂ} (hcover : ∀ᵐ u ∂(volume : Measure ℂ), u ∈ D → ∃ i, u ∈ A i)
    {p q : ℂ} (h : p ≠ q) :
    ∀ᵐ z ∂((volume : Measure ℝ).prod volume), pencilIntersection p q z.1 z.2 ∈ D →
      ¬ Disjoint (lineProfile A p z.1) (lineProfile A q z.2) := by
  have H₁ := (nonsingular_pencil_coordinates h).ae (ae_mem_lineProfile hm p)
  have H₂ := measurePreserving_swap.quasiMeasurePreserving.ae
    ((nonsingular_pencil_coordinates h.symm).ae (ae_mem_lineProfile hm q))
  have H₃ := (nonsingular_pencil_coordinates h).ae ((slopePoint_law p).quasiMeasurePreserving.ae hcover)
  have H₄ : ∀ᵐ z ∂((volume : Measure ℝ).prod volume), z.1 ≠ z.2 := by
    apply (ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
    exact .of_forall fun a => (ae_ne (μ := (volume : Measure ℝ)) a).mono fun _ hb => hb.symm
  filter_upwards [H₁,H₂,H₃,H₄] with z h1 h2 h3 h4 hmem hd
  obtain ⟨i,hi⟩ := h3 hmem
  apply Finset.disjoint_left.mp hd (h1 i hi)
  apply h2 i
  change pencilIntersection q p z.2 z.1 ∈ A i
  rwa [← pencilIntersection_comm p q h4]

end Lemmata.ThreeSpaceNine
