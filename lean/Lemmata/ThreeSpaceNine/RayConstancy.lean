module

public import Lemmata.ThreeSpaceNine.RaySegments
public import Lemmata.ThreeSpaceNine.PencilIntersections

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter Asymptotics
open scoped ENNReal NNReal Topology

/-- Two points in the same half-ray in the window agree on membership in
the distinguished class. -/
def rayAgreement (p : ℂ) (A Ω : Set ℂ) (s t u : ℝ) : Prop :=
  slopePoint p s t ∈ Ω → slopePoint p s u ∈ Ω → 0 < t*u →
    (slopePoint p s t ∈ A ↔ slopePoint p s u ∈ A)

private theorem measurable_rayAgreement {X : Type*} [MeasurableSpace X] {s t u : X → ℝ}
    (hs : Measurable s) (ht : Measurable t) (hu : Measurable u) (p : ℂ) {A Ω : Set ℂ}
    (hA : MeasurableSet A) (hΩ : MeasurableSet Ω) :
    MeasurableSet {x | rayAgreement p A Ω (s x) (t x) (u x)} := by
  have H (v : X → ℝ) (hv : Measurable v) : Measurable (fun x => slopePoint p (s x) (v x)) :=
    (continuous_slopePoint p).measurable.comp (hs.prodMk hv)
  exact ((H _ ht) hΩ).imp (((H _ hu) hΩ).imp ((measurableSet_lt measurable_const (ht.mul hu)).imp
    (((H _ ht) hA).iff ((H _ hu) hA))))

private theorem rayAgreement_symm {p : ℂ} {A Ω : Set ℂ} {s t u : ℝ}
    (h : rayAgreement p A Ω s t u) : rayAgreement p A Ω s u t :=
  fun hu ht hpos => (h ht hu (mul_comm t u ▸ hpos)).symm

/-- The order of the two radii is immaterial. Passing from fixed shifts
to almost every independent pair uses translation invariance and Fubini. -/
theorem rayAgreement_of_shifts {p : ℂ} {A Ω : Set ℂ} (hA : MeasurableSet A) (hΩ : MeasurableSet Ω)
    (H : ∀ τ > 0, ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), rayAgreement p A Ω x.1 x.2 (x.2+τ)) :
    ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ u ∂(volume : Measure ℝ),
      rayAgreement p A Ω s t u := by
  have hm : MeasurableSet {q : ℝ × (ℝ × ℝ) | 0 < q.1 →
      rayAgreement p A Ω q.2.1 q.2.2 (q.2.2+q.1)} :=
    (measurableSet_lt measurable_const measurable_fst).imp
      (measurable_rayAgreement (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
        ((measurable_snd.comp measurable_snd).add measurable_fst) p hA hΩ)
  have he : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), ∀ᵐ τ ∂(volume : Measure ℝ),
      0 < τ → rayAgreement p A Ω x.1 x.2 (x.2+τ) := by
    apply (ae_ae_comm hm).mp
    apply Eventually.of_forall
    intro τ
    by_cases h : 0 < τ
    · exact (H τ h).mono fun _ hz _ => hz
    · exact .of_forall fun _ h' => (h h').elim
  filter_upwards [ae_ae_of_ae_prod he] with s hs
  have hl : ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ u ∂(volume : Measure ℝ), t < u → rayAgreement p A Ω s t u := by
    filter_upwards [hs] with t ht
    filter_upwards [(measurePreserving_add_right volume (-t)).quasiMeasurePreserving.ae ht] with u hu htu
    simpa [add_comm,add_assoc] using hu (by linarith : 0 < u+(-t))
  have hs' := (ae_ae_comm ((measurableSet_lt measurable_fst measurable_snd).imp
    (measurable_rayAgreement measurable_const measurable_fst measurable_snd p hA hΩ))).mp hl
  filter_upwards [hl,hs'] with t ht ht'
  filter_upwards [ht,ht'] with u hu hu'
  rcases lt_trichotomy t u with hh | rfl | hh
  · exact hu hh
  · exact fun _ _ _ => Iff.rfl
  · exact rayAgreement_symm (hu' hh)

/-- A negligible interaction with the only other label on a positive
family of lines makes the distinguished label constant almost everywhere
on each half-ray in an open convex window. -/
theorem binary_ray_constancy (p : ℂ) {A C Ω : Set ℂ} {E : Set ℝ} (hA : MeasurableSet A)
    (hC : MeasurableSet C) (hE : MeasurableSet E) (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω)
    (hf : volume Ω ≠ ⊤) (hbin : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), slopePoint p x.1 x.2 ∈ Ω →
      x.1 ∈ E → slopePoint p x.1 x.2 ∈ A ∨ slopePoint p x.1 x.2 ∈ C)
    (hact : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), slopePoint p x.1 x.2 ∈ A → x.1 ∈ E)
    (hsmall : (fun r => (volume.prod volume).real (pairWindow A C Ω r)) =o[𝓝[>] (0:ℝ)] (fun r => r^3)) :
    ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ u ∂(volume : Measure ℝ),
      rayAgreement p A Ω s t u := by
  apply rayAgreement_of_shifts hA hΩ.measurableSet
  intro τ hτ
  filter_upwards [ae_fixed_ray_shift p hA hC hE hΩ hconv hf hbin hsmall hτ,hact,
    (radialShift_law τ).quasiMeasurePreserving.ae hact] with x hx h1 h2 hΩ1 hΩ2 hpos
  by_cases hs : x.1 ∈ E
  · exact hx hs hΩ1 hΩ2 hpos
  · exact iff_of_false (mt h1 hs) (mt h2 hs)

end Lemmata.ThreeSpaceNine
