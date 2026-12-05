module

public import Lemmata.ThreeSpaceNine.TwoPencilRigidity

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal NNReal Topology

private theorem ae_transverse_slope {p q : ℂ} (hpq : p ≠ q) :
    ∀ᵐ s ∂(volume : Measure ℝ), (p.re-q.re)*s-(p.im-q.im) ≠ 0 := by
  by_cases hx : p.re-q.re = 0
  · exact .of_forall fun s he => hpq (Complex.ext (sub_eq_zero.mp hx) (by rw [hx] at he; linarith))
  · filter_upwards [ae_ne (μ := (volume : Measure ℝ)) ((p.im-q.im)/(p.re-q.re))] with s hs he
    exact hs ((eq_div_iff hx).mpr (by linarith))

private theorem det_slope (p q : ℂ) (s t : ℝ) :
    detPlane (p-q) (slopePoint p s t-p) = t*((p.re-q.re)*s-(p.im-q.im)) := by
  simp [slopePoint,detPlane]; ring

private theorem ae_off_baseline {p q : ℂ} (hne : p ≠ q) :
    ∀ᵐ z ∂(volume : Measure ℂ), detPlane (p-q) (z-p) ≠ 0 := by
  have hm : Continuous (fun z => detPlane (p-q) (z-p)) := (continuous_detPlane_right (p-q)).comp (continuous_id.sub continuous_const)
  have hP : MeasurableSet {z : ℂ | detPlane (p-q) (z-p) ≠ 0} := (isOpen_ne_fun hm continuous_const).measurableSet
  rw [← (slopePoint_law p).map_eq,ae_map_iff (slopePoint_law p).measurable.aemeasurable hP]
  apply (ae_prod_iff_ae_ae ((slopePoint_law p).measurable hP)).mpr
  filter_upwards [ae_transverse_slope hne] with s hs
  apply (withDensity_absolutelyContinuous (volume : Measure ℝ) _).ae_le
  filter_upwards [ae_ne (μ := (volume : Measure ℝ)) 0] with t ht
  exact det_slope p q s t ▸ mul_ne_zero ht hs

private def halfWindow (Ω : Set ℂ) (p q : ℂ) (d : ℝ) := Ω ∩ {z | 0 < d*detPlane (p-q) (z-p)}

private theorem convex_halfWindow {Ω : Set ℂ} (hΩ : Convex ℝ Ω) (p q : ℂ) (d : ℝ) :
    Convex ℝ (halfWindow Ω p q d) := by
  apply hΩ.inter
  intro x hx y hy a b ha hb hab
  change 0 < d*detPlane (p-q) (a • x+b • y-p)
  have he : d*detPlane (p-q) (a • x+b • y-p) =
      a*(d*detPlane (p-q) (x-p))+b*(d*detPlane (p-q) (y-p)) := by
    rw [show b=1-a by linarith]
    simp [detPlane,Complex.real_smul]; ring
  rw [he]
  change 0 < d*detPlane (p-q) (x-p) at hx
  change 0 < d*detPlane (p-q) (y-p) at hy
  rcases ha.eq_or_lt with rfl | ha'
  · simpa [show b=1 by linarith] using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)

private theorem halfWindow_hits_line {Ω : Set ℂ} (ho : IsOpen Ω) {p q : ℂ} (hp : p ∈ Ω)
    {d s : ℝ} (hd : d ≠ 0) (hs : (p.re-q.re)*s-(p.im-q.im) ≠ 0) :
    radialLaw ((slopePoint p s) ⁻¹' halfWindow Ω p q d) ≠ 0 := by
  let v := d*((p.re-q.re)*s-(p.im-q.im))
  have hv : v ≠ 0 := mul_ne_zero hd hs
  have ht : Continuous (slopePoint p s) := (continuous_slopePoint p).comp (continuous_const.prodMk continuous_id)
  have h0 : slopePoint p s 0 ∈ Ω := by simpa [slopePoint,show (⟨0,0⟩:ℂ)=0 from rfl] using hp
  have hnear := (ho.preimage ht).mem_nhds h0
  have hex : ∃ t, slopePoint p s t ∈ Ω ∧ 0 < t*v := by
    rcases lt_or_gt_of_ne hv with hneg | hpos
    · obtain ⟨t,htΩ,htsign⟩ := ((show ∀ᶠ t in 𝓝[<] (0:ℝ), slopePoint p s t ∈ Ω from mem_nhdsWithin_of_mem_nhds hnear).and self_mem_nhdsWithin).exists
      exact ⟨t,htΩ,mul_pos_of_neg_of_neg htsign hneg⟩
    · obtain ⟨t,htΩ,htsign⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), slopePoint p s t ∈ Ω from mem_nhdsWithin_of_mem_nhds hnear).and self_mem_nhdsWithin).exists
      exact ⟨t,htΩ,mul_pos htsign hpos⟩
  intro hz
  have h := volume_ac_radial hz
  have he : (slopePoint p s) ⁻¹' halfWindow Ω p q d = (slopePoint p s) ⁻¹' Ω ∩ {t | 0 < t*v} := by
    ext t
    change (_ ∧ 0 < d*detPlane (p-q) (slopePoint p s t-p)) ↔ (_ ∧ 0 < t*v)
    rw [det_slope]; unfold v; ring_nf; rfl
  rw [he] at h
  exact ((ho.preimage ht).inter (isOpen_lt continuous_const (continuous_id.mul continuous_const))).measure_ne_zero
    volume (by obtain ⟨t,ht1,ht2⟩ := hex; exact ⟨t,ht1,ht2⟩) h

/-- If a positive class is radially constant about two different centers,
almost every line through the first center meets it in positive length.
One open half of the convex window is occupied by the class almost everywhere. -/
theorem rayAgreement_forces_positive_lines {p q : ℂ} {A Ω : Set ℂ} (hne : p ≠ q) (hA : MeasurableSet A)
    (ho : IsOpen Ω) (hc : Convex ℝ Ω) (hp : p ∈ Ω) (hpos : volume (A ∩ Ω) ≠ 0)
    (hr : ∀ b ∈ ({p,q} : Set ℂ), ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ t ∂(volume : Measure ℝ),
      ∀ᵐ u ∂(volume : Measure ℝ), rayAgreement b A Ω s t u) :
    ∀ᵐ s ∂(volume : Measure ℝ), lineMass A p s ≠ 0 := by
  obtain ⟨z,hz,hden,hreg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (ae_restrict_of_ae ((ae_planarDensityOne_iff hA).and (ae_off_baseline hne)))
  let d := detPlane (p-q) (z-p)
  let S := halfWindow Ω p q d
  have hzS : z ∈ S := ⟨hz.2,mul_self_pos.mpr hreg⟩
  have hass : ∀ᵐ w ∂(volume : Measure ℂ), w ∈ S → w ∈ A := by
    filter_upwards [ae_planarDensityOne_iff hA] with w hw hwS
    apply hw.mp
    apply (density_constant_two_pencils hA ho hr (convex_halfWindow hc p q d).isPreconnected
      inter_subset_left (fun x hx he => by simpa [halfWindow,he] using hx.2) hzS hwS).mp
    exact hden.mpr hz.1
  filter_upwards [ae_ae_of_ae_prod ((slopePoint_law p).quasiMeasurePreserving.ae hass),
    ae_transverse_slope hne] with s hs hS hn
  exact halfWindow_hits_line ho hp hreg hS (measure_mono_null_ae hs hn)

end Lemmata.ThreeSpaceNine
