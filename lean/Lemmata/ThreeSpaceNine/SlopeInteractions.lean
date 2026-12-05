module

public import Lemmata.ThreeSpaceNine.ChartInteractions
public import Lemmata.ThreeSpaceNine.SlopeCoordinates

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter Asymptotics
open scoped ENNReal NNReal Topology

theorem volume_strip_le_radial {c : ℝ} (hc : 0 < c) :
    (volume : Measure ℝ).restrict {t | c ≤ |t|} ≤ ENNReal.ofReal c⁻¹ • radialLaw := by
  let S := {t : ℝ | c ≤ |t|}
  have hm : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  rw [← withDensity_indicator_one hm,radialLaw,← withDensity_smul _ (by fun_prop)]
  apply withDensity_mono
  apply Eventually.of_forall
  intro t
  by_cases ht : t ∈ S
  · rw [indicator_of_mem ht]
    change 1 ≤ ENNReal.ofReal c⁻¹ * ENNReal.ofReal |t|
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal

    calc 1 = c⁻¹*c := (inv_mul_cancel₀ hc.ne').symm
         _ ≤ _ := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hc.le)
  · rw [indicator_of_notMem ht]; exact bot_le

theorem slopePoint_domination (p : ℂ) {c : ℝ} (hc : 0 < c) {D : Set (ℝ × ℝ)}
    (hd : ∀ x ∈ D, c ≤ |x.2|) :
    ((volume : Measure (ℝ × ℝ)).restrict D).map (Function.uncurry (slopePoint p)) ≤
      ENNReal.ofReal c⁻¹ • volume := by
  let T := Function.uncurry (slopePoint p)
  let S := {t : ℝ | c ≤ |t|}
  have hm := (slopePoint_law p).measurable
  have H := Measure.restrict_mono_set (μ := (volume : Measure ℝ).prod volume)
    (show D ⊆ univ ×ˢ S from fun x hx => ⟨mem_univ _,hd x hx⟩)
  rw [← Measure.prod_restrict,Measure.restrict_univ] at H
  have H' := H.trans (Measure.prod_mono (le_refl _) (volume_strip_le_radial hc))
  rw [Measure.prod_smul_right] at H'
  have HH := Measure.map_mono (f := T) H' hm
  change (((volume : Measure ℝ).prod volume).restrict D).map T ≤ _
  simpa only [T,Measure.map_smul _ hm.aemeasurable,(slopePoint_law p).map_eq] using HH

theorem slopePoint_dist_le (p : ℂ) {R : ℝ} (hR : 0 ≤ R) {x y : ℝ × ℝ}
    (hx : |x.1| ≤ R) (hy : |y.2| ≤ R) :
    dist (slopePoint p x.1 x.2) (slopePoint p y.1 y.2) ≤ (1+2*R)*dist x y := by
  have h₁ : |x.1-y.1| ≤ dist x y := (le_max_left _ _ : dist x.1 y.1 ≤ max _ (dist x.2 y.2))
  have h₂ : |x.2-y.2| ≤ dist x y := (le_max_right _ _ : dist x.2 y.2 ≤ max (dist x.1 y.1) _)
  rw [slopePoint,slopePoint,dist_add_right,Complex.dist_eq]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re,Complex.sub_im]
  have hid : x.2*x.1-y.2*y.1 = (x.2-y.2)*x.1 + y.2*(x.1-y.1) := by ring
  calc
    _ ≤ |x.2-y.2| + (|(x.2-y.2)*x.1| + |y.2*(x.1-y.1)|) := by rw [hid]; gcongr; exact abs_add_le ..
    _ ≤ dist x y + (dist x y*R+R*dist x y) := by rw [abs_mul,abs_mul]; gcongr
    _ = _ := by ring

/-- On bounded slope boxes away from the pole, the cubic planar interaction
bound transfers to unweighted slope and signed displacement coordinates. -/
theorem slope_pairWindow_littleO (p : ℂ) {D : Set (ℝ × ℝ)} {Ω A C : Set ℂ}
    (hD : MeasurableSet D) (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ⊤)
    (hA : MeasurableSet A) (hC : MeasurableSet C)
    (hmap : MapsTo (Function.uncurry (slopePoint p)) D Ω) {R c : ℝ} (hR : 0 ≤ R) (hc : 0 < c)
    (hd : ∀ x ∈ D, |x.1| ≤ R ∧ |x.2| ≤ R ∧ c ≤ |x.2|)
    (hsmall : (fun r => (volume.prod volume).real (pairWindow A C Ω r)) =o[𝓝[>] (0:ℝ)] (fun r => r^3)) :
    let T := Function.uncurry (slopePoint p)
    (fun r => (volume.prod volume).real (pairWindow (T ⁻¹' A) (T ⁻¹' C) D r)) =o[𝓝[>] (0:ℝ)] (fun r => r^3) := by
  exact chart_pairWindow_littleO hD hΩ hfin hA hC (slopePoint_law p).measurable hmap
    (slopePoint_domination p hc (fun x hx => (hd x hx).2.2)) ENNReal.ofReal_ne_top
    (by positivity : 0 < 1+2*R)
    (fun x hx y hy => slopePoint_dist_le p hR (hd x hx).1 (hd y hy).2.1) hsmall

end Lemmata.ThreeSpaceNine
