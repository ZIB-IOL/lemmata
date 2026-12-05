module

public import Lemmata.ThreeSpaceNine.PairWindows
public import Lemmata.ThreeSpaceNine.StereoMeasure
public import Lemmata.ThreeSpaceColoring.WeakEdge

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter Asymptotics
open scoped ENNReal NNReal Topology

variable {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
    {D : Set X} {E A B : Set Y} {T : X → Y} {K : ℝ≥0∞} {L : ℝ}

/-- Domination of the image law and a Lipschitz bound control both factors
of a close-pair interaction in a chart. -/
theorem chart_pairWindow_le (hD : MeasurableSet D) (hE : MeasurableSet E)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hm : Measurable T) (hTE : MapsTo T D E)
    (hdom : (μ.restrict D).map T ≤ K • ν)
    (hL : 0 < L) (hlip : ∀ x ∈ D, ∀ y ∈ D, dist (T x) (T y) ≤ L*dist x y) (r : ℝ) :
    (μ.prod μ) (pairWindow (T ⁻¹' A) (T ⁻¹' B) D r) ≤ (K*K)*(ν.prod ν) (pairWindow A B E (L*r)) := by
  let S := pairWindow (T ⁻¹' A) (T ⁻¹' B) D r
  let H := pairWindow A B E (L*r)
  have hH : MeasurableSet H := measurableSet_pairWindow hA hB hE _
  have hsub : S ⊆ D ×ˢ D := fun z hz => ⟨hz.1.1.1,hz.1.2.1⟩
  have hmaps : S ⊆ Prod.map T T ⁻¹' H := fun z hz =>
    ⟨⟨⟨hTE hz.1.1.1,hz.1.1.2⟩,⟨hTE hz.1.2.1,hz.1.2.2⟩⟩,
      (hlip _ hz.1.1.1 _ hz.1.2.1).trans_lt (mul_lt_mul_of_pos_left hz.2 hL)⟩
  have hh := Measure.prod_mono hdom hdom
  calc
    _ = ((μ.restrict D).prod (μ.restrict D)) S := by
      rw [Measure.prod_restrict,Measure.restrict_apply' (hD.prod hD),inter_eq_left.mpr hsub]
    _ ≤ ((μ.restrict D).prod (μ.restrict D)) (Prod.map T T ⁻¹' H) := measure_mono hmaps
    _ = (((μ.restrict D).map T).prod ((μ.restrict D).map T)) H := by
      rw [Measure.map_prod_map _ _ hm hm,Measure.map_apply (hm.prodMap hm) hH]
    _ ≤ ((K • ν).prod (K • ν)) H := hh H
    _ = _ := by rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,Measure.smul_apply]; rfl

/-- A locally negligible cubic pair interaction remains negligible after
a chart with bounded image density and bounded metric distortion. -/
theorem chart_pairWindow_littleO (hD : MeasurableSet D) (hE : MeasurableSet E) (hfin : ν E ≠ ⊤)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hm : Measurable T) (hTE : MapsTo T D E)
    (hdom : (μ.restrict D).map T ≤ K • ν) (hk : K ≠ ⊤)
    (hL : 0 < L) (hlip : ∀ x ∈ D, ∀ y ∈ D, dist (T x) (T y) ≤ L*dist x y)
    (hsmall : (fun r => (ν.prod ν).real (pairWindow A B E r)) =o[𝓝[>] (0:ℝ)] (fun r => r^3)) :
    (fun r => (μ.prod μ).real (pairWindow (T ⁻¹' A) (T ⁻¹' B) D r)) =o[𝓝[>] (0:ℝ)] (fun r => r^3) := by
  have hlim : Tendsto (fun r : ℝ => L*r) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_id.const_mul L).continuousAt.tendsto : Tendsto (fun r : ℝ => L*r) (𝓝[>] 0) (𝓝 (L*0))),
      (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).mono fun r hr => mul_pos hL hr⟩
  have H := ((hsmall.comp_tendsto hlim).trans_isBigO (by
    simpa only [Function.comp_def,mul_pow] using isBigO_const_mul_self (L^3) (fun r : ℝ => r^3) (𝓝[>] 0))).const_mul_left (K*K).toReal
  apply IsLittleO.of_bound
  intro ε hε
  filter_upwards [H.bound hε] with r hr
  have hfin' : (ν.prod ν) (pairWindow A B E (L*r)) ≠ ⊤ :=
    ((measure_mono (show pairWindow A B E (L*r) ⊆ E ×ˢ E from fun _ hz => ⟨hz.1.1.1,hz.1.2.1⟩)).trans_lt
      (by rw [Measure.prod_prod]; exact (ENNReal.mul_ne_top hfin hfin).lt_top)).ne
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hk hk) hfin')
    (chart_pairWindow_le hD hE hA hB hm hTE hdom hL hlip r)
  apply (le_trans _ hr)
  change ‖(μ.prod μ).real _‖ ≤ ‖(K*K).toReal*(ν.prod ν).real _‖
  rw [Real.norm_of_nonneg measureReal_nonneg,Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg measureReal_nonneg)]
  rwa [ENNReal.toReal_mul] at hb

/-- The stereographic chart in any frame transfers a negligible spherical
interaction to each bounded planar disk mapping into its spherical region. -/
theorem projected_pairWindow_littleO (V : FrameGroup) {D : Set ℂ} (hD : MeasurableSet D)
    {R : ℝ} (hR : 0 ≤ R) (hd : D ⊆ closedBall (0:ℂ) R) {E A B : Set UnitSphere}
    (hE : MeasurableSet E) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hTE : MapsTo (fun z => rotate V (fromPlane z)) D E)
    (hsmall : (fun r => (surface.prod surface).real (pairWindow A B E r)) =o[𝓝[>] (0:ℝ)] (fun r => r^3)) :
    let T := fun z => rotate V (fromPlane z)
    (fun r => (volume.prod volume).real (pairWindow (T ⁻¹' A) (T ⁻¹' B) D r)) =o[𝓝[>] (0:ℝ)] (fun r => r^3) := by
  intro T
  have hr := (measurePreserving_rotate V).measurable
  have hm := continuous_fromPlane.measurable
  have H := Measure.map_mono (f := fromPlane) (Measure.restrict_mono_set (μ := (volume : Measure ℂ)) hd) hm
  have H' := Measure.map_mono (f := rotate V) (H.trans (fromPlane_disk_domination R hR)) hr
  rw [Measure.map_map hr hm,Measure.map_smul,(measurePreserving_rotate V).map_eq] at H' <;> try exact hr.aemeasurable
  exact chart_pairWindow_littleO hD hE (measure_ne_top surface E) hA hB (hr.comp hm) hTE H' ENNReal.ofReal_ne_top
    (by norm_num : (0:ℝ) < 2) (fun x _ y _ => (dist_rotate ..).le.trans (lipschitz_fromPlane.dist_le_mul x y)) hsmall

end Lemmata.ThreeSpaceNine
