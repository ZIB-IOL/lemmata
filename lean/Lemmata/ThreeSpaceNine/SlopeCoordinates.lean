module

public import Lemmata.ThreeSpaceNine.StereoPlane
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal NNReal Topology

/-- The area Jacobian in signed horizontal displacement and slope. -/
noncomputable def radialLaw : Measure ℝ := volume.withDensity fun t => ENNReal.ofReal |t|
instance : SigmaFinite radialLaw := by unfold radialLaw; infer_instance

/-- A point at signed horizontal displacement t on the line of slope s. -/
noncomputable def slopePoint (p : ℂ) (s t : ℝ) : ℂ := ⟨t,t*s⟩+p

theorem continuous_slopePoint (p : ℂ) : Continuous (Function.uncurry (slopePoint p)) :=
  (Complex.equivRealProdCLM.symm.continuous.comp (continuous_snd.prodMk (continuous_snd.mul continuous_fst))).add continuous_const

private theorem weighted_shear : MeasurePreserving (fun q : ℝ × ℝ => (q.1,q.1*q.2))
    (radialLaw.prod volume) (volume.prod volume) := by
  let f (q : ℝ × ℝ) := (q.1,q.1*q.2)
  have hm : Measurable f := measurable_fst.prodMk (measurable_fst.mul measurable_snd)
  refine ⟨hm,?_⟩
  ext A hA
  rw [Measure.map_apply hm hA,Measure.prod_apply (hm hA),Measure.prod_apply hA,radialLaw,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (measurable_measure_prodMk_left (hm hA))]
  apply lintegral_congr_ae
  filter_upwards [ae_ne (μ := (volume : Measure ℝ)) 0] with t ht
  have H := congrArg (fun m : Measure ℝ => m (Prod.mk t ⁻¹' A)) (Real.smul_map_volume_mul_left ht)
  change (ENNReal.ofReal |t| • Measure.map (fun x : ℝ => t*x) volume) (Prod.mk t ⁻¹' A) = _ at H
  rw [Measure.smul_apply,Measure.map_apply (show Measurable (fun x : ℝ => t*x) by fun_prop) (show MeasurableSet (Prod.mk t ⁻¹' A) from measurable_prodMk_left hA)] at H
  exact H

theorem slopePoint_law (p : ℂ) : MeasurePreserving (Function.uncurry (slopePoint p))
    (volume.prod radialLaw) volume :=
  (measurePreserving_add_right volume p).comp (Complex.volume_preserving_equiv_real_prod.symm.comp
    (weighted_shear.comp measurePreserving_swap))

noncomputable def lineMass (A : Set ℂ) (p : ℂ) (s : ℝ) : ℝ≥0∞ :=
  radialLaw ((slopePoint p s) ⁻¹' A)

theorem measurable_lineMass {A : Set ℂ} (ha : MeasurableSet A) (p : ℂ) : Measurable (lineMass A p) :=
  measurable_measure_prodMk_left ((continuous_slopePoint p).measurable ha)

theorem lintegral_lineMass {A : Set ℂ} (ha : MeasurableSet A) (p : ℂ) :
    ∫⁻ s, lineMass A p s = volume A := by
  rw [← (slopePoint_law p).measure_preimage ha.nullMeasurableSet,Measure.prod_apply ((slopePoint_law p).measurable ha)]
  rfl

noncomputable def lineProfile {k : ℕ} (A : Fin k → Set ℂ) (p : ℂ) (s : ℝ) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun i => lineMass (A i) p s ≠ 0

@[simp] theorem mem_lineProfile {k : ℕ} (A : Fin k → Set ℂ) (p : ℂ) (s : ℝ) (i : Fin k) :
    i ∈ lineProfile A p s ↔ lineMass (A i) p s ≠ 0 := by classical simp [lineProfile]

theorem measurable_lineProfile {k : ℕ} {A : Fin k → Set ℂ} (ha : ∀ i, MeasurableSet (A i)) (p : ℂ) :
    Measurable (lineProfile A p) := by
  apply measurable_finset_iff.mpr
  intro i
  simp only [mem_lineProfile]
  exact measurableSet_setOfPred.mp (measurableSet_eq_fun (measurable_lineMass (ha i) p) measurable_const).compl

/-- Almost every line point that actually has a label uses a member of its
line's positive-measure profile. -/
theorem ae_mem_lineProfile {k : ℕ} {A : Fin k → Set ℂ} (ha : ∀ i, MeasurableSet (A i)) (p : ℂ) :
    ∀ᵐ q ∂(volume.prod radialLaw), ∀ i, slopePoint p q.1 q.2 ∈ A i → i ∈ lineProfile A p q.1 := by
  apply ae_all_iff.mpr
  intro i
  apply (ae_prod_iff_ae_ae _).mpr
  · exact .of_forall fun s => by
      by_cases h : i ∈ lineProfile A p s
      · exact .of_forall fun _ _ => h
      · have hz := not_ne_iff.mp (mt (mem_lineProfile A p s i).mpr h)
        exact (measure_eq_zero_iff_ae_notMem.mp hz).mono fun _ ht hm => (ht hm).elim
  · convert! (((continuous_slopePoint p).measurable (ha i)).compl.union
      ((measurable_finset_mem i).comp ((measurable_lineProfile ha p).comp measurable_fst) |>
        measurableSet_setOfPred.mpr)) using 1
    ext q
    simp only [mem_union,mem_compl_iff,mem_preimage,mem_ofPred_eq,Function.comp_apply ]
    tauto

end Lemmata.ThreeSpaceNine
