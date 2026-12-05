module

public import Lemmata.ThreeSpaceNine.ChordCharts
public import Lemmata.ThreeSpaceColoring.SphericalCompletion

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped ENNReal Topology RealInnerProductSpace

/-- Probability that a common small rotation carries a point into a given
Borel set. -/
@[expose] noncomputable def rotationFraction (A : Set UnitSphere) (n : ℕ) (u : UnitSphere) : ℝ :=
  (smallFrameLaw n).real ((fun U => rotate U u) ⁻¹' A)

theorem rotationFraction_eq_frameFraction {A : Set UnitSphere} (hA : MeasurableSet A) (n : ℕ)
    (u : UnitSphere) : rotationFraction A n u = frameFraction A (reciprocalRadius n) u := by
  rw [rotationFraction,smallFrameLaw,measureReal_ennreal_smul_apply,measureReal_restrict_apply
    (hA.preimage (measurePreserving_orbit u).measurable), ENNReal.toReal_inv]
  simp only [frameFraction,div_eq_inv_mul,measureReal_def]

/-- At fixed radius a rotation-averaged Borel indicator is continuous in the
point, even when the unsmoothed indicator jumps. -/
theorem continuous_rotationFraction {A : Set UnitSphere} (hA : MeasurableSet A) (n : ℕ) :
    Continuous (rotationFraction A n) := by
  let f : RealL2 surface := indicatorConstLp 2 hA (measure_ne_top _ _) 1
  let orbit (u : UnitSphere) : C(FrameGroup,UnitSphere) :=
    ⟨fun U => rotate U u,continuous_rotate.comp (continuous_id.prodMk continuous_const)⟩
  have ho : Continuous orbit := ContinuousMap.continuous_of_continuous_uncurry orbit
    (continuous_rotate.comp continuous_swap)
  let L (u : UnitSphere) := Lp.compMeasurePreserving _ (measurePreserving_orbit u) f
  have hL : Continuous L := (continuous_const (y := f)).compMeasurePreservingLp ho
    (fun u => measurePreserving_orbit u) (by norm_num)
  let B := closedBall (1 : FrameGroup) (reciprocalRadius n)
  let w : RealL2 frameLaw := indicatorConstLp 2 (s := B) measurableSet_closedBall (measure_ne_top _ _) 1
  have he (u) : rotationFraction A n u = ⟪w,L u⟫ / frameLaw.real B := by
    dsimp only [w]
    rw [rotationFraction_eq_frameFraction hA,L2.inner_indicatorConstLp_one]
    have ha := ((Lp.coeFn_compMeasurePreserving f (measurePreserving_orbit u)).trans
      ((measurePreserving_orbit u).quasiMeasurePreserving.ae_eq_comp (indicatorConstLp_coeFn (p := 2)
        (hs := hA) (hμs := measure_ne_top _ _) (c := (1:ℝ)))))
    change frameLaw.real (((fun U => rotate U u) ⁻¹' A) ∩ B) / frameLaw.real B = _
    rw [integral_congr_ae (ae_restrict_of_ae ha)]
    have heq : A.indicator (fun _ => (1:ℝ)) ∘ (fun U => rotate U u) =
        ((fun U => rotate U u) ⁻¹' A).indicator (fun _ => 1) := by
      ext U
      by_cases h : rotate U u ∈ A <;> simp [h]
    rw [heq, ← Pi.one_def, integral_indicator_one (hA.preimage (measurePreserving_orbit u).measurable),
      measureReal_restrict_apply (hA.preimage (measurePreserving_orbit u).measurable)]
  simp_rw [funext he]
  exact (continuous_const.inner hL).div_const _

/-- A point preserved in its own class by small rotations has vanishing
probability of landing outside the class. -/
theorem rotationFraction_compl_tendsto {A : Set UnitSphere} (hA : MeasurableSet A) (u : UnitSphere)
    (hu : Tendsto (fun n => frameFraction A (reciprocalRadius n) u) atTop (𝓝 1)) :
    Tendsto (fun n => rotationFraction Aᶜ n u) atTop (𝓝 0) := by
  have he (n) : rotationFraction Aᶜ n u = 1 - frameFraction A (reciprocalRadius n) u := by
    rw [← rotationFraction_eq_frameFraction hA]
    unfold rotationFraction
    rw [preimage_compl,measureReal_compl (hA.preimage (measurePreserving_orbit u).measurable),probReal_univ]
  simpa only [he,sub_self] using (tendsto_const_nhds (x := (1:ℝ))).sub hu

end Lemmata.ThreeSpaceNine
