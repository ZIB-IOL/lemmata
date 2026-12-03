module

public import Lemmata.ThreeSpaceColoring.SphericalCoordinates
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Absolute continuity of the height after two unit-neighbor steps -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory MeasureTheory.Measure Metric Set Real Filter
open scoped ENNReal

/-- After two unit chords the polar inner product is an affine function of a cosine. -/
@[expose] noncomputable def twoStepHeight (t : AngularCircle) : ℝ := 1/4 + 3/4*Angle.cos t

theorem twoStepHeight_mem (t : AngularCircle) : twoStepHeight t ∈ Ioc (-1 : ℝ) 1 := by
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective t
  subst t
  change -1 < 1/4+3/4*cos r ∧ 1/4+3/4*cos r ≤ 1
  constructor <;> linarith [cos_le_one r, neg_one_le_cos r]

private theorem preimage_null_chart {f d : ℝ → ℝ} (hdm : Measurable d) (hm : Measurable f)
    {J : Set ℝ} (hJ : MeasurableSet J) (hinj : InjOn f J)
    (hd : ∀ x ∈ J, HasDerivAt f (d x) x) (hpos : ∀ x ∈ J, d x ≠ 0)
    {s : Set ℝ} (hs : MeasurableSet s) (hnull : volume s = 0) : volume (f ⁻¹' s ∩ J) = 0 := by
  let S := f ⁻¹' s ∩ J
  have hS : MeasurableSet S := (hs.preimage hm).inter hJ
  have H := lintegral_image_eq_lintegral_abs_deriv_mul hS
    (fun x hx => (hd x hx.2).hasDerivWithinAt) (hinj.mono inter_subset_right) (fun _ => 1)
  have hz : volume (f '' S) = 0 := measure_mono_null (by rintro _ ⟨x,hx,rfl⟩; exact hx.1) hnull
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul, mul_one, hz] at H
  have hzero := (lintegral_eq_zero_iff ((continuous_abs.measurable.comp hdm).ennreal_ofReal)).mp H.symm
  by_contra hn
  have : NeZero (volume.restrict S) := ⟨fun h => hn (Measure.restrict_eq_zero.mp h)⟩
  obtain ⟨x,hx,hx0⟩ := ((ae_restrict_mem (μ := volume) hS).and hzero).exists
  exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (hpos x hx.2))).ne' hx0

/-- The polar-height law of the two-step walk is absolutely continuous with
respect to the uniform height law. Its integrable endpoint singularities require
no pointwise bound on a density. -/
theorem twoStepHeight_ac : angleLaw.map twoStepHeight ≪ heightLaw := by
  have hc : Continuous twoStepHeight := continuous_const.add (continuous_const.mul Angle.continuous_cos)
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hs0
  let T := s ∩ Ioc (-1 : ℝ) 1
  have hT : MeasurableSet T := hs.inter measurableSet_Ioc
  have hnull : volume T = 0 := by
    simpa [heightLaw, Measure.smul_apply, Measure.restrict_apply hs, T] using hs0
  rw [Measure.map_apply hc.measurable hs]
  apply angleLaw_ac_volume
  rw [AddCircle.add_projection_respects_measure (2*π) (-π) (hs.preimage hc.measurable)]
  let f (t : ℝ) := 1/4 + 3/4*cos t
  let d (t : ℝ) := 3/4 * (-sin t)
  have hd (t) : HasDerivAt f (d t) t := ((Real.hasDerivAt_cos t).const_mul (3/4)).const_add (1/4)
  have hm : Measurable f := by dsimp [f]; fun_prop
  have hdm : Measurable d := by dsimp [d]; fun_prop
  have hinj : InjOn f (Icc 0 π) := by
    intro x hx y hy he
    apply strictAntiOn_cos.injOn hx hy
    dsimp [f] at he; linarith
  have hp := preimage_null_chart hdm hm (J := Ioo 0 π) measurableSet_Ioo
    (hinj.mono Ioo_subset_Icc_self) (fun t _ => hd t) (fun t ht => by
      exact mul_ne_zero (by norm_num) (neg_ne_zero.mpr (sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne')) hT hnull
  have hn := preimage_null_chart hdm hm (J := Ioo (-π) 0) measurableSet_Ioo (by
    intro x hx y hy he
    have he' : f (-x) = f (-y) := by simpa [f] using he
    have hxy := hinj (x₁ := -x) (x₂ := -y)
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ ⟨by linarith [hy.2], by linarith [hy.1]⟩ he'
    linarith) (fun t _ => hd t) (fun t ht => by
      exact mul_ne_zero (by norm_num) (neg_ne_zero.mpr (sin_neg_of_neg_of_neg_pi_lt ht.2 ht.1).ne)) hT hnull
  have hend : volume ({0,π} : Set ℝ) = 0 := ((finite_singleton π).insert 0).measure_zero volume
  apply measure_mono_null _ (measure_union_null (measure_union_null hn hp) hend)
  rintro t ⟨ht, ht'⟩
  have hft : f t ∈ T := ⟨ht, twoStepHeight_mem (t : AngularCircle)⟩
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · exact Or.inl (Or.inl ⟨hft, ht'.1, hneg⟩)
  · simp
  by_cases hπ : t = π
  · simp [hπ]
  · exact Or.inl (Or.inr ⟨hft,hpos, lt_of_le_of_ne (by linarith [ht'.2]) hπ⟩)

end Lemmata.ThreeSpaceColoring
