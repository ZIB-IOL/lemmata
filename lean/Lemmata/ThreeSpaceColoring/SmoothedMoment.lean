module

public import Lemmata.ThreeSpaceColoring.Averaging
public import Lemmata.ThreeSpaceColoring.Oscillation
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul

/-! # Passing uniform translation estimates through ball averaging -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory MeasureTheory.Measure Metric Set Filter
open scoped ENNReal

private theorem integrable_unit_interval {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {g : X → ℝ} (hm : Measurable g) (hg : ∀ x, g x ∈ Icc 0 1) :
    Integrable g μ := Integrable.of_bound hm.aestronglyMeasurable 1
      (.of_forall fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (hg x).1] using (hg x).2)

private theorem square_unit {x : ℝ} (h : x ∈ Icc 0 1) : x^2 ∈ Icc (0 : ℝ) 1 :=
  ⟨sq_nonneg _, by nlinarith [mul_nonneg h.1 (sub_nonneg.mpr h.2)]⟩

private theorem product_unit {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    a * b ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg ha.1 hb.1, (mul_le_mul_of_nonneg_right ha.2 hb.1).trans (by simpa using hb.2)⟩

private theorem ballLaw_ae_mem (r : ℝ) : ∀ᵐ v ∂ballLaw r, v ∈ closedBall 0 r :=
  (ae_restrict_mem measurableSet_closedBall).filter_mono (Measure.ae_smul_measure_le _)

/-- Jensen and Fubini preserve a uniform bound for the translated second
moments. All averages are with respect to probability measures. -/
theorem smoothed_moment_le {A K : Set Space} (hA : MeasurableSet A)
    (hK : volume K ≠ ⊤) {r : ℝ} (hr : 0 < r) {g : Space → ℝ} (hm : Measurable g)
    (hg : ∀ x, g x ∈ Icc 0 1) {M : ℝ}
    (htrans : ∀ v ∈ closedBall (0 : Space) r, ∀ w ∈ closedBall (0 : Space) r,
      (∫ x in K, A.indicator (fun _ => (1 : ℝ)) (x+v) * g (x+w)^2) ≤ M) :
    (∫ x in K, ballDensity A r x * (smooth r g x)^2) ≤ M := by
  let := ballLaw_probability hr
  let μ := ballLaw r
  let ν := (volume : Measure Space).restrict K
  let : IsFiniteMeasure ν := ⟨by simpa [ν] using hK.lt_top⟩
  let a := A.indicator (fun _ => (1 : ℝ))
  have ha : Measurable a := measurable_const.indicator hA
  have ha' (x : Space) : a x ∈ Icc 0 1 := by
    classical
    by_cases h : x ∈ A <;> simp [a, h]
  let F (x : Space) (p : Space × Space) := a (x+p.1) * (g (x+p.2))^2
  have hFm : Measurable (Function.uncurry F) := by
    exact (ha.comp (measurable_fst.add (measurable_fst.comp measurable_snd))).mul
      ((hm.comp (measurable_fst.add (measurable_snd.comp measurable_snd))).pow_const 2)
  have hF : Integrable (Function.uncurry F) (ν.prod (μ.prod μ)) :=
    integrable_unit_interval hFm (fun q => product_unit (ha' _) (square_unit (hg _)))
  have hb (x : Space) : smooth r g x ∈ Icc 0 1 := by
    refine ⟨integral_nonneg (fun _ => (hg _).1), ?_⟩
    simpa [smooth] using integral_mono
      (integrable_unit_interval (μ := μ) (hm.comp (measurable_const.add measurable_id))
        (fun v => hg (x+v))) (integrable_const 1) (fun v => (hg (x+v)).2)
  have hdom (x : Space) : ballDensity A r x * (smooth r g x)^2 ≤ ∫ p, F x p ∂μ.prod μ := by
    have hm' : Measurable (fun v => g (x+v)) := hm.comp (measurable_const.add measurable_id)
    have h1 := integrable_unit_interval (μ := μ) hm' (fun v => hg (x+v))
    have h2 := integrable_unit_interval (μ := μ) (hm'.pow_const 2) (fun v => square_unit (hg (x+v)))
    have hj := (convexOn_pow 2 (𝕜 := ℝ)).map_integral_le (by fun_prop) isClosed_Ici
      (.of_forall fun v => (hg (x+v)).1) h1 h2
    rw [← smooth_indicator hA, integral_prod_mul (fun v => a (x+v)) (fun w => g (x+w)^2)]
    exact mul_le_mul_of_nonneg_left hj (integral_nonneg fun v => (ha' (x+v)).1)
  have hleft := integrable_unit_interval (μ := ν)
    ((continuous_ballDensity A hr).measurable.mul ((measurable_smooth hr hm).pow_const 2))
    (fun x => product_unit ⟨ballDensity_nonneg _ _ _, ballDensity_le_one _ hr _⟩ (square_unit (hb x)))
  calc
    _ ≤ ∫ x, ∫ p, F x p ∂μ.prod μ ∂ν := integral_mono hleft hF.integral_prod_left hdom
    _ = ∫ p, ∫ x, F x p ∂ν ∂μ.prod μ := integral_integral_swap hF
    _ ≤ ∫ _ : Space × Space, M ∂μ.prod μ := by
      apply integral_mono_ae hF.swap.integral_prod_left (integrable_const _)
      have hball : ∀ᵐ p ∂μ.prod μ, p.1 ∈ closedBall (0 : Space) r ∧ p.2 ∈ closedBall 0 r :=
        ((quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae (ballLaw_ae_mem r)).and
          ((quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae (ballLaw_ae_mem r))
      exact hball.mono fun p hp => htrans p.1 hp.1 p.2 hp.2
    _ = M := by simp

end Lemmata.ThreeSpaceColoring
