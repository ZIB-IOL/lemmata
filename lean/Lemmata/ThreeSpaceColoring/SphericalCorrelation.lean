module

public import Lemmata.ThreeSpaceColoring.SphericalWalk
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Correlations of a random spherical edge -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory Set Filter Metric

/-- Average the product over all orientations of the specified ordered pair. -/
@[expose] noncomputable def correlation (f g : UnitSphere → ℝ) (x y : UnitSphere) :=
  ∫ U, f (rotate U x) * g (rotate U y) ∂frameLaw

theorem correlation_rotate (f g : UnitSphere → ℝ) (V : FrameGroup) (x y : UnitSphere) :
    correlation f g (rotate V x) (rotate V y) = correlation f g x y :=
  (measurePreserving_mul_right frameLaw V).integral_comp (MeasurableEquiv.mulRight V).measurableEmbedding
    (fun U => f (rotate U x) * g (rotate U y))

theorem axial_neighbor (t s : AngularCircle) :
    rotate (axialFrame t) (neighborCircle s) = neighborCircle (s+t) :=
  Subtype.ext (axial_latitude _ _ _)

theorem correlation_edge_symm (f g : UnitSphere → ℝ) :
    correlation f g northPole (neighborCircle 0) = correlation g f northPole (neighborCircle 0) := by
  have H := correlation_rotate f g chordFlip northPole (neighborCircle 0)
  rw [← chordFlip_north, chordFlip_twice, chordFlip_north] at H
  simpa only [correlation, mul_comm] using H.symm

private theorem abs_product {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
  rw [abs_mul]
  simpa only [one_mul] using mul_le_mul ha hb (abs_nonneg _) zero_le_one

/-- Interchange the uniform frame and any finite parameter law. -/
theorem integral_correlation {P : Type*} [MeasurableSpace P] {μ : Measure P} [IsFiniteMeasure μ]
    {f g : UnitSphere → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf' : ∀ x, |f x| ≤ 1) (hg' : ∀ x, |g x| ≤ 1) {X Y : P → UnitSphere}
    (hX : Measurable X) (hY : Measurable Y) :
    (∫ p, correlation f g (X p) (Y p) ∂μ) =
      ∫ U, ∫ p, f (rotate U (X p)) * g (rotate U (Y p)) ∂μ ∂frameLaw := by
  apply integral_integral_swap
  have hrot (s : P → UnitSphere) (hs : Measurable s) :
      Measurable (fun p : P × FrameGroup => rotate p.2 (s p.1)) :=
    continuous_rotate.measurable.comp (measurable_snd.prodMk (hs.comp measurable_fst))
  apply Integrable.of_bound ((hf.comp (hrot X hX)).mul (hg.comp (hrot Y hY))).aestronglyMeasurable 1
  exact .of_forall fun p => abs_product (hf' _) (hg' _)

/-- The average of a direction function on the neighbor circle of a frame. -/
@[expose] noncomputable def neighborMean (f : UnitSphere → ℝ) (U : FrameGroup) :=
  ∫ t, f (rotate U (neighborCircle t)) ∂angleLaw

theorem measurable_neighborMean {f : UnitSphere → ℝ} (hf : Measurable f) :
    Measurable (neighborMean f) :=
  (hf.comp (continuous_rotate.measurable.comp
    (measurable_fst.prodMk (measurable_neighborCircle.comp measurable_snd)))).stronglyMeasurable.integral_prod_right'.measurable

theorem abs_neighborMean_le {f : UnitSphere → ℝ} (hf : ∀ x, |f x| ≤ 1) (U : FrameGroup) :
    |neighborMean f U| ≤ 1 := by
  calc
    _ ≤ ∫ t, ‖f (rotate U (neighborCircle t))‖ ∂angleLaw := norm_integral_le_integral_norm _
    _ ≤ 1 := by
      exact (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (integrable_const 1)
        (.of_forall fun t => hf (rotate U (neighborCircle t)))).trans_eq (by simp)

theorem correlation_edge_eq_integral {f g : UnitSphere → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf' : ∀ x, |f x| ≤ 1) (hg' : ∀ x, |g x| ≤ 1) :
    correlation f g northPole (neighborCircle 0) =
      ∫ U, f (rotate U northPole) * neighborMean g U ∂frameLaw := by
  have h (t : AngularCircle) : correlation f g northPole (neighborCircle t) =
      correlation f g northPole (neighborCircle 0) := by
    simpa [axial_north, axial_neighbor] using correlation_rotate f g (axialFrame t) northPole (neighborCircle 0)
  simpa only [h, integral_const, probReal_univ, one_smul, integral_const_mul, neighborMean] using
    integral_correlation (μ := angleLaw) hf hg hf' hg' (X := fun _ => northPole)
      measurable_const measurable_neighborCircle

/-- The second moment of the neighbor average is determined by the two-step law. -/
theorem neighborMean_energy {f : UnitSphere → ℝ} (hf : Measurable f) (hf' : ∀ x, |f x| ≤ 1) :
    (∫ U, (neighborMean f U)^2 ∂frameLaw) = ∫ U, f (rotate U northPole) *
      (∫ p, f (rotate U (twoStep p)) ∂angleLaw.prod angleLaw) ∂frameLaw := by
  let Q := correlation f f
  let B (s : AngularCircle) := rotate chordFlip (neighborCircle s)
  let c (s : AngularCircle) := Q northPole (B s)
  have he (t s : AngularCircle) : Q (neighborCircle t) (neighborCircle s) = c (s-t) := by
    have H := correlation_rotate f f (axialFrame t * chordFlip) northPole (B (s-t))
    simpa [Q,c,B,rotate_mul,chordFlip_north,chordFlip_twice,axial_neighbor] using H
  have htwo (p : AngularCircle × AngularCircle) : Q northPole (twoStep p) = c p.1 := by
    simpa only [Q,c,B,twoStep,axial_north] using correlation_rotate f f (axialFrame p.2) northPole (B p.1)
  have hc : Measurable c := by
    have hb : Measurable B := (measurePreserving_rotate chordFlip).measurable.comp measurable_neighborCircle
    have hx : Measurable (fun p : AngularCircle × FrameGroup => rotate p.2 northPole) :=
      continuous_rotate.measurable.comp (measurable_snd.prodMk measurable_const)
    have hy : Measurable (fun p : AngularCircle × FrameGroup => rotate p.2 (B p.1)) :=
      continuous_rotate.measurable.comp (measurable_snd.prodMk (hb.comp measurable_fst))
    exact ((hf.comp hx).mul (hf.comp hy)).stronglyMeasurable.integral_prod_right'.measurable
  have hcb (s) : |c s| ≤ 1 := by
    change ‖∫ U, f (rotate U northPole) * f (rotate U (B s)) ∂frameLaw‖ ≤ 1
    apply (norm_integral_le_integral_norm _).trans
    exact (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (integrable_const 1)
      (.of_forall fun U => abs_product (hf' (rotate U northPole)) (hf' (rotate U (B s))))).trans_eq (by simp)
  have hi (T : AngularCircle × AngularCircle → AngularCircle) (ht : Measurable T) :
      Integrable (fun p => c (T p)) (angleLaw.prod angleLaw) :=
    Integrable.of_bound (hc.comp ht).aestronglyMeasurable 1 (.of_forall fun p => hcb (T p))
  calc
    _ = ∫ p : AngularCircle × AngularCircle, Q (neighborCircle p.1) (neighborCircle p.2) ∂angleLaw.prod angleLaw := by
      have h := integral_correlation (μ := angleLaw.prod angleLaw) hf hf hf' hf'
        (X := fun p => neighborCircle p.1) (Y := fun p => neighborCircle p.2)
        (measurable_neighborCircle.comp measurable_fst) (measurable_neighborCircle.comp measurable_snd)
      refine Eq.trans ?_ h.symm
      apply integral_congr_ae
      exact .of_forall fun U => by
        simpa only [neighborMean, sq] using (integral_prod_mul (μ := angleLaw) (ν := angleLaw)
          (fun t => f (rotate U (neighborCircle t))) (fun s => f (rotate U (neighborCircle s)))).symm
    _ = ∫ t, c t ∂angleLaw := by
      simp_rw [he]
      rw [integral_prod _ (hi (fun p => p.2-p.1) (measurable_snd.sub measurable_fst))]
      have hs (t : AngularCircle) : ∫ s, c (s-t) ∂angleLaw = ∫ s, c s ∂angleLaw := by
        simpa only [sub_eq_add_neg] using integral_add_right_eq_self (μ := angleLaw) c (-t)
      simp [hs]
    _ = ∫ p, Q northPole (twoStep p) ∂angleLaw.prod angleLaw := by
      simp_rw [htwo]
      rw [integral_prod _ (hi Prod.fst measurable_fst)]
      simp
    _ = _ := by
      simpa only [Q,integral_const_mul] using integral_correlation (μ := angleLaw.prod angleLaw)
        hf hf hf' hf' (X := fun _ => northPole) measurable_const measurable_twoStep

end Lemmata.ThreeSpaceColoring
