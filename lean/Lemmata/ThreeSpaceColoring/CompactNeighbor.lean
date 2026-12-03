module

public import Lemmata.ThreeSpaceColoring.SphericalCorrelation
public import Lemmata.ThreeSpaceColoring.WeakTesting
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul

/-! # Compactness of neighbor averaging on bounded spherical functions -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory Set Filter Topology

private theorem abs_integral_prob {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {g : X → ℝ} (hb : ∀ x, |g x| ≤ 1) :
    |∫ x, g x ∂μ| ≤ 1 := by
  change ‖∫ x, g x ∂μ‖ ≤ 1
  exact (norm_integral_le_integral_norm (μ := μ) g).trans ((integral_mono_of_nonneg
    (.of_forall fun _ => norm_nonneg _) (integrable_const 1) (.of_forall hb)).trans_eq (by simp))

/-- Uniformly bounded functions that converge weakly against all absolutely continuous
finite measures have neighbor averages converging to zero in mean square. -/
theorem tendsto_neighbor_energy {d : ℕ → UnitSphere → ℝ} (hd : ∀ n, Measurable (d n))
    (hb : ∀ n x, |d n x| ≤ 1)
    (ht : ∀ (ν : Measure UnitSphere) [IsFiniteMeasure ν], ν ≪ surface →
      Tendsto (fun n => ∫ x, d n x ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ U, (neighborMean (d n) U)^2 ∂frameLaw) atTop (𝓝 0) := by
  let μ := angleLaw.prod angleLaw
  let g (n : ℕ) (U : FrameGroup) := ∫ p, d n (rotate U (twoStep p)) ∂μ
  have hm (n) : Measurable (g n) :=
    ((hd n).comp (continuous_rotate.measurable.comp
      (measurable_fst.prodMk (measurable_twoStep.comp measurable_snd)))).stronglyMeasurable.integral_prod_right'.measurable
  have hg (U) : Tendsto (fun n => g n U) atTop (𝓝 0) := by
    let T := rotate U ∘ twoStep
    have hT : QuasiMeasurePreserving T μ surface :=
      (measurePreserving_rotate U).quasiMeasurePreserving.comp quasiMeasurePreserving_twoStep
    have H := ht (μ.map T) hT.absolutelyContinuous
    simpa only [integral_map hT.measurable.aemeasurable (hd _).aestronglyMeasurable, g, T, Function.comp_apply] using H
  let F (n : ℕ) (U : FrameGroup) := d n (rotate U northPole) * g n U
  have hFm (n) : Measurable (F n) := ((hd n).comp (continuous_rotate.measurable.comp
    (measurable_id.prodMk measurable_const))).mul (hm n)
  have he (n U) : ‖F n U‖ ≤ ‖g n U‖ := by
    change ‖d n (rotate U northPole) * g n U‖ ≤ _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb n _)
  have hpt (U) : Tendsto (fun n => F n U) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => he n U)
      (tendsto_zero_iff_norm_tendsto_zero.mp (hg U))
  have H := tendsto_integral_of_dominated_convergence (μ := frameLaw)
    (F := F) (f := fun _ => (0 : ℝ)) (fun _ => (1 : ℝ)) (fun n => (hFm n).aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall fun U => (he n U).trans
      (abs_integral_prob (fun p => hb n (rotate U (twoStep p)))) ) (.of_forall hpt)
  simpa only [neighborMean_energy (hd _) (hb _), integral_zero] using H

/-- Pairing the neighbor averages with any uniformly bounded sequence still
gives convergence to zero. -/
theorem tendsto_edge_cross {d f : ℕ → UnitSphere → ℝ} (hd : ∀ n, Measurable (d n))
    (hf : ∀ n, Measurable (f n)) (hb : ∀ n x, |d n x| ≤ 1) (hf' : ∀ n x, |f n x| ≤ 1)
    (ht : Tendsto (fun n => ∫ U, (neighborMean (d n) U)^2 ∂frameLaw) atTop (𝓝 0)) :
    Tendsto (fun n => correlation (f n) (d n) northPole (neighborCircle 0)) atTop (𝓝 0) := by
  let g (n : ℕ) (U : FrameGroup) := |neighborMean (d n) U|
  have hg (n) : Measurable (g n) := continuous_abs.measurable.comp (measurable_neighborMean (hd n))
  have hi (n) : Integrable (g n) frameLaw := Integrable.of_bound (hg n).aestronglyMeasurable 1
    (.of_forall fun U => by simpa [g] using abs_neighborMean_le (hb n) U)
  have hj (n) : (∫ U, g n U ∂frameLaw)^2 ≤ ∫ U, (neighborMean (d n) U)^2 ∂frameLaw := by
    have hi2 : Integrable (fun U => (g n U)^2) frameLaw := by
      apply Integrable.of_bound ((hg n).pow_const 2).aestronglyMeasurable 1
      refine .of_forall fun U => ?_
      have hn := abs_nonneg (neighborMean (d n) U)
      have hh := abs_neighborMean_le (hb n) U
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      dsimp [g]
      nlinarith [mul_nonneg hn (sub_nonneg.mpr hh)]
    simpa only [g,sq_abs] using (convexOn_pow 2 (𝕜 := ℝ)).map_integral_le
      (by fun_prop) isClosed_Ici (.of_forall fun U => abs_nonneg (neighborMean (d n) U)) (hi n) hi2
  have he (n) : ‖correlation (f n) (d n) northPole (neighborCircle 0)‖ ≤
      Real.sqrt (∫ U, (neighborMean (d n) U)^2 ∂frameLaw) := by
    rw [correlation_edge_eq_integral (hf n) (hd n) (hf' n) (hb n)]
    apply (norm_integral_le_integral_norm _).trans
    apply (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (hi n) _).trans
    · exact Real.le_sqrt_of_sq_le (hj n)
    · exact .of_forall fun U => by
        change ‖f n (rotate U northPole) * neighborMean (d n) U‖ ≤ _
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hf' n _)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) he (by simpa using ht.sqrt)

end Lemmata.ThreeSpaceColoring
