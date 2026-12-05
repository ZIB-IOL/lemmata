module

public import Lemmata.ThreeSpaceNine.AngularCharts
public import Lemmata.ThreeSpaceNine.ChartMeasure
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal NNReal Topology

namespace AngularChart

variable {p : CirclePair} {s δ : ℝ} (D : AngularChart p s δ)

noncomputable def angleMap (q : CirclePair) (r : ℝ) : AngularCircle := (D.branch (q,r) : ℝ)

theorem measurable_angleMap (q : CirclePair) : Measurable (D.angleMap q) :=
  (AddCircle.continuous_mk' (2*π)).measurable.comp
    (D.measurable_branch.comp (measurable_const.prodMk measurable_id))

private theorem period_bound (x : ℝ) : Ioo (x-1) (x+1) ⊆ Ioc (x-1) ((x-1)+2*π) :=
  fun _ h => ⟨h.1,by linarith [h.2,pi_gt_three]⟩

theorem finite_source {F : Set ℝ} (hf : F ⊆ D.source) : IsFiniteMeasure (volume.restrict F) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono (hf.trans D.bounded_source)).trans_lt (by simp)⟩

theorem angle_domination {F : Set ℝ} (hf : F ⊆ D.source) (q : CirclePair) (hq : q ∈ D.params) :
    (volume.restrict F).map (D.angleMap q) ≤ chartDensity • angleLaw :=
  circle_chart_domination (D.measurable_branch.comp (measurable_const.prodMk measurable_id))
    (fun _ hr => period_bound _ (D.bounded_target (D.maps q hq (hf hr))))
    (fun r hr t ht => D.inverse_lipschitz q hq r (hf hr) t (hf ht))

theorem source_domination {F : Set ℝ} (hf : F ⊆ D.source) :
    (volume.restrict F).map ((↑) : ℝ → AngularCircle) ≤ chartDensity • angleLaw :=
  circle_chart_domination (b := id) measurable_id (hf.trans (D.bounded_source.trans (period_bound _)))
    (fun r _ t _ => by dsimp; linarith [dist_nonneg (x := r) (y := t)])

theorem ae_source {F : Set ℝ} (hf : F ⊆ D.source) {P : AngularCircle → Prop}
    (h : ∀ᵐ t ∂angleLaw, P t) : ∀ᵐ (r : ℝ) ∂volume.restrict F, P (r : AngularCircle) :=
  (show QuasiMeasurePreserving ((↑) : ℝ → AngularCircle) (volume.restrict F) angleLaw from
    ⟨(AddCircle.continuous_mk' _).measurable,Measure.absolutelyContinuous_of_le_smul (D.source_domination hf)⟩).ae h

theorem ae_target {F : Set ℝ} (hf : F ⊆ D.source) {P : AngularCircle → Prop}
    {q : CirclePair} (hq : q ∈ D.params) (h : ∀ᵐ t ∂angleLaw, P t) :
    ∀ᵐ (r : ℝ) ∂volume.restrict F, P (D.angleMap q r) :=
  (show QuasiMeasurePreserving (D.angleMap q) (volume.restrict F) angleLaw from
    ⟨D.measurable_angleMap q,Measure.absolutelyContinuous_of_le_smul (D.angle_domination hf q hq)⟩).ae h

/-- On a fixed source neighborhood a weak trace retains exclusion from a
fixed square-integrable target under convergent changes of chord geometry. -/
theorem exclusion_limit {F : Set ℝ} (hF : MeasurableSet F) (hf : F ⊆ D.source)
    {q : CirclePair} (hq : q ∈ D.params) {Q : ℕ → CirclePair} (hQ : Tendsto Q atTop (𝓝 q))
    {u : ℕ → RealL2 angleLaw} {v : RealL2 angleLaw} (hw : WeakLimit u v)
    (hr : ∀ n, ∀ᵐ t ∂angleLaw, ‖u n t‖ ≤ 1) (hv : ∀ᵐ t ∂angleLaw, 0 ≤ v t)
    (g : RealL2 angleLaw) (hz : ∀ᶠ n in atTop, ∀ᵐ (r : ℝ) ∂volume.restrict F,
      u n (r : AngularCircle) * g (D.angleMap (Q n) r) = 0) :
    ∀ᵐ (r : ℝ) ∂volume.restrict F, v (r : AngularCircle) * g (D.angleMap q r) = 0 := by
  classical
  let R (n : ℕ) := if Q n ∈ D.params then Q n else q
  have he : R =ᶠ[atTop] Q := (hQ.eventually (D.open_params.mem_nhds hq)).mono fun n hn => by
    change Q n ∈ D.params at hn
    simp [R,hn]
  have hR : Tendsto R atTop (𝓝 q) := hQ.congr' he.symm
  have hin (n : ℕ) : R n ∈ D.params := by dsimp [R]; split <;> assumption
  let :=  D.finite_source hf
  apply chart_exclusion_limit (μ := volume.restrict F) (T := fun n => D.angleMap (R n))
    (AddCircle.continuous_mk' _).measurable (fun n => D.measurable_angleMap _) (D.measurable_angleMap _)
    (D.source_domination hf) (fun n => D.angle_domination hf _ (hin n)) (D.angle_domination hf _ hq) _ hw hr hv g
  · obtain ⟨N,hN⟩ := eventually_atTop.mp (hz.and he)
    filter_upwards [ae_all_iff.mpr (fun n : {n : ℕ // N ≤ n} => (hN n n.prop).1)] with r h
    exact eventually_atTop.mpr ⟨N,fun n hn => by rw [(hN n hn).2]; exact h ⟨n,hn⟩⟩
  · filter_upwards [ae_restrict_mem (μ := volume) hF] with r hr'
    have hcont := D.continuous_branch.continuousAt ((D.open_params.prod D.open_source).mem_nhds (show (q,r) ∈ D.params ×ˢ D.source from ⟨hq,hf hr'⟩))
    exact (AddCircle.continuous_mk' (2*π)).continuousAt.tendsto.comp
      (hcont.tendsto.comp (hR.prodMk_nhds tendsto_const_nhds))

end AngularChart

end Lemmata.ThreeSpaceNine
