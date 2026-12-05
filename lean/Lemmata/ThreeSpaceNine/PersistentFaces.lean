module

public import Lemmata.ThreeSpaceNine.PersistentMass

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring MeasureTheory Metric Set Filter Asymptotics
open scoped Topology

/-- Product of the local mass fractions of the labels in a face. -/
@[expose] noncomputable def faceWeight {k : ℕ} (C : ColorClasses k) (s : Finset (Fin k))
    (r : ℝ) (x : Space) : ℝ :=
  ∏ i ∈ s, ballDensity (C.carrier i) r x

/-- The overlap persists at the quadratic scale in every ball at the center. -/
@[expose] def PersistentAt {k : ℕ} (C : ColorClasses k) (s : Finset (Fin k)) (x : Space) : Prop :=
  ∀ R > 0, ¬ (fun r => ∫ y in closedBall x R, faceWeight C s r y)
    =o[𝓝[>] (0 : ℝ)] (fun r => r ^ 2)

theorem faceWeight_nonneg {k : ℕ} (C : ColorClasses k) (s : Finset (Fin k)) (r : ℝ) (x : Space) :
    0 ≤ faceWeight C s r x :=
  Finset.prod_nonneg fun _ _ => ballDensity_nonneg _ _ _

theorem faceWeight_antitone {k : ℕ} (C : ColorClasses k) {s t : Finset (Fin k)}
    (hst : s ⊆ t) {r : ℝ} (hr : 0 < r) (x : Space) :
    faceWeight C t r x ≤ faceWeight C s r x :=
  Finset.prod_le_prod_of_subset_of_le_one₀ hst (fun _ _ => ballDensity_nonneg _ _ _)
    (fun _ _ _ => ballDensity_le_one _ hr _)

private theorem integrableOn_unit {K : Set Space} (hK : IsCompact K) {f : Space → ℝ}
    (hm : Measurable f) (hn : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ 1) : IntegrableOn f K := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun x => by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hn x)] using hb x)

theorem integrableOn_faceWeight {k : ℕ} (C : ColorClasses k) (s : Finset (Fin k))
    {K : Set Space} (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (faceWeight C s r) K := by
  refine integrableOn_unit hK ?_ (faceWeight_nonneg C s r) ?_
  · exact Finset.measurable_prod s fun i _ => (continuous_ballDensity (C.carrier i) hr).measurable
  · intro x
    simpa [faceWeight] using faceWeight_antitone C (Finset.empty_subset s) hr x

theorem PersistentAt.mono {k : ℕ} {C : ColorClasses k} {s t : Finset (Fin k)} {x : Space}
    (ht : PersistentAt C t x) (hst : s ⊆ t) : PersistentAt C s x := by
  intro R hR hs
  apply ht R hR
  apply IsLittleO.of_bound
  intro δ hδ
  filter_upwards [hs.bound hδ, self_mem_nhdsWithin] with r hsmall hr
  change 0 < r at hr
  have hK := isCompact_closedBall x R
  have hle := integral_mono (integrableOn_faceWeight C t hK hr) (integrableOn_faceWeight C s hK hr)
    (faceWeight_antitone C hst hr)
  have nonneg (u : Finset (Fin k)) : 0 ≤ ∫ y in closedBall x R, faceWeight C u r y :=
    integral_nonneg fun y => faceWeight_nonneg C u r y
  rw [Real.norm_of_nonneg (nonneg s)] at hsmall
  rw [Real.norm_of_nonneg (nonneg t)]
  exact hle.trans hsmall

private theorem integrableOn_weighted_mass {k : ℕ} (C : ColorClasses k) (i : Fin k)
    {K : Set Space} (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun y => ballDensity (C.carrier i) r y * sphereAverage (C.carrier i) y ^ 2) K := by
  apply integrableOn_unit hK ((continuous_ballDensity _ hr).measurable.mul
    ((measurable_sphereAverage (C.measurable i)).pow_const 2))
    (fun y => mul_nonneg (ballDensity_nonneg _ _ _) (sq_nonneg _))
  intro y
  calc
    _ ≤ 1 * sphereAverage (C.carrier i) y ^ 2 :=
      mul_le_mul_of_nonneg_right (ballDensity_le_one _ hr _) (sq_nonneg _)
    _ ≤ 1 := by simpa using pow_le_one₀ (sphereAverage_nonneg _ _) (sphereAverage_le_one _ _) (n := 2)

/-- A positive lower bound for one of the sphere masses on almost every
center forces the corresponding product of ball densities to decay. -/
theorem faceWeight_littleO_of_spherical_lower_bound {k : ℕ} (C : ColorClasses k)
    (s : Finset (Fin k)) {K : Set Space} (hK : IsCompact K) {η : ℝ} (hη : 0 < η)
    (hlower : ∀ᵐ y ∂volume.restrict K, ∃ i ∈ s, η ≤ sphereAverage (C.carrier i) y) :
    (fun r => ∫ y in K, faceWeight C s r y) =o[𝓝[>] (0:ℝ)] (fun r => r ^ 2) := by
  classical
  let M (i : Fin k) (r : ℝ) (y : Space) := ballDensity (C.carrier i) r y * sphereAverage (C.carrier i) y ^ 2
  have hM (i r y) : 0 ≤ M i r y := mul_nonneg (ballDensity_nonneg _ _ _) (sq_nonneg _)
  have hsum : (fun r => ∑ i ∈ s, ∫ y in K, M i r y) =o[𝓝[>] (0:ℝ)] (fun r => r^2) :=
    Asymptotics.IsLittleO.fun_sum fun i _ => weighted_sphere_mass_littleO C i hK
  apply IsLittleO.of_bound
  intro δ hδ
  filter_upwards [hsum.bound (show 0 < δ*η^2 by positivity), self_mem_nhdsWithin] with r hs hr
  change 0 < r at hr
  have hi (i) : IntegrableOn (M i r) K := integrableOn_weighted_mass C i hK hr
  have bound : (∫ y in K, faceWeight C s r y) * η^2 ≤ ∑ i ∈ s, ∫ y in K, M i r y := by
    rw [← integral_mul_const, ← integral_finsetSum s (fun i _ => hi i)]
    apply integral_mono_ae ((integrableOn_faceWeight C s hK hr).mul_const _)
      (integrable_finsetSum _ (fun i _ => hi i))
    filter_upwards [hlower] with y hy
    obtain ⟨i, his, hlow⟩ := hy
    have hweight : faceWeight C s r y ≤ ballDensity (C.carrier i) r y := by
      simpa only [faceWeight, Finset.prod_singleton] using
        faceWeight_antitone C (Finset.singleton_subset_iff.mpr his) hr y
    exact (mul_le_mul hweight (by nlinarith : η^2 ≤ sphereAverage (C.carrier i) y ^ 2)
      (sq_nonneg η) (ballDensity_nonneg _ _ _)).trans (Finset.single_le_sum (f := fun i => M i r y)
        (fun i _ => hM i r y) his)
  have hn : 0 ≤ ∫ y in K, faceWeight C s r y := integral_nonneg fun y => faceWeight_nonneg C s r y
  have hn' : 0 ≤ ∑ i ∈ s, ∫ y in K, M i r y := Finset.sum_nonneg fun i _ => integral_nonneg fun y => hM i r y
  change ‖∫ y in K, faceWeight C s r y‖ ≤ δ*‖r^2‖
  change ‖∑ i ∈ s, ∫ y in K, M i r y‖ ≤ δ*η^2*‖r^2‖ at hs
  rw [Real.norm_eq_abs, abs_of_nonneg hn'] at hs
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hη)).mp
  calc
    _ ≤ _ := bound.trans hs
    _ = _ := by ring

/-- In every neighborhood of a persistent face there are typical sphere centers
where every one of its colors has arbitrarily small spherical mass. -/
theorem PersistentAt.exists_avoiding_center {k : ℕ} {C : ColorClasses k} {s : Finset (Fin k)}
    {x : Space} (hp : PersistentAt C s x) {R η : ℝ} (hR : 0 < R) (hη : 0 < η)
    {Good : Space → Prop} (hgood : ∀ᵐ y ∂volume, Good y) :
    ∃ y ∈ closedBall x R, Good y ∧ ∀ i ∈ s, sphereAverage (C.carrier i) y < η := by
  classical
  by_contra! h
  apply hp R hR (faceWeight_littleO_of_spherical_lower_bound C s (isCompact_closedBall _ _) hη ?_)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_closedBall,
    ae_restrict_of_ae hgood] with y hy hg
  exact h y hy hg

end Lemmata.ThreeSpaceNine
