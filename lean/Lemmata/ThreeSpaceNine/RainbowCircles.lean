module

public import Lemmata.ThreeSpaceNine.SymmetricPairs
public import Lemmata.ThreeSpaceNine.RotationFractions
public import Mathlib.MeasureTheory.Constructions.Pi

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped ENNReal Topology

/-- Almost every parametrized plane circle omits a label in arclength. -/
@[expose] def OmitsOnAlmostEveryCircle {k : ℕ} (A : Fin k → Set UnitSphere) : Prop :=
  ∀ᵐ b ∂volume.restrict (Ioo (0:ℝ) 1), ∀ᵐ U ∂frameLaw, ∃ i,
    ∀ᵐ t ∂angleLaw, rotate U (sphereLatitude (b,t)) ∉ A i

/-- A circle with nonnegative height up to one represents an unoriented
plane section. This includes every great circle at height zero. -/
@[expose] def NoRainbowCircle {k : ℕ} (A : Fin k → Set UnitSphere) : Prop :=
  ∀ b ∈ Icc (0:ℝ) 1, ∀ U : FrameGroup, ∀ t : Fin k → AngularCircle,
    ¬ ∀ i, rotate U (sphereLatitude (b,t i)) ∈ A i

private theorem miss_sum_ge_one {k : ℕ} (A : Fin k → Set UnitSphere)
    (u : Fin k → UnitSphere) (n : ℕ)
    (h : ∀ᵐ U ∂smallFrameLaw n, ∃ i, rotate U (u i) ∉ A i) :
    1 ≤ ∑ i, rotationFraction (A i)ᶜ n (u i) := by
  let B (i : Fin k) := (fun U => rotate U (u i)) ⁻¹' (A i)ᶜ
  have he : (⋃ i, B i) =ᵐ[smallFrameLaw n] univ := h.mono fun U hU =>
    propext ⟨fun _ => trivial,fun _ => mem_iUnion.mpr hU⟩
  have hs := measureReal_iUnion_fintype_le (μ := smallFrameLaw n) B
  rwa [measureReal_congr he,probReal_univ] at hs

/-- The probability of missing at least one of the proposed labels bounds the
sum of the individual miss probabilities on every circle, at every scale. -/
theorem circle_miss_sum {k : ℕ} (A : Fin k → Set UnitSphere) (hm : ∀ i, MeasurableSet (A i))
    (h : OmitsOnAlmostEveryCircle A) (n : ℕ) {b : ℝ} (hb : b ∈ Icc 0 1)
    (V : FrameGroup) (t : Fin k → AngularCircle) :
    1 ≤ ∑ i, rotationFraction (A i)ᶜ n (rotate V (sphereLatitude (b,t i))) := by
  classical
  let μ := Measure.pi (fun _ : Fin k => angleLaw)
  let M (h : ℝ) (s : Fin k → AngularCircle) :=
    ∑ i, rotationFraction (A i)ᶜ n (rotate V (sphereLatitude (h,s i)))
  have hM : Continuous (Function.uncurry M) := by
    apply continuous_finsetSum
    intro i _
    exact (continuous_rotationFraction (hm i).compl n).comp
      ((continuous_rotate.comp (continuous_const.prodMk continuous_id)).comp
      (continuous_sphereLatitude.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))))
  have hgood : ∀ᵐ b ∂volume.restrict (Ioo (0:ℝ) 1), ∀ t, 1 ≤ M b t := by
    filter_upwards [h] with b hb
    let Q (U : FrameGroup) (s : Fin k → AngularCircle) := ∃ i, rotate U (sphereLatitude (b,s i)) ∉ A i
    have hmQ : MeasurableSet {q : FrameGroup × (Fin k → AngularCircle) | Q q.1 q.2} := by
      simp only [Q,Set.ofPred_exists]
      apply MeasurableSet.iUnion
      intro i
      exact (hm i).compl.preimage (continuous_rotate.measurable.comp (measurable_fst.prodMk
        (continuous_sphereLatitude.measurable.comp
          (measurable_const.prodMk ((measurable_pi_apply i).comp measurable_snd)))))
    have H : ∀ᵐ U ∂frameLaw, ∀ᵐ s ∂μ, Q U s := by
      filter_upwards [hb] with U hU
      obtain ⟨i,hi⟩ := hU
      exact ((measurePreserving_eval (fun _ : Fin k => angleLaw) i).quasiMeasurePreserving.ae hi).mono
        fun s hs => ⟨i,hs⟩
    have H' := (ae_ae_comm (p := Q) hmQ).mp H
    have hbound : ∀ᵐ s ∂μ, 1 ≤ M b s := by
      filter_upwards [H'] with s hs
      apply miss_sum_ge_one
      filter_upwards [(smallFrameLaw_ac n).ae_le ((measurePreserving_mul_right frameLaw V).quasiMeasurePreserving.ae hs)]
        with R hR
      simpa only [Q,rotate_mul] using hR
    have Hc := hM.comp (show Continuous (fun s : Fin k → AngularCircle => (b,s)) from
      continuous_const.prodMk continuous_id)
    have hc : IsClosed {s | 1 ≤ M b s} := isClosed_le continuous_const Hc
    exact fun s => hc.closure_subset (μ.dense_of_ae hbound s)
  let B := {b | 1 ≤ M b t}
  have hc' := hM.comp (show Continuous (fun b : ℝ => (b,t)) from continuous_id.prodMk continuous_const)
  have hc : IsClosed B := isClosed_le continuous_const hc'
  have hi : Ioo (0:ℝ) 1 ⊆ B := by
    have he : (fun b => max 1 (M b t)) =ᵐ[volume.restrict (Ioo (0:ℝ) 1)] (fun b => M b t) :=
      hgood.mono fun b hh => max_eq_right (hh t)
    have H := eqOn_open_of_ae_eq he isOpen_Ioo (continuous_const.max hc').continuousOn hc'.continuousOn
    intro b hb
    exact (max_eq_right_iff.mp (H hb))
  exact hc.closure_subset_iff.mpr hi (by rwa [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)])

/-- Taking the points at which small rotations preserve a label with
probability tending to one upgrades almost-everywhere omission to exact
omission on every circle, including the exceptional heights. -/
theorem no_rainbow_circle_of_omission {k : ℕ} (A : Fin k → Set UnitSphere)
    (hm : ∀ i, MeasurableSet (A i)) (h : OmitsOnAlmostEveryCircle A) :
    NoRainbowCircle (fun i => {u | Tendsto (fun n => frameFraction (A i) (reciprocalRadius n) u)
      atTop (𝓝 1)}) := by
  intro b hb V t hpt
  have H := tendsto_finsetSum Finset.univ (fun i _ =>
    rotationFraction_compl_tendsto (hm i) _ (hpt i))
  have hn := ge_of_tendsto' H (fun n => circle_miss_sum A hm h n hb V t)
  simp only [Finset.sum_const_zero] at hn
  exact (not_le_of_gt (zero_lt_one : (0:ℝ) < 1)) hn

end Lemmata.ThreeSpaceNine
