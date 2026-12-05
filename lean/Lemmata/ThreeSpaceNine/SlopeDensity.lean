module

public import Lemmata.ThreeSpaceNine.SurfaceCaps

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal NNReal Topology

/-- Slopes on which the uniform lower density estimate holds beyond a
specified index of the decreasing radial scales. -/
noncomputable def denseSlopes (E : Set ℝ) (h : ℕ → ℝ) (N : ℕ) : Set ℝ :=
  E ∩ ⋂ n : {n : ℕ // N ≤ n}, {s | ENNReal.ofReal (h n) ≤ volume (E ∩ closedBall s (h n))}

theorem measurableSet_denseSlopes {E : Set ℝ} (hE : MeasurableSet E) (h : ℕ → ℝ) (N : ℕ) :
    MeasurableSet (denseSlopes E h N) := by
  apply hE.inter
  apply MeasurableSet.iInter
  intro n
  let S := {q : ℝ × ℝ | q.2 ∈ E ∧ dist q.2 q.1 ≤ h n}
  have hm : MeasurableSet S := (measurable_snd hE).inter
    (measurableSet_le (continuous_snd.dist continuous_fst).measurable measurable_const)
  exact measurableSet_le measurable_const (measurable_measure_prodMk_left (ν := volume) hm)

theorem ae_mem_denseSlopes {E : Set ℝ} (hE : MeasurableSet E) {h : ℕ → ℝ}
    (hh : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0)) :
    ∀ᵐ s ∂(volume : Measure ℝ), s ∈ E → ∃ N, s ∈ denseSlopes E h N := by
  apply (ae_restrict_iff' hE).mp
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div volume E 1,
    ae_restrict_mem (μ := volume) hE] with s hd hs
  have hp := hd (fun _ : ℕ => s) h (tendsto_nhdsWithin_iff.mpr ⟨hlim,.of_forall hh⟩)
    (.of_forall fun n => mem_closedBall_self (by simpa using (hh n).le))
  have he : ∀ᶠ n in atTop, ENNReal.ofReal (h n) ≤ volume (E ∩ closedBall s (h n)) := by
    filter_upwards [hp.eventually (Ioi_mem_nhds (show (2:ℝ≥0∞)⁻¹ < 1 by norm_num))] with n hn
    have H := ENNReal.mul_lt_of_lt_div hn
    rw [Real.volume_closedBall,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)] at H
    simpa only [ENNReal.ofReal_ofNat,← mul_assoc,ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0)
      (by norm_num),one_mul] using H.le
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  exact ⟨N,hs,mem_iInter.mpr fun n => hN n n.prop⟩

end Lemmata.ThreeSpaceNine
