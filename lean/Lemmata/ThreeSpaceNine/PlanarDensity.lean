module

public import Lemmata.ThreeSpaceNine.RayHomothety

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal NNReal Topology

noncomputable def planarFraction (A : Set ℂ) (z : ℂ) (r : ℝ) : ℝ :=
  volume.real (A ∩ closedBall z r) / volume.real (closedBall z r)

/-- Planar Lebesgue density one, using centered chord-metric disks. -/
def PlanarDensityOne (A : Set ℂ) (z : ℂ) : Prop :=
  Tendsto (planarFraction A z) (𝓝[>] 0) (𝓝 1)

theorem ae_planarDensityOne_iff {A : Set ℂ} (hm : MeasurableSet A) :
    ∀ᵐ z ∂(volume : Measure ℂ), PlanarDensityOne A z ↔ z ∈ A := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hm] with z hz
  by_cases h : z ∈ A
  · simp only [indicator_of_mem h,Pi.one_apply] at hz
    apply iff_of_true _ h
    unfold PlanarDensityOne planarFraction
    simpa only [measureReal_def,Function.comp_def,
      ENNReal.toReal_div,ENNReal.toReal_one] using (ENNReal.tendsto_toReal (by norm_num : (1:ℝ≥0∞) ≠ ⊤)).comp hz
  · simp only [indicator_of_notMem h] at hz
    have H : Tendsto (planarFraction A z) (𝓝[>] 0) (𝓝 0) := by
      unfold planarFraction
      simpa only [measureReal_def,Function.comp_def,ENNReal.toReal_div,ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hz
    exact iff_of_false (fun hd => one_ne_zero (tendsto_nhds_unique hd H)) h

private theorem dilation_preimage (p : ℂ) {k : ℝ} (hk : 0 < k) (B : Set ℂ) :
    volume.real (rayDilation p k ⁻¹' B) = |(k^2)⁻¹| * volume.real B := by
  let S := (fun z : ℂ => z+p) ⁻¹' B
  have he : rayDilation p k ⁻¹' B = (fun z : ℂ => z+(-p)) ⁻¹' ((fun z : ℂ => k • z) ⁻¹' S) := by
    ext z; simp only [S,rayDilation,sub_eq_add_neg,mem_preimage]
  simp only [he,measureReal_def,measure_preimage_add_right,addHaar_preimage_smul _ hk.ne',
    Complex.finrank_real_complex,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),S]

private theorem dilation_disk (p z : ℂ) {k : ℝ} (hk : 0 < k) (r : ℝ) :
    rayDilation p k ⁻¹' closedBall (rayDilation p k z) r = closedBall z (r/k) := by
  ext w
  simp only [mem_preimage,mem_closedBall,rayDilation,dist_add_right,dist_smul₀,Real.norm_eq_abs,
    abs_of_pos hk,dist_sub_right]
  rw [le_div_iff₀ hk,mul_comm]

/-- At every point in the window, density one is preserved by any positive
dilation that preserves the indicator almost everywhere locally. -/
theorem densityOne_rayDilation {p z : ℂ} {A Ω : Set ℂ} {k : ℝ} (hk : 0 < k) (hΩ : IsOpen Ω)
    (hz : z ∈ Ω) (hy : rayDilation p k z ∈ Ω)
    (hae : ∀ᵐ w ∂(volume : Measure ℂ), w ∈ Ω → rayDilation p k w ∈ Ω → (w ∈ A ↔ rayDilation p k w ∈ A)) :
    PlanarDensityOne A z → PlanarDensityOne A (rayDilation p k z) := by
  intro hd
  let T := rayDilation p k
  have hl : Tendsto (fun r : ℝ => r/k) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using
      (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.div_const k).continuousAt.tendsto :
        Tendsto (fun r : ℝ => r/k) (𝓝[>] 0) (𝓝 (0/k))),
      (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).mono fun _ hr => div_pos hr hk⟩
  apply (hd.comp hl).congr'
  have hu : Ω ∩ T ⁻¹' Ω ∈ 𝓝 z := inter_mem (hΩ.mem_nhds hz)
    ((continuous_rayDilation p k).continuousAt (hΩ.mem_nhds hy))
  filter_upwards [hl.eventually (mem_nhdsWithin_of_mem_nhds (eventually_closedBall_subset hu))] with r hr
  let B := closedBall (T z) r
  have he := dilation_disk p z hk r
  have H : volume.real (A ∩ closedBall z (r/k)) = volume.real (T ⁻¹' (A ∩ B)) := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hae] with w hw
    apply propext
    change (w ∈ A ∧ w ∈ closedBall z (r/k)) ↔ (T w ∈ A ∧ w ∈ T ⁻¹' B)
    rw [show T ⁻¹' B = _ from he]
    exact and_congr_left fun h => hw (hr h).1 (hr h).2
  change volume.real (A ∩ closedBall z (r/k)) / volume.real (closedBall z (r/k)) = _
  rw [H,← he,dilation_preimage p hk (A ∩ B),dilation_preimage p hk B]
  exact mul_div_mul_left _ _ (abs_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hk.ne')))

end Lemmata.ThreeSpaceNine
