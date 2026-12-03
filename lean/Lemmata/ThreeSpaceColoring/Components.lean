module

public import Lemmata.ThreeSpaceColoring.BallDensity
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Sequences

/-! # Diameter of the connected components of a smoothed color

The connected sets can lie on different planes. Compactness is used only
to extract a limit of their first endpoints in the ambient space.
-/

public section

namespace Lemmata.ThreeSpaceColoring

open Set Metric MeasureTheory Filter
open scoped Topology

private theorem density_point_near_limit (A : Set Space) {a : Space} {u : ℕ → Space}
    {r : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 a)) (hr : Tendsto r atTop (𝓝[>] 0))
    (hpos : ∀ n, 0 < ballDensity A (r n) (u n)) :
    ∃ z ∈ ball a (1 / 4), Tendsto (fun n => ballDensity A (r n) z) atTop (𝓝 1) := by
  have hn := (hu.eventually (ball_mem_nhds a (by norm_num : (0 : ℝ) < 1 / 8))).and
    ((tendsto_nhdsWithin_iff.mp hr).1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))
  obtain ⟨n, hu', hr'⟩ := hn.exists
  have hsub : closedBall (u n) (r n) ⊆ ball a (1 / 4) := by
    intro w hw
    have d := dist_triangle w (u n) a
    change dist w (u n) ≤ r n at hw
    change dist (u n) a < 1 / 8 at hu'
    change dist w a < 1 / 4
    linarith
  have hmass : volume (A ∩ ball a (1 / 4)) ≠ 0 := by
    intro h
    have hzero := measure_mono_null (inter_subset_inter_right A hsub) h
    simpa [ballDensity, measureReal_def, hzero] using hpos n
  have hV : (volume.restrict A) (ball a (1 / 4)) ≠ 0 := by
    rwa [Measure.restrict_apply measurableSet_ball, inter_comm]
  obtain ⟨z, hz, hd⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hV
    ((ae_ballDensity_tendsto_one A).filter_mono (ae_mono Measure.restrict_le_self))
  exact ⟨z, hz, hd.comp hr⟩

/-- At sufficiently small scales, every connected subset of a superlevel set
of a single color inside a fixed compact set has diameter at most two. -/
theorem eventually_small_connected_sets {A : Set Space} (hA : MeasurableSet A)
    (hind : ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1) {K : Set Space} (hK : IsCompact K)
    {α : ℝ} (hα : 0 < α) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0)) :
    ∀ᶠ n in atTop, ∀ S ⊆ K, IsPreconnected S →
      (∀ x ∈ S, α < ballDensity A (r n) x) → ∀ u ∈ S, ∀ v ∈ S, dist u v ≤ 2 := by
  classical
  by_contra hf
  rw [not_eventually] at hf
  push Not at hf
  obtain ⟨f, hfmono, hbad⟩ := extraction_of_frequently_atTop hf
  choose S hSK hconn hden u hu v hv hfar using hbad
  obtain ⟨a, _, g, hgmono, hlim⟩ := hK.tendsto_subseq (fun n => hSK n (hu n))
  have hrs : Tendsto (fun n => r (f (g n))) atTop (𝓝[>] 0) :=
    (hr.comp hfmono.tendsto_atTop).comp hgmono.tendsto_atTop
  obtain ⟨z, hz, hzone⟩ := density_point_near_limit A hlim hrs
    (fun n => hα.trans (hden (g n) _ (hu (g n))))
  have hclose := hlim.eventually (ball_mem_nhds a (by norm_num : (0 : ℝ) < 1 / 4))
  have hlarge := hzone.eventually (lt_mem_nhds (show 1 - α < 1 by linarith))
  obtain ⟨n, hun, hzn, hrn⟩ := (hclose.and (hlarge.and (tendsto_nhdsWithin_iff.mp hrs).2)).exists
  let m := g n
  have d₁ : dist (u m) z < 1 := by
    have d := dist_triangle_right (u m) z a
    change dist (u m) a < 1 / 4 at hun
    change dist z a < 1 / 4 at hz
    linarith
  have d₂ : 1 < dist (v m) z := by
    linarith [dist_triangle_right (u m) (v m) z, hfar m]
  obtain ⟨q, hq, hqz⟩ := (hconn m).intermediate_value (hu m) (hv m)
    (f := fun x => dist x z) (by fun_prop) ⟨d₁.le, d₂.le⟩
  have hsum := ballDensity_add_le_one hA hind (show 0 < r (f m) from hrn) hqz
  have hqden := hden m q hq
  change 1 - α < ballDensity A (r (f m)) z at hzn
  linarith

end Lemmata.ThreeSpaceColoring
