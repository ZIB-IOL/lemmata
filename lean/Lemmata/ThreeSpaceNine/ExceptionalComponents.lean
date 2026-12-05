module

public import Lemmata.ThreeSpaceNine.ExceptionalShells
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Sequences

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Metric Filter Set MeasureTheory
open scoped ENNReal Topology

/-- A connected set reaching far from its first point has a nearby point outside
all the open exceptional balls, even if the first point itself lies inside one. -/
theorem escape_exceptional_ball {X : Type*} [MetricSpace X] {S : Set X} (hS : IsPreconnected S)
    {u v : X} (hu : u ∈ S) (hv : v ∈ S) {d : ℝ} (hd₀ : 0 ≤ d) (hfar : d < dist u v)
    (B : Finset (X × ℝ)) (hb : ∀ a ∈ B, a.2 ≤ d/2)
    (hd : (↑B : Set (X × ℝ)).PairwiseDisjoint (fun a => closedBall a.1 a.2)) :
    ∃ q ∈ S, dist u q ≤ d ∧ ∀ a ∈ B, q ∉ ball a.1 a.2 := by
  classical
  by_cases hout : ∀ a ∈ B, u ∉ ball a.1 a.2
  · exact ⟨u, hu, by simpa only [dist_self] using hd₀, hout⟩
  push Not at hout
  obtain ⟨a, ha, hua⟩ := hout
  have huv := dist_triangle_right u v a.1
  have huu : dist u a.1 < a.2 := hua
  have hva : a.2 ≤ dist v a.1 := by linarith [hb a ha]
  obtain ⟨q, hq, hqa⟩ := hS.intermediate_value hu hv (f := fun z => dist z a.1)
    (by fun_prop) ⟨huu.le, hva⟩
  refine ⟨q, hq, by linarith [dist_triangle_right u q a.1, hb a ha], ?_⟩
  intro b hb hqb
  by_cases hab : a = b
  · subst b
    exact (mem_ball.mp hqb).ne hqa
  exact Set.disjoint_left.mp (hd ha hb hab) (mem_closedBall.mpr hqa.le)
    (ball_subset_closedBall hqb)

private theorem good_point_near_limit (A : Set Space) {a : Space} {u : ℕ → Space}
    {r : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 a)) (hr : Tendsto r atTop (𝓝[>] 0))
    (hpos : ∀ n, 0 < ballDensity A (r n) (u n)) {P : Space → Prop}
    (hP : ∀ᵐ z ∂volume, P z) :
    ∃ z ∈ ball a (1/4), P z ∧ Tendsto (fun n => ballDensity A (r n) z) atTop (𝓝 1) := by
  obtain ⟨n, hun, hrn⟩ := ((hu.eventually (ball_mem_nhds a (by norm_num : (0:ℝ) < 1/8))).and
    ((tendsto_nhdsWithin_iff.mp hr).1.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8)))).exists
  have hsub : closedBall (u n) (r n) ⊆ ball a (1/4) := by
    intro w hw
    have d := dist_triangle w (u n) a
    change dist (u n) a < 1/8 at hun
    exact show dist w a < 1/4 by linarith [mem_closedBall.mp hw]
  have hmass : volume (A ∩ ball a (1/4)) ≠ 0 := by
    intro he
    have hz := measure_mono_null (inter_subset_inter_right A hsub) he
    simpa [ballDensity, measureReal_def, hz] using hpos n
  have hV : (volume.restrict A) (ball a (1/4)) ≠ 0 := by
    rwa [Measure.restrict_apply measurableSet_ball, inter_comm]
  have hv := (hP.filter_mono (ae_mono Measure.restrict_le_self)).and (ae_ballDensity_tendsto_one A)
  obtain ⟨z, hz, h₁, h₂⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hV (hv.filter_mono (ae_mono Measure.restrict_le_self))
  exact ⟨z, hz, h₁, h₂.comp hr⟩

/-- Altering the density superlevel sets inside disjoint exceptional balls of
summable total radii still bounds the diameter of all their connected pieces. -/
theorem eventually_small_modified_components {A : Set Space} (hA : MeasurableSet A)
    (hind : ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1) {K : Set Space} (hK : IsCompact K)
    {α : ℝ} (hα : 0 < α) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0))
    (B : ℕ → Finset (Space × ℝ)) (hb : ∀ n, ∀ a ∈ B n, 0 < a.2 ∧ a.2 ≤ 1/2)
    (hd : ∀ n, (↑(B n) : Set (Space × ℝ)).PairwiseDisjoint (fun a => closedBall a.1 a.2))
    (hs : Summable (fun n => ∑ a ∈ B n, a.2)) :
    ∀ᶠ n in atTop, ∀ S ⊆ K, IsPreconnected S →
      (∀ x ∈ S, (∀ a ∈ B n, x ∉ ball a.1 a.2) → α < ballDensity A (r n) x) →
      ∀ u ∈ S, ∀ v ∈ S, dist u v ≤ 4 := by
  classical
  by_contra hf
  rw [not_eventually] at hf
  push Not at hf
  obtain ⟨f, hfmono, hbad⟩ := extraction_of_frequently_atTop hf
  choose S hSK hconn hden u hu v hv hfar using hbad
  choose q hq hdist hout using fun n => escape_exceptional_ball (hconn n) (hu n) (hv n) (by norm_num : (0:ℝ) ≤ 1)
    ((by norm_num : (1:ℝ) < 4).trans (hfar n))
    (B (f n)) (fun b h => (hb _ b h).2) (hd _)
  obtain ⟨a, _, g, hgmono, hlim⟩ := hK.tendsto_subseq (fun n => hSK n (hq n))
  have hg := hfmono.tendsto_atTop.comp hgmono.tendsto_atTop
  have hrs := hr.comp hg
  have hav := ae_eventually_avoids_exceptional_neighbors B hb hs
  obtain ⟨z, hz, hzout, hzone⟩ := good_point_near_limit A hlim hrs
    (fun n => hα.trans (hden _ _ (hq _) (hout _))) hav
  have hclose := hlim.eventually (ball_mem_nhds a (by norm_num : (0:ℝ) < 1/4))
  have hlarge := hzone.eventually (lt_mem_nhds (show 1-α < 1 by linarith))
  obtain ⟨n, hqn, hzn, hrn, hgood⟩ := (hclose.and
    (hlarge.and ((tendsto_nhdsWithin_iff.mp hrs).2.and (hg.eventually hzout)))).exists
  let m := g n
  have d₁ : dist (q m) z < 1 := by
    change dist (q (g n)) a < 1/4 at hqn
    change dist z a < 1/4 at hz
    linarith [dist_triangle_right (q m) z a, show dist (q m) a < 1/4 from hqn]
  have d₂ : 1 < dist (v m) z := by
    linarith [dist_triangle (u m) (q m) (v m), dist_triangle_right (q m) (v m) z,
      hdist m, hfar m]
  obtain ⟨y, hy, hyz⟩ := (hconn m).intermediate_value (hq m) (hv m)
    (f := fun y => dist y z) (by fun_prop) ⟨d₁.le, d₂.le⟩
  have hyden := hden m y hy (fun b hbmem hyb =>
    hgood b hbmem y (ball_subset_closedBall hyb) hyz)
  have hsum := ballDensity_add_le_one hA hind (show 0 < r (f m) from hrn) hyz
  change 1-α < ballDensity A (r (f m)) z at hzn
  linarith

end Lemmata.ThreeSpaceNine
