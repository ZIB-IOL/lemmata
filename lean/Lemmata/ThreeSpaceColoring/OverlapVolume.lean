module

public import Lemmata.ThreeSpaceColoring.Horizontal
public import Lemmata.ThreeSpaceColoring.Slices
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Asymptotics.Lemmas

/-! # Geometric lower bound on the volume of triple overlaps -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory Metric Set Filter Asymptotics
open scoped Topology

/-- The densities exceed $1/20$ on a whole small ball around a point at which
they exceed $1/10$. The factor $140$ comes from the Lipschitz constant seven. -/
theorem thicken_tripleOverlap (C : ColorClasses 7) {r : ℝ} (hr : 0 < r)
    {x : Space} (hx : x ∈ tripleOverlap C r (1/10)) :
    ball x (r / 140) ⊆ tripleOverlap C r (1/20) := by
  intro y hy
  have persist (i : Fin 7) (hi : 1/10 < ballDensity (C.carrier i) r x) :
      1/20 < ballDensity (C.carrier i) r y := by
    have d := ballDensity_dist_le (C.carrier i) hr y x
    rw [Real.dist_eq, abs_le] at d
    have hb : (7 / r) * dist y x < 1 / 20 := calc
      _ < (7 / r) * (r / 140) := mul_lt_mul_of_pos_left hy (by positivity)
      _ = _ := by field_simp; ring
    linarith [d.1]
  rcases hx with ⟨i,j,l,hij,hil,hjl,hi,hj,hl⟩
  exact ⟨i,j,l,hij,hil,hjl,persist i hi,persist j hj,persist l hl⟩

/-- The fixed compact region on which the analytic upper estimate suffices. -/
@[expose] def overlapRegion : Set Space := cthickening 1 cylinder

theorem isCompact_overlapRegion : IsCompact overlapRegion := isCompact_cylinder.cthickening

/-- At scales $r=1/(n+1)$ the overlap volume is eventually at least a fixed
positive multiple of $r^2$. -/
theorem overlap_volume_lower (C : ColorClasses 7) :
    ∀ᶠ n : ℕ in atTop, let r := 1 / ((n : ℝ) + 1)
      (volume.real (ball (0 : Space) 1) / 140^3) * r^2 ≤
        volume.real (overlapRegion ∩ tripleOverlap C r (1/20)) := by
  let scale (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have ht : Tendsto scale atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun n => by
      change 0 < 1 / ((n : ℝ) + 1); positivity⟩
  filter_upwards [eventually_triple_on_every_disk C (by norm_num : (0 : ℝ) < 1/10)
    (by norm_num) ht] with n hn
  let r := scale n
  have hr : 0 < r := by dsimp [r, scale]; positivity
  have hr1 : r ≤ 1 := by dsimp [r, scale]; rw [div_le_one (by positivity)]; linarith
  let bad := cylinder ∩ tripleOverlap C r (1/10)
  let enlarged := overlapRegion ∩ tripleOverlap C r (1/20)
  have hen : ∀ x ∈ bad, ball x (r/140) ⊆ enlarged := by
    intro x hx y hy
    refine ⟨mem_cthickening_of_dist_le y x 1 cylinder hx.1 ?_, thicken_tripleOverlap C hr hx.2 hy⟩
    exact (show dist y x < r/140 from hy).le.trans (by linarith)
  have hmass : (n + 1 : ℕ) * (r / 140)^3 * volume.real (ball (0 : Space) 1) ≤
      volume.real enlarged := by
    by_contra! hsmall
    obtain ⟨j, hj⟩ := exists_height_avoiding (n := n+1) hr (by positivity : 0 < r/140)
      (by linarith) hen (measure_ne_top_of_subset inter_subset_left isCompact_overlapRegion.measure_lt_top.ne)
      hsmall
    let t := (j.val : ℝ) * r
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      refine ⟨mul_nonneg (by positivity) hr.le, ?_⟩
      change j.val * (1 / ((n : ℝ) + 1)) ≤ 1
      rw [mul_one_div, div_le_one (by positivity)]
      exact_mod_cast j.isLt.le
    obtain ⟨z, hz, htr⟩ := hn t ht'
    exact hj (horizontal t z) ⟨⟨(t,z), ⟨ht', closedBall_subset_closedBall (by norm_num) hz⟩, rfl⟩, htr⟩ rfl
  change _ ≤ volume.real enlarged
  convert hmass using 1
  dsimp [r, scale]
  push_cast
  field_simp

/-- In particular, a proper seven-color palette precludes the little-o volume
estimate on the fixed compact region. -/
theorem overlap_volume_not_littleO (C : ColorClasses 7) :
    ¬ (fun r : ℝ => volume.real (overlapRegion ∩ tripleOverlap C r (1/20)))
      =o[𝓝[>] 0] (fun r => r^2) := by
  intro ho
  let c := volume.real (ball (0 : Space) 1) / 140^3
  have hc : 0 < c := by
    have hv := ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume
      (nonempty_ball.mpr (by norm_num : (0 : ℝ) < 1)) : 0 < volume (ball (0 : Space) 1)).ne'
      measure_ball_lt_top.ne
    exact div_pos hv (by norm_num)
  let s (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ht : Tendsto s atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun n => by
      change 0 < 1 / ((n : ℝ) + 1); positivity⟩
  obtain ⟨n, hlo, hhi⟩ := ((overlap_volume_lower C).and
    (ht.eventually (ho.def (half_pos hc)))).exists
  change c * (s n)^2 ≤ volume.real (overlapRegion ∩ tripleOverlap C (s n) (1/20)) at hlo
  simp only [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, abs_of_nonneg (sq_nonneg (s n))] at hhi
  have hpos : 0 < s n := by dsimp [s]; positivity
  nlinarith [mul_pos (half_pos hc) (sq_pos_of_pos hpos)]

end Lemmata.ThreeSpaceColoring
