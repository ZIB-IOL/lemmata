module

public import Lemmata.ThreeSpaceNine.CapFractions
public import Lemmata.ThreeSpaceNine.ExceptionalBalls
public import Lemmata.ThreeSpaceNine.PersistentPairs

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter Asymptotics
open scoped ENNReal NNReal Topology

/-- On a buffered spherical patch, a missing edge has only a small total
radius of points where both rotation fractions reach the threshold. -/
theorem sphere_small_total_radius {A D : Set UnitSphere} (hA : MeasurableSet A) (hD : MeasurableSet D)
    {x : UnitSphere} {R α : ℝ} (hR : 0 < R) (hα : 0 < α)
    (ho : (fun r => (surface.prod surface).real (pairWindow A D (ball x R) r))
      =o[𝓝[>] (0:ℝ)] (fun r => r^3)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ B : Finset UnitSphere,
      {y ∈ closedBall x (R/2) | α ≤ frameFraction A r y ∧ α ≤ frameFraction D r y}
        ⊆ ⋃ y ∈ B, ball y (3*r) ∧ B.card * (3*r) < ε := by
  classical
  obtain ⟨K,hK,hm⟩ := frameFraction_cap_bound
  let c := α/K
  have hc : 0 < c := div_pos hα hK
  have ht : Tendsto (fun r : ℝ => 3*r) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using
      (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.const_mul (3:ℝ)).continuousAt.tendsto :
        Tendsto (fun r : ℝ => 3*r) (𝓝[>] 0) (𝓝 (3*0))),
      (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).mono fun _ hr => mul_pos (by norm_num : (0:ℝ) < 3) hr⟩
  have hl := (ho.comp_tendsto ht).bound (show 0 < ε*c^2/162 by positivity)
  have hscale : ∀ᶠ r in 𝓝[>] (0:ℝ), r < min 2 (R/2) :=
    nhdsWithin_le_nhds (gt_mem_nhds (lt_min (by norm_num) (half_pos hR)))
  filter_upwards [self_mem_nhdsWithin,hscale,hl] with r hr hs hmass
  change 0 < r at hr
  let E := {y ∈ closedBall x (R/2) | α ≤ frameFraction A r y ∧ α ≤ frameFraction D r y}
  obtain ⟨B,hB,hcov,hsep⟩ := finite_packing_cover (isCompact_univ.totallyBounded.subset (subset_univ E)) hr
  refine ⟨B,hcov.trans (iUnion₂_mono fun _ _ => closedBall_subset_ball (by linarith)),?_⟩
  let cap (y : UnitSphere) := closedBall y r
  let T (y : UnitSphere) := (A ∩ cap y) ×ˢ (D ∩ cap y)
  have low {F : Set UnitSphere} (hF : MeasurableSet F) {y : UnitSphere} (hy : α ≤ frameFraction F r y) :
      c*r^2 ≤ surface.real (F ∩ cap y) := by
    have H := (mul_le_mul_of_nonneg_left hy (sq_nonneg r)).trans (hm hF y hr (lt_min_iff.mp hs).1)
    rw [show c*r^2 = (r^2*α)/K by dsimp [c]; ring,div_le_iff₀ hK]
    linarith
  have hlow (y) (hy : y ∈ B) : (c*r^2)^2 ≤ (surface.prod surface).real (T y) := by
    rw [measureReal_def,Measure.prod_prod,ENNReal.toReal_mul,pow_two]
    exact mul_le_mul (low hA (hB hy).2.1) (low hD (hB hy).2.2) (by positivity) measureReal_nonneg
  have hd : (↑B : Set UnitSphere).PairwiseDisjoint T := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro p hp hq
    exact disjoint_left.mp (closedBall_disjoint_closedBall (by linarith [hsep ha hb hab] : r+r < dist a b)) hp.1.2 hq.1.2
  have hsub : (⋃ y ∈ B, T y) ⊆ pairWindow A D (ball x R) (3*r) := by
    intro p hp
    obtain ⟨y,hy,hp⟩ := mem_iUnion₂.mp hp
    have hd' : dist y x ≤ R/2 := (hB hy).1
    have buf {z} (hz : z ∈ cap y) : z ∈ ball x R := by
      have hh : dist z y ≤ r := hz
      exact lt_of_le_of_lt (dist_triangle z y x) (by linarith [(lt_min_iff.mp hs).2])
    refine ⟨⟨⟨buf hp.1.2,hp.1.1⟩,buf hp.2.2,hp.2.1⟩,?_⟩
    exact lt_of_le_of_lt (dist_triangle_right p.1 p.2 y) (by
      linarith [show dist p.1 y ≤ r from hp.1.2,show dist p.2 y ≤ r from hp.2.2])
  have H := measureReal_mono (μ := surface.prod surface) hsub (measure_ne_top _ _)
  rw [measureReal_biUnion_finset hd (fun _ _ => (hA.inter measurableSet_closedBall).prod
    (hD.inter measurableSet_closedBall)) (fun _ _ => measure_ne_top _ _)] at H
  have hcount := (Finset.sum_le_sum hlow).trans H
  simp only [Finset.sum_const,nsmul_eq_mul] at hcount
  change ‖(surface.prod surface).real (pairWindow A D (ball x R) (3*r))‖ ≤ (ε*c^2/162)*‖(3*r)^3‖ at hmass
  rw [Real.norm_of_nonneg measureReal_nonneg,Real.norm_of_nonneg (by positivity)] at hmass
  have he : (B.card*(3*r))*(c^2*r^3) ≤ (ε/2)*(c^2*r^3) := by
    nlinarith only [hcount.trans hmass]
  exact (le_of_mul_le_mul_right he (by positivity)).trans_lt (by linarith)

end Lemmata.ThreeSpaceNine
