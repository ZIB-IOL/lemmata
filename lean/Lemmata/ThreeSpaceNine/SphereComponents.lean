module

public import Lemmata.ThreeSpaceNine.SphereShells
public import Lemmata.ThreeSpaceNine.CapFractions
public import Lemmata.ThreeSpaceNine.ExceptionalComponents
public import Lemmata.ThreeSpaceNine.RotationFractions

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Metric Filter Set MeasureTheory
open scoped ENNReal Topology

theorem rotationFraction_add_le_one {A : Set UnitSphere} (hA : MeasurableSet A)
    (hind : ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1) {x y : UnitSphere} (hxy : dist x y = 1) (n : ℕ) :
    rotationFraction A n x + rotationFraction A n y ≤ 1 := by
  rw [rotationFraction_eq_frameFraction hA,rotationFraction_eq_frameFraction hA]
  apply window_fraction_pair measurableSet_closedBall (hA.preimage (measurePreserving_orbit y).measurable)
    (measure_ne_top _ _) (ENNReal.toReal_pos (measure_closedBall_pos frameLaw 1 (reciprocalRadius_pos n)).ne' (measure_ne_top _ _))
  exact .of_forall fun U h => hind _ h.1 _ h.2 ((dist_rotate U x y).trans hxy)

private theorem pure_near_limit {A : Set UnitSphere} (hA : MeasurableSet A) {x : UnitSphere}
    {u : ℕ → UnitSphere} {f : ℕ → ℕ} (hu : Tendsto u atTop (𝓝 x)) (hf : Tendsto f atTop atTop)
    (hp : ∀ n, 0 < rotationFraction A (f n) (u n)) {δ : ℝ} (hδ : 0 < δ) {P : UnitSphere → Prop}
    (hP : ∀ᵐ z ∂surface, P z) :
    ∃ z ∈ ball x δ, P z ∧ Tendsto (fun n => rotationFraction A n z) atTop (𝓝 1) := by
  have hr := (tendsto_nhdsWithin_iff.mp reciprocalRadius_tendsto).1.comp hf
  obtain ⟨n,hun,hrn⟩ := ((hu.eventually (ball_mem_nhds x (half_pos hδ))).and
    (hr.eventually (gt_mem_nhds (lt_min (half_pos hδ) (by norm_num : (0:ℝ) < 2))))).exists
  change reciprocalRadius (f n) < min (δ/2) 2 at hrn
  obtain ⟨K,hK,hm⟩ := frameFraction_cap_bound
  have H := hm hA (u n) (reciprocalRadius_pos (f n)) (lt_min_iff.mp hrn).2
  rw [← rotationFraction_eq_frameFraction hA] at H
  have H' := lt_of_lt_of_le (mul_pos (sq_pos_of_pos (reciprocalRadius_pos (f n))) (hp n)) H
  have hmass : surface (A ∩ ball x δ) ≠ 0 := by
    intro he
    have hz : surface (A ∩ closedBall (u n) (reciprocalRadius (f n))) = 0 := by
      apply measure_mono_null (inter_subset_inter_right A _) he
      intro z hz
      exact lt_of_le_of_lt (dist_triangle z (u n) x) (by
        linarith [mem_closedBall.mp hz,mem_ball.mp hun,(lt_min_iff.mp hrn).1])
    simp [measureReal_def,hz] at H'
  obtain ⟨z,hz,h₁,h₂⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hmass ((hP.and (ae_frameFraction_one hA)).filter_mono (ae_mono Measure.restrict_le_self))
  refine ⟨z,hz.2,h₁,?_⟩
  simpa only [rotationFraction_eq_frameFraction hA,reciprocalRadius] using h₂ hz.1

/-- After modifications inside disjoint caps of summable total radii, all
connected positive pieces have diameter at most one plus any fixed error
at sufficiently late scales. -/
theorem sphere_eventually_small_components {A : Set UnitSphere} (hA : MeasurableSet A)
    (hind : ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1) {α η : ℝ} (hα : 0 < α) (hη : 0 < η)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) (B : ℕ → Finset (UnitSphere × ℝ))
    (hb : ∀ n, ∀ a ∈ B n, 0 < a.2 ∧ a.2 < 1/2)
    (hd : ∀ n, (↑(B n) : Set (UnitSphere × ℝ)).PairwiseDisjoint (fun a => closedBall a.1 a.2))
    (hs : Summable (fun n => ∑ a ∈ B n, a.2)) :
    ∀ᶠ n in atTop, ∀ S : Set UnitSphere, IsPreconnected S →
      (∀ x ∈ S, (∀ a ∈ B n, x ∉ ball a.1 a.2) → α < rotationFraction A (k n) x) →
      ∀ u ∈ S, ∀ v ∈ S, dist u v ≤ 1+η := by
  classical
  let δ := min (1/8:ℝ) (η/8)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ ≤ 1/8 := min_le_left ..
  have hδ₂ : δ ≤ η/8 := min_le_right ..
  have hsmall := hs.tendsto_atTop_zero.eventually (gt_mem_nhds (half_pos hδ))
  by_contra hn
  rw [not_eventually] at hn
  push Not at hn
  obtain ⟨f,hf,H⟩ := extraction_of_frequently_atTop (hn.and_eventually hsmall)
  choose S hconn hden u hu v hv hfar using fun n => (H n).1
  have hrad (n) (a) (ha : a ∈ B (f n)) : a.2 ≤ δ/2 := by
    exact (Finset.single_le_sum (f := fun b : UnitSphere × ℝ => b.2) (fun b hb' => (hb _ b hb').1.le) ha).trans
      (show (∑ b ∈ B (f n), b.2) < δ/2 from (H n).2).le
  choose q hq hdist hout using fun n => escape_exceptional_ball (hconn n) (hu n) (hv n)
    hδ.le (show δ < dist (u n) (v n) by linarith [hfar n]) (B (f n)) (hrad n) (hd _)
  obtain ⟨a,g,hg,hlim⟩ := CompactSpace.tendsto_subseq q
  have hgf := hf.tendsto_atTop.comp hg.tendsto_atTop
  have hkg := hk.comp hgf
  obtain ⟨z,hz,hzout,hzone⟩ := pure_near_limit hA hlim hkg
    (fun n => hα.trans (hden _ _ (hq _) (hout _))) hδ (ae_sphere_avoids_exceptional_neighbors B hb hs)
  obtain ⟨n,hqn,hzn,hgood⟩ := ((hlim.eventually (ball_mem_nhds a hδ)).and
    ((hkg.eventually (hzone.eventually (lt_mem_nhds (show 1-α < 1 by linarith)))).and (hgf.eventually hzout))).exists
  let m := g n
  have hnear : dist (q m) z ≤ 2*δ := by
    linarith [dist_triangle_right (q m) z a,show dist (q m) a < δ from hqn,mem_ball.mp hz]
  have hlast : 1 ≤ dist (v m) z := by
    linarith [dist_triangle (u m) (q m) (v m),dist_triangle_right (q m) (v m) z,hdist m,hfar m]
  obtain ⟨y,hy,hyz⟩ := (hconn m).intermediate_value (hq m) (hv m) (f := fun w => dist w z)
    (by fun_prop) ⟨by linarith,hlast⟩
  have hfrac := hden m y hy (fun b hm hyb => hgood b hm y (ball_subset_closedBall hyb) hyz)
  have hsum := rotationFraction_add_le_one hA hind hyz (k (f m))
  change 1-α < rotationFraction A (k (f m)) z at hzn
  linarith

end Lemmata.ThreeSpaceNine
