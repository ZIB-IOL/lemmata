module

public import Lemmata.ThreeSpaceNine.MergeCaps
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

public section

namespace Lemmata.ThreeSpaceNine

open Metric Set MeasureTheory

/-- A distance level in an interval avoids all exceptional closed balls when
their total diameters are smaller than the interval length. -/
theorem exists_clear_level {X : Type*} [MetricSpace X] (p : X) (B : Finset (X × ℝ))
    (hr : ∀ a ∈ B, 0 ≤ a.2) {s t : ℝ} (h : 2*∑ a ∈ B, a.2 < t-s) :
    ∃ R ∈ Ioo s t, ∀ b ∈ B, Disjoint (sphere p R) (closedBall b.1 b.2) := by
  classical
  let I (a : X × ℝ) := Icc (dist a.1 p-a.2) (dist a.1 p+a.2)
  have hi (a) (ha : a ∈ B) : volume.real (I a) = 2*a.2 := by
    rw [measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith [hr a ha])]
    ring
  have hsum : volume.real (⋃ a ∈ B, I a) ≤ 2*∑ a ∈ B, a.2 := by
    rw [Finset.mul_sum]
    exact (measureReal_biUnion_finset_le B I).trans (Finset.sum_le_sum fun a ha => (hi a ha).le)
  have hst : s < t := by linarith [Finset.sum_nonneg hr]
  have hnot : ¬ Ioo s t ⊆ ⋃ a ∈ B, I a := by
    intro hs
    have H := (measureReal_mono (μ := volume) hs (measure_biUnion_ne_top B.finite_toSet
      (fun a _ => isCompact_Icc.measure_lt_top.ne))).trans hsum
    rw [measureReal_def,Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr hst.le)] at H
    linarith
  obtain ⟨R,hR,hn⟩ := not_subset.mp hnot
  refine ⟨R,hR,fun b hb => disjoint_left.mpr fun x hx hx' => hn (mem_iUnion₂.mpr ⟨b,hb,?_⟩)⟩
  have he : dist x p = R := hx
  have hd : dist x b.1 ≤ b.2 := hx'
  exact ⟨by linarith [dist_triangle_left b.1 p x],by linarith [dist_triangle x b.1 p]⟩

end Lemmata.ThreeSpaceNine
