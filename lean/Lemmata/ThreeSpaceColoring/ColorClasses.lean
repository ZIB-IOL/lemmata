module

public import Lemmata.ThreeSpaceColoring.BallDensity

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory Set Metric

/-- Borel cores of a Lebesgue coloring. They cover almost every point and
retain pointwise unit-distance independence. -/
structure ColorClasses (k : ℕ) where
  carrier : Fin k → Set Space
  measurable : ∀ i, MeasurableSet (carrier i)
  disjoint : Pairwise (Function.onFun Disjoint carrier)
  cover : ∀ᵐ x ∂volume, ∃ i, x ∈ carrier i
  independent : ∀ i, ∀ x ∈ carrier i, ∀ y ∈ carrier i, dist x y ≠ 1

theorem colorClasses_of_coloring {k : ℕ} {c : Space → Fin k}
    (hm : LebesgueColoring c) (hp : Proper c) : Nonempty (ColorClasses k) := by
  classical
  choose A hsub hmeas hagree using fun i => (hm i).exists_measurable_subset_ae_eq
  refine ⟨⟨A, hmeas, ?_, ?_, ?_⟩⟩
  · intro i j hij
    exact disjoint_left.mpr fun x hx hy => hij ((hsub i hx).symm.trans (hsub j hy))
  · filter_upwards [ae_all_iff.mpr hagree] with x hx
    refine ⟨c x, ?_⟩
    exact (hx (c x)).symm ▸ (show x ∈ {y | c y = c x} from rfl)
  · intro i x hx y hy d
    exact hp x y d ((hsub i hx).trans (hsub i hy).symm)

/-- Ball densities of the cores form a partition of unity at every center. -/
theorem ColorClasses.sum_ballDensity {k : ℕ} (C : ColorClasses k) (x : Space)
    {r : ℝ} (hr : 0 < r) : ∑ i, ballDensity (C.carrier i) r x = 1 := by
  classical
  let B := closedBall x r
  let S (i : Fin k) := C.carrier i ∩ B
  have heq : (⋃ i, S i) =ᵐ[volume] B := by
    filter_upwards [C.cover] with z hz
    obtain ⟨i, hi⟩ := hz
    apply propext
    exact ⟨fun h => (mem_iUnion.mp h).elim fun _ hx => hx.2,
      fun h => mem_iUnion.mpr ⟨i, hi, h⟩⟩
  have hd : Pairwise (Function.onFun Disjoint S) := fun i j h =>
    (C.disjoint h).mono inter_subset_left inter_subset_left
  have hs := measureReal_iUnion_fintype (μ := volume) hd
    (fun i => (C.measurable i).inter measurableSet_closedBall)
    (fun _ => measure_ne_top_of_subset inter_subset_right measure_closedBall_lt_top.ne)
  rw [measureReal_congr heq] at hs
  have hB := ENNReal.toReal_pos (measure_closedBall_pos volume x hr).ne' measure_closedBall_lt_top.ne
  simp only [ballDensity, ← Finset.sum_div]
  exact (div_eq_one_iff_eq (ne_of_gt hB)).mpr hs.symm

end Lemmata.ThreeSpaceColoring
