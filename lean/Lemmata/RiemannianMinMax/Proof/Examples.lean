module

public import Lemmata.RiemannianMinMax.Statement

public section

namespace Lemmata.RiemannianMinMax.Proof

open Lemmata.Riemannian

theorem one_slice_sup_compact_counterexample : OneSliceSupCompactCounterexample := by
  dsimp only [OneSliceSupCompactCounterexample]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx z hz t ht
    have h := (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1) hx hz (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)
    change x + t * (z - x) ∈ Set.Icc (0 : ℝ) 1
    convert h using 1
    simp only [smul_eq_mul]
    ring
  · intro x hx z hz t ht
    have h := (convex_Ici (𝕜 := ℝ) (0 : ℝ)) hx hz (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)
    change x + t * (z - x) ∈ Set.Ici (0 : ℝ)
    convert h using 1
    simp only [smul_eq_mul]
    ring
  · intro y _ x _ z _ t _
    change (x + t * (z - x)) ^ 2 + (2 * (x + t * (z - x)) - 1) * y ≤
      (1 - t) * (x ^ 2 + (2 * x - 1) * y) + t * (z ^ 2 + (2 * z - 1) * y) -
        2 / 2 * (t * (1 - t)) * dist x z ^ 2
    rw [Real.dist_eq, sq_abs]
    exact le_of_eq (by ring)
  · intro x _ y _ z _ t _
    change -(x ^ 2 + (2 * x - 1) * (y + t * (z - y))) ≤
      (1 - t) * -(x ^ 2 + (2 * x - 1) * y) + t * -(x ^ 2 + (2 * x - 1) * z)
    exact le_of_eq (by ring)
  · intro y _
    exact (by fun_prop : Continuous (fun x : ℝ => x ^ 2 + (2 * x - 1) * y)).continuousOn
      |>.lowerSemicontinuousOn
  · intro x _
    exact (by fun_prop : Continuous (fun y : ℝ => x ^ 2 + (2 * x - 1) * y)).continuousOn
      |>.upperSemicontinuousOn
  · intro c
    convert isCompact_Icc (a := (0 : ℝ)) (b := -c) using 1
    ext y
    change (0 ≤ y ∧ c ≤ 0 ^ 2 + (2 * 0 - 1) * y) ↔ (0 ≤ y ∧ y ≤ -c)
    constructor
    · rintro ⟨hy, hc⟩
      exact ⟨hy, by linarith only [hc]⟩
    · rintro ⟨hy, hc⟩
      exact ⟨hy, by linarith only [hc]⟩
  · rintro ⟨C, hC⟩
    have h := hC ⟨max C 0, le_max_right _ _, rfl⟩
    change (1 : ℝ) ^ 2 + (2 * 1 - 1) * max C 0 ≤ C at h
    linarith only [h, le_max_left C 0]

end Lemmata.RiemannianMinMax.Proof
