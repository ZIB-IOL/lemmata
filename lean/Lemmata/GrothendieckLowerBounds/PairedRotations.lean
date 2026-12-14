module

public import Lemmata.GrothendieckLowerBounds.LogThreshold

public section

namespace Lemmata.GrothendieckLowerBounds

open Finset

/-- A high score on one orientation restricts the maximizing signs at its
half-turn. It suffices to check only the assignments passing all row tests. -/
theorem paired_score {n m : ℕ} (H : Fin m → ℝ) (G : BellMatrix n m)
    (g : Fin m → ℝ) {U : ℝ} (hg : ∀ j, |g j| ≤ 1) (high : U < ∑ j, H j * g j)
    (pairs : ∀ d : Fin n → ℝ, IsSign d →
      (∀ i, 2 * U < ∑ j, |2 * H j + d i * G i j|) →
      ∑ j, |H j + ∑ i, d i * G i j| ≤ 2 * U) :
    (∑ j, H j * g j) + ∑ i, |∑ j, G i j * g j| ≤ 2 * U := by
  let d : Fin n → ℝ := fun i => if 0 ≤ ∑ j, G i j * g j then 1 else -1
  have signs : IsSign d := by
    intro i
    dsimp [d]
    split <;> simp
  have best (i) : d i * (∑ j, G i j * g j) = |∑ j, G i j * g j| := by
    dsimp [d]
    split
    · rename_i h
      rw [one_mul, abs_of_nonneg h]
    · rename_i h
      rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  have norm (f : Fin m → ℝ) : ∑ j, f j * g j ≤ ∑ j, |f j| := by
    refine sum_le_sum fun j _ => (le_abs_self (f j * g j)).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hg j)
  have passes (i) : 2 * U < ∑ j, |2 * H j + d i * G i j| := by
    apply lt_of_lt_of_le _ (norm fun j => 2 * H j + d i * G i j)
    simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum, best]
    linarith only [high, abs_nonneg (∑ j, G i j * g j)]
  apply le_trans _ (pairs d signs passes)
  apply le_trans _ (norm fun j => H j + ∑ i, d i * G i j)
  simp only [add_mul, sum_add_distrib, sum_mul, mul_assoc]
  rw [sum_comm (f := fun j i => d i * (G i j * g j))]
  simp only [← mul_sum, best, le_refl]

/-- The angular integration gives upper bounds for the good and exceptional
weights and an additive error. The bad weight multiplies the unknown score. -/
theorem paired_endpoint {M a b e : ℝ} (ha : a ≤ 0.998001210969)
    (hb : b ≤ 0.001974497465) (he : e ≤ 0.000025427801)
    (hM : M ≤ max 0.692600 (a * 0.692720000004 + b * M + e)) :
    M < 0.692728618 := by
  rcases le_max_iff.mp hM with small | large
  · linarith only [small]
  by_contra! h
  have pos : 0 ≤ M := by linarith only [h]
  linarith only [large, ha, he, h, mul_le_mul_of_nonneg_right hb pos]

private theorem paired_transfer {n m : ℕ} (H : BellMatrix n m)
    (x : Fin n → Fin 3 → ℝ) (y : Fin m → Fin 3 → ℝ)
    {M r s t : ℝ} (hM : M ≤ 0.692728618)
    (hc : ClassicalUpper H M) (hx : UnitVectors x) (hy : UnitVectors y)
    (hs : 0 ≤ s) (hr : s ≤ r) (ht : t * 0.692728618 < s ^ 2)
    (hQ : r ^ 2 ≤ vectorObj H x y) : GrothendieckLowerBound 3 t := by
  refine ⟨n, m, H, 0.692728618, by norm_num, fun d hd => (hc d hd).trans hM,
    x, y, hx, hy, ?_⟩
  exact (ht.trans_le (pow_le_pow_left₀ hs hr 2)).trans_le hQ

/-- At quadrature order 900 a direct Legendre root estimate suffices. -/
theorem order_three_paired_grid {n m : ℕ} (H : BellMatrix n m)
    (x : Fin n → Fin 3 → ℝ) (y : Fin m → Fin 3 → ℝ)
    {M r : ℝ} (hM : M ≤ 0.692728618)
    (hc : ClassicalUpper H M) (hx : UnitVectors x) (hy : UnitVectors y)
    (hr : 0.9999964 ≤ r) (hQ : r ^ 2 ≤ vectorObj H x y) :
    GrothendieckLowerBound 3 1.44355635 :=
  paired_transfer H x y hM hc hx hy (by norm_num) hr (by norm_num) hQ

/-- The paired spherical estimates and a sufficiently fine quadrature witness
imply the strict order-three bound. Integration and enumeration are external. -/
theorem order_three_paired {n m : ℕ} (H : BellMatrix n m)
    (x : Fin n → Fin 3 → ℝ) (y : Fin m → Fin 3 → ℝ)
    {M a b e r : ℝ} (ha : a ≤ 0.998001210969)
    (hb : b ≤ 0.001974497465) (he : e ≤ 0.000025427801)
    (hM : M ≤ max 0.692600 (a * 0.692720000004 + b * M + e))
    (hc : ClassicalUpper H M) (hx : UnitVectors x) (hy : UnitVectors y)
    (hr : 1 - 1 / (10 : ℝ) ^ 12 ≤ r) (hQ : r ^ 2 ≤ vectorObj H x y) :
    GrothendieckLowerBound 3 1.44356675 :=
  paired_transfer H x y (paired_endpoint ha hb he hM).le hc hx hy (by norm_num) hr
    (by norm_num) hQ

end Lemmata.GrothendieckLowerBounds
