module

public import Lemmata.SpanningTreeXcLowerBound.Statement
public import Mathlib

@[expose] public section

/-!
# Binomial moments

The generating function and two inverse moments of a binomial random variable (Lemma 2.7 of the
accompanying manuscript). The formal proof of the uniform cap does not use them, since it counts
the outcomes of the experiments directly instead of averaging over the sizes of random sets.
-/

namespace Lemmata.SpanningTreeXcLowerBound
open Finset


private lemma binomWeight_generating (N : ℕ) (γ s : ℝ) :
    (∑ k ∈ range (N + 1), binomWeight N k γ * s ^ k) = (1 - γ + γ * s) ^ N := by
  calc
    (∑ k ∈ range (N + 1), binomWeight N k γ * s ^ k) =
        ∑ k ∈ range (N + 1), (γ * s) ^ k * (1 - γ) ^ (N - k) * (N.choose k : ℝ) := by
      apply sum_congr rfl
      intro k _
      simp only [binomWeight, mul_pow]
      ring
    _ = (γ * s + (1 - γ)) ^ N := (add_pow _ _ _).symm
    _ = (1 - γ + γ * s) ^ N := by rw [add_comm (γ * s)]

private lemma binomWeight_sum (N : ℕ) (γ : ℝ) :
    (∑ k ∈ range (N + 1), binomWeight N k γ) = 1 := by
  simpa using binomWeight_generating N γ 1

private lemma binomWeight_nonneg (N k : ℕ) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    0 ≤ binomWeight N k γ := by
  have : 0 ≤ 1 - γ := sub_nonneg.mpr h1
  unfold binomWeight
  positivity

private lemma binomWeight_shift_sum_le_one (N r : ℕ) {γ : ℝ}
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    (∑ k ∈ range (N + 1), binomWeight (N + r) (k + r) γ) ≤ 1 := by
  calc
    (∑ k ∈ range (N + 1), binomWeight (N + r) (k + r) γ) =
        ∑ m ∈ (range (N + 1)).image (fun k => k + r), binomWeight (N + r) m γ := by
      rw [sum_image]
      intro a _ b _ hab
      exact Nat.add_right_cancel hab
    _ ≤ ∑ m ∈ range (N + r + 1), binomWeight (N + r) m γ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro m hm
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
        simp only [mem_range] at hk ⊢
        omega
      · intro m _ _
        exact binomWeight_nonneg (N + r) m h0 h1
    _ = 1 := binomWeight_sum (N + r) γ

private lemma choose_absorb_one (N k : ℕ) :
    ((N : ℝ) + 1) * (N.choose k : ℝ) =
      ((k : ℝ) + 1) * ((N + 1).choose (k + 1) : ℝ) := by
  exact_mod_cast (Nat.add_one_mul_choose_eq N k).trans (Nat.mul_comm _ _)

private lemma choose_absorb_two (N k : ℕ) :
    ((N : ℝ) + 1) * ((N : ℝ) + 2) * (N.choose k : ℝ) =
      ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((N + 2).choose (k + 2) : ℝ) := by
  have h₁ := choose_absorb_one N k
  have h₂ := choose_absorb_one (N + 1) (k + 1)
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_assoc] at h₂
  linear_combination ((N : ℝ) + 2) * h₁ + ((k : ℝ) + 1) * h₂

private lemma binomWeight_absorb_two (N k : ℕ) (γ : ℝ) :
    binomWeight N k γ / (((k : ℝ) + 1) * ((k : ℝ) + 2)) *
        (((N : ℝ) + 1) * ((N : ℝ) + 2) * γ ^ 2) =
      binomWeight (N + 2) (k + 2) γ := by
  have hk1 : (k : ℝ) + 1 ≠ 0 := ne_of_gt (by positivity)
  have hk2 : (k : ℝ) + 2 ≠ 0 := ne_of_gt (by positivity)
  unfold binomWeight
  rw [Nat.add_sub_add_right, pow_add]
  field_simp [hk1, hk2]
  linear_combination (γ ^ k * γ ^ 2 * (1 - γ) ^ (N - k)) * choose_absorb_two N k

private lemma binomWeight_moment_two (N : ℕ) {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) :
    (∑ k ∈ range (N + 1), binomWeight N k γ / (((k : ℝ) + 1) * ((k : ℝ) + 2)))
      ≤ 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2) * γ ^ 2) := by
  apply (le_div_iff₀ (by positivity :
    0 < ((N : ℝ) + 1) * ((N : ℝ) + 2) * γ ^ 2)).mpr
  calc
    (∑ k ∈ range (N + 1), binomWeight N k γ / (((k : ℝ) + 1) * ((k : ℝ) + 2))) *
        (((N : ℝ) + 1) * ((N : ℝ) + 2) * γ ^ 2) =
        ∑ k ∈ range (N + 1), binomWeight (N + 2) (k + 2) γ := by
      rw [sum_mul]
      exact sum_congr rfl (fun k _ => binomWeight_absorb_two N k γ)
    _ ≤ 1 := binomWeight_shift_sum_le_one N 2 h0.le h1

private lemma choose_absorb_three (N k : ℕ) :
    ((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3) * (N.choose k : ℝ) =
      ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) *
        ((N + 3).choose (k + 3) : ℝ) := by
  have h₂ := choose_absorb_two N k
  have h₃ := choose_absorb_one (N + 2) (k + 2)
  simp only [Nat.cast_add, Nat.cast_ofNat, Nat.add_assoc] at h₃
  linear_combination ((N : ℝ) + 3) * h₂ + (((k : ℝ) + 1) * ((k : ℝ) + 2)) * h₃

private lemma binomWeight_absorb_three (N k : ℕ) (γ : ℝ) :
    binomWeight N k γ / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3)) *
        (((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3) * γ ^ 3) =
      binomWeight (N + 3) (k + 3) γ := by
  have hk1 : (k : ℝ) + 1 ≠ 0 := ne_of_gt (by positivity)
  have hk2 : (k : ℝ) + 2 ≠ 0 := ne_of_gt (by positivity)
  have hk3 : (k : ℝ) + 3 ≠ 0 := ne_of_gt (by positivity)
  unfold binomWeight
  rw [Nat.add_sub_add_right, pow_add]
  field_simp [hk1, hk2, hk3]
  linear_combination (γ ^ k * γ ^ 3 * (1 - γ) ^ (N - k)) * choose_absorb_three N k

private lemma binomWeight_moment_three (N : ℕ) {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) :
    (∑ k ∈ range (N + 1), binomWeight N k γ /
      (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3)))
      ≤ 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3) * γ ^ 3) := by
  apply (le_div_iff₀ (by positivity :
    0 < ((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3) * γ ^ 3)).mpr
  calc
    (∑ k ∈ range (N + 1), binomWeight N k γ /
        (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3))) *
        (((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3) * γ ^ 3) =
        ∑ k ∈ range (N + 1), binomWeight (N + 3) (k + 3) γ := by
      rw [sum_mul]
      exact sum_congr rfl (fun k _ => binomWeight_absorb_three N k γ)
    _ ≤ 1 := binomWeight_shift_sum_le_one N 3 h0.le h1

/-- Binomial moments (see `BinomialMoments`). -/
theorem binomial_moments_aux (N : ℕ) {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) (s : ℝ) :
    (∑ k ∈ range (N + 1), binomWeight N k γ * s ^ k) = (1 - γ + γ * s) ^ N ∧
    (∑ k ∈ range (N + 1), binomWeight N k γ / (((k : ℝ) + 1) * ((k : ℝ) + 2)))
      ≤ 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2) * γ ^ 2) ∧
    (∑ k ∈ range (N + 1), binomWeight N k γ / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3)))
      ≤ 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3) * γ ^ 3) := by
  exact ⟨binomWeight_generating N γ s,
    binomWeight_moment_two N h0 h1, binomWeight_moment_three N h0 h1⟩

/-- **Binomial moments** of `Bin(N, γ)`. -/
theorem binomial_moments : BinomialMoments := fun N _ h0 h1 s => binomial_moments_aux N h0 h1 s

end Lemmata.SpanningTreeXcLowerBound

