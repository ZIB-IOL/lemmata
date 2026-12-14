module

public import Lemmata.SpanningTreeXcLowerBound.Cap.RegularCharge
-- As in `SpanningTreeSymmetricEF.GraphBridge`: supplemental import that permits kernel-checked
-- unfolding of `subtourSlack`/`edgeValue`; the public dependencies are the modules above.
import all Lemmata.SpanningTreeMinSplit.Trees

@[expose] public section
namespace Lemmata.SpanningTreeXcLowerBound.Cap
open Lemmata.SpanningTreeMinSplit Lemmata.SpanningTreeXcLowerBound Finset
open Lemmata.ExtendedFormulations (NonnegativeFactorization nonnegativeRank nonnegativeRank_le le_nonnegativeRank)
open scoped Classical
noncomputable section

variable {n : ℕ}

def regularProb (p : ℝ) (A : Set (Subtour n)) :=
  (Fintype.card (Triple n) : ℝ)⁻¹ * ∑ x : Fin n → Bool, ∑ b ∈ onSet x, ∑ u ∈ legalTriples A x b, regularMass p A (spine u) x

private theorem ground_count (n : ℕ) (b : Fin n) : (∑ x : Fin n → Bool, if x b then (1:ℝ) else 0) = 2^(n-1) := by
  let P (i : Fin n) (l : Bool) := i = b → l = true
  have H := cylinder (fun (_ : Fin n) (_ : Bool) => (1:ℝ)) P
  have h (x : Fin n → Bool) : (∀ i, P i (x i)) ↔ x b = true := by simp [P]
  have law (i : Fin n) : (∑ l, if P i l then (1:ℝ) else 0) = if i ∈ (univ.erase b) then 2 else 1 := by
    by_cases hi : i = b <;> simp [P,hi]
  calc
    _ = ∑ z : Fin n → Bool, if ∀ i, P i (z i) then ∏ _i : Fin n, (1:ℝ) else 0 := by simp only [h,prod_const_one]
    _ = ∏ i, ∑ l, if P i l then (1:ℝ) else 0 := by
      convert H using 1
      · apply sum_congr (Finset.ext fun i => by simp); intro z _; split_ifs <;> rfl
      · apply prod_congr rfl; intro i _; apply sum_congr rfl; intro l _; split_ifs <;> rfl
    _ = _ := by simp_rw [law]; rw [Fintype.prod_ite_mem,prod_const,card_erase_of_mem (mem_univ b),card_univ,Fintype.card_fin]

private theorem count_all (n : ℕ) : (∑ x : Fin n → Bool, ((onSet x).card:ℝ)) = n*(2:ℝ)^(n-1) := by
  calc
    _ = ∑ x : Fin n → Bool, ∑ b, if x b then (1:ℝ) else 0 := by
      apply sum_congr rfl; intro x _; simp [onSet,sum_boole]
    _ = _ := by rw [sum_comm]; simp_rw [ground_count]; simp

theorem regular_total (hn : 3 ≤ n) (A : Set (Subtour n)) :
    (∑ j ∈ levels n, regularProb (prob j) A) ≤ 48 / (((n:ℝ)-1)*(n-2)) := by
  let w := (1/2:ℝ)^(n-3)
  have wn : 0 ≤ w := by unfold w; positivity
  have localSum (x : Fin n → Bool) (b : Fin n) :
      (∑ j ∈ levels n, ∑ u ∈ legalTriples A x b, regularMass (prob j) A (spine u) x) ≤ w*12 := by
    calc
      _ ≤ ∑ j ∈ levels n, w*6 * kernel (forbidden A (onSet x) b).card (2*prob j) := by
        apply sum_le_sum; intro j hj; obtain ⟨hl,hu⟩ := level_bounds hj; exact regular_charge hl hu A x b
      _ ≤ _ := by rw [← mul_sum]; have H := mul_le_mul_of_nonneg_left (dyadic_kernel_levels n (forbidden A (onSet x) b).card) (show 0 ≤ w*6 by positivity); linarith
  have full : (∑ j ∈ levels n, ∑ x : Fin n → Bool, ∑ b ∈ onSet x, ∑ u ∈ legalTriples A x b, regularMass (prob j) A (spine u) x) ≤ n * (2:ℝ)^(n-1) * (w*12) := by
    rw [sum_comm]; calc
      _ ≤ ∑ x : Fin n → Bool, ∑ _b ∈ onSet x, w*12 := by
        apply sum_le_sum; intro x _; rw [sum_comm]; apply sum_le_sum; intro b _; exact localSum x b
      _ = _ := by simp_rw [sum_const,nsmul_eq_mul]; rw [← sum_mul,count_all]
  have Hn : (3:ℝ) ≤ n := by exact_mod_cast hn
  have N₁ : (n:ℝ) - 1 ≠ 0 := by linarith
  have N₂ : (n:ℝ) - 2 ≠ 0 := by linarith
  have N : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have exp : (2:ℝ)^(n-1) * w = 4 := by
    rw [show n-1 = (n-3)+2 by omega, pow_add]; unfold w; rw [div_pow]; field_simp; ring
  unfold regularProb; rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left full (by positivity)).trans (le_of_eq ?_)
  rw [triple_card, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]
  push_cast; field_simp; nlinarith only [exp]

end
end Lemmata.SpanningTreeXcLowerBound.Cap
