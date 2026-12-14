module

public import Lemmata.SpanningTreeXcLowerBound.Cap.Witness
-- As in `SpanningTreeSymmetricEF.GraphBridge`: supplemental import that permits kernel-checked
-- unfolding of `subtourSlack`/`edgeValue`; the public dependencies are the modules above.
import all Lemmata.SpanningTreeMinSplit.Trees

@[expose] public section
namespace Lemmata.SpanningTreeXcLowerBound.Cap
open Lemmata.SpanningTreeMinSplit Lemmata.SpanningTreeXcLowerBound
open Lemmata.ExtendedFormulations (NonnegativeFactorization nonnegativeRank nonnegativeRank_le le_nonnegativeRank)
open scoped Classical
noncomputable section

def levels (n : ℕ) := Finset.Icc 4 (Nat.log 2 n / 4)
def prob (j : ℕ) : ℝ := ((1:ℝ)/2)^j

theorem level_bounds {n j : ℕ} (hj : j ∈ levels n) : 0 < prob j ∧ prob j ≤ 1/16 := by
  have h := (Finset.mem_Icc.mp hj).1
  refine ⟨by unfold prob; positivity, ?_⟩
  calc prob j ≤ (1/2:ℝ)^4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
       _ = _ := by norm_num

def sampleWeight {n : ℕ} (z : ↥(levels n) × Draw n) : ℝ := n.choose 2 * trueWeight (prob z.1.val) z.2

theorem sample_total {n : ℕ} (hn : 3 ≤ n) : (∑ z : ↥(levels n) × Draw n, sampleWeight z) =
    ↑(n.choose 2 * (Nat.log 2 n / 4 - 3)) := by
  have hc : Fintype.card ↥(levels n) = Nat.log 2 n / 4 - 3 := by
    rw [Fintype.card_coe, levels, Nat.card_Icc]; omega
  rw [Fintype.sum_prod_type]
  simp only [sampleWeight, ← Finset.mul_sum, trueWeight_sum hn, mul_one]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hc, Nat.cast_mul, mul_comm]

def budget (n : ℕ) (A : Set (Subtour n)) :=
  (n.choose 2 : ℝ) * ∑ j : ↥(levels n), twoProb (prob j.val) A

theorem sample_cap_le_budget {n : ℕ} (A : Set (Subtour n)) (B : Set (Tree n))
    (pos : ∀ i ∈ A, ∀ j ∈ B, 0 < subtourSlack j i.val) :
    mass sampleWeight (fun z : ↥(levels n) × Draw n => row z.2 ∈ A ∧ col z.2 ∈ B) ≤ budget n A := by
  unfold mass budget sampleWeight
  rw [Fintype.sum_prod_type, Finset.mul_sum]; apply Finset.sum_le_sum; intro j _
  obtain ⟨h,h'⟩ := level_bounds j.property
  have H := mul_le_mul_of_nonneg_left (rectangle_le_two h h' A B pos) (show (0:ℝ) ≤ n.choose 2 by positivity)
  simpa only [mass, Finset.mul_sum, mul_ite, mul_zero] using H

/-- Transfer target for the still separate regular/exceptional estimate. -/
theorem rank_of_budget {n : ℕ} (hn : 3 ≤ n) (cap : ∀ A, budget n A ≤ 25) :
    ((n.choose 2 * (Nat.log 2 n / 4 - 3) / 25 : ℕ) : ℕ∞) ≤ nonnegativeRank (fullSlack n) := by
  apply full_rank_of_witness (fun z : ↥(levels n) × Draw n => row z.2) (fun z => col z.2) sampleWeight
    (fun z => mul_nonneg (by positivity) (trueWeight_nonneg (level_bounds z.1.property).1 (level_bounds z.1.property).2 _))
    (fun z => by rw [unit_entry]; norm_num) 25 (by norm_num)
  · rw [sample_total hn]; exact_mod_cast Nat.div_mul_le_self (n.choose 2 * (Nat.log 2 n / 4 - 3)) 25
  · intro A B pos; exact (sample_cap_le_budget A B pos).trans (cap A)

end
end Lemmata.SpanningTreeXcLowerBound.Cap
