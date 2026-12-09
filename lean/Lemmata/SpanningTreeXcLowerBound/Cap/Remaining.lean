module

public import Lemmata.SpanningTreeXcLowerBound.Cap.Partition
public import Lemmata.SpanningTreeXcLowerBound.Cap.FinalScalar
-- As in `SpanningTreeSymmetricEF.GraphBridge`: supplemental import that permits kernel-checked
-- unfolding of `subtourSlack`/`edgeValue`; the public dependencies are the modules above.
import all Lemmata.SpanningTreeMinSplit.Trees

@[expose] public section
namespace Lemmata.SpanningTreeXcLowerBound.Cap
open Lemmata.SpanningTreeMinSplit Lemmata.SpanningTreeXcLowerBound Finset
open Lemmata.ExtendedFormulations (NonnegativeFactorization nonnegativeRank nonnegativeRank_le le_nonnegativeRank)
open scoped Classical
noncomputable section

/-- The outstanding numerical estimate is on the specific exceptional event from
`two_partition`, not a cap hypothesis on arbitrary rectangles. -/
def exceptionTarget (n : ℕ) (A : Set (Subtour n)) := ∀ j ∈ levels n,
  exceptionProb (prob j) A ≤ 1/(n:ℝ)^7 + 75*Real.log n*4^j/((n:ℝ)*(n-1)*(n-2))

theorem cap_of_exception {n : ℕ} (hn : 2^20 ≤ n) (A : Set (Subtour n)) (H : exceptionTarget n A) :
    budget n A < 25 := by
  have T := final_cap_lt hn _ (fun j => exceptionProb (prob j) A) (regular_total (by omega) A) H
  unfold budget; rw [Finset.sum_coe_sort (s := levels n) (f := fun j => twoProb (prob j) A)]; simp_rw [two_partition]; rw [sum_add_distrib]; exact T

theorem rank_of_exception {n : ℕ} (hn : 2^20 ≤ n) (H : ∀ A, exceptionTarget n A) :
    ((n.choose 2 * (Nat.log 2 n / 4 - 3) / 25 : ℕ) : ℕ∞) ≤ nonnegativeRank (fullSlack n) :=
  rank_of_budget (by omega) fun A => (cap_of_exception hn A (H A)).le

end
end Lemmata.SpanningTreeXcLowerBound.Cap
