module

public import Lemmata.SpanningTreeXcLowerBound.Cap.RegularTotal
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
def exceptionMass (p : ℝ) (A : Set (Subtour n)) (s : Spine n) (x : Fin n → Bool) :=
  ∑ g : Fin n → Bool, if 2 ≤ (demands A (onSet x) s.b).card ∨ delta (q p) A s.a s.b (onSet g) (onSet x) ≤ 3*q p
    then 0 else capturedMass p A s (fun i => (g i,x i))

def exceptionProb (p : ℝ) (A : Set (Subtour n)) :=
  (Fintype.card (Triple n) : ℝ)⁻¹ * ∑ x : Fin n → Bool, ∑ b ∈ onSet x, ∑ u ∈ legalTriples A x b, exceptionMass p A (spine u) x

theorem large_split (p : ℝ) (A : Set (Subtour n)) (s : Spine n) (x : Fin n → Bool) :
    largeMass p A s x = regularMass p A s x + exceptionMass p A s x := by
  rw [← sum_small, regularMass,exceptionMass,← sum_add_distrib]; apply sum_congr rfl; intro g _; split_ifs <;> simp

theorem two_partition (p : ℝ) (A : Set (Subtour n)) : twoProb p A = regularProb p A + exceptionProb p A := by
  have allX (u : Triple n) : (∑ x : Fin n → Bool, largeMass p A (spine u) x) =
      ∑ z : Fin n → Fin 5, (∏ i, weight p (z i)) * passInd (spine u) A (reconstruct z) := by
    unfold largeMass; rw [sum_comm]; apply sum_congr rfl; intro z _
    let x₀ := fun i => (view (spine u) i (z i)).2
    have H (x : Fin n → Bool) : (∀ i, (view (spine u) i (z i)).2 = x i) ↔ x₀ = x := funext_iff.symm
    simp only [H,ite_and]; by_cases h : pass (spine u) A (reconstruct z) <;> simp [h,passInd]
  rw [twoProb_five]; simp_rw [← allX]; rw [← mul_sum,sum_comm,regularProb,exceptionProb,← mul_add]; congr 1
  rw [← sum_add_distrib]; apply sum_congr rfl; intro x _; rw [← sum_add_distrib]
  simp_rw [← sum_add_distrib,← large_split,legalTriples,sum_filter]; rw [sum_comm]; apply sum_congr rfl; intro u _
  by_cases h : legal A (spine u) x
  · have hb : (spine u).b ∈ onSet x := by simp [onSet,h.1 _ (by simp [tags] : (spine u).b ∈ tags (spine u))]
    simp [h,hb]
  · simp [h,invalid_large A (spine u) x h]

end
end Lemmata.SpanningTreeXcLowerBound.Cap
