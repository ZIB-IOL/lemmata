module

public import Lemmata.SpanningTreeXcLowerBound.Cap.MaskVectors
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

abbrev Masks (n : ℕ) := Finset (Fin n) × Finset (Fin n) × Finset (Fin n)
def reconstruct {n : ℕ} (z : Fin n → Fin 5) : Masks n :=
  (onSet (fun i => marked (z i)), onSet (fun i => decide (z i = 1 ∨ z i = 2)),
    onSet (fun i => decide (z i = 1 ∨ z i = 3)))

def pass {n : ℕ} (s : Spine n) (A : Set (Subtour n)) (u : Masks n) : Prop :=
  basePass s A u.1 ∧ smallPass s A u.1 u.2.1 ∧ bigPass s A u.1 u.2.2

theorem reconstruct_eq {n : ℕ} (u : Masks n) : reconstruct (classify ∘ maskEquiv.symm u) =
    (u.1, u.2.1 \ u.1, u.2.2 \ u.1) := by
  ext i <;> simp [reconstruct,Function.comp_apply,maskEquiv,onSet,marked,classify] <;> split_ifs <;> simp_all

theorem pass_reconstruct {n : ℕ} (s : Spine n) (A : Set (Subtour n)) (u : Masks n) :
    pass s A (reconstruct (classify ∘ maskEquiv.symm u)) ↔ pass s A u := by
  have side_eq (R : Finset (Fin n)) : side s u.1 (R \ u.1) = side s u.1 R := by ext; simp [side]; grind
  simp [pass,reconstruct_eq,smallPass,bigPass,xGround,side_eq]

def passInd {n : ℕ} (s : Spine n) (A : Set (Subtour n)) (u : Masks n) : ℝ := if pass s A u then 1 else 0

theorem expand_two {n : ℕ} (p : ℝ) (s : Spine n) (A : Set (Subtour n)) :
    (∑ M, bias p M * twoGiven p s A M) = ∑ u : Masks n,
      bias p u.1 * bias (theta p) u.2.1 * bias (theta p) u.2.2 * passInd s A u := by
  simp only [Fintype.sum_prod_type, passInd, pass]; apply Finset.sum_congr rfl; intro M _
  by_cases h : basePass s A M
  · simp only [twoGiven, h, ite_true, true_and, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro r _; apply Finset.sum_congr rfl; intro t _
    split_ifs <;> simp_all
    ring
  · simp [twoGiven,h]

/-- The actual two-mask budget as a sum over five-state experiments for *all*
vertices. The observation ignores the three spine coordinates. -/
theorem twoProb_five {n : ℕ} (p : ℝ) (A : Set (Subtour n)) : twoProb p A =
    ∑ u : Triple n, (Fintype.card (Triple n) : ℝ)⁻¹ * ∑ z : Fin n → Fin 5,
      (∏ i, weight p (z i)) * passInd (spine u) A (reconstruct z) := by
  unfold twoProb; apply Finset.sum_congr rfl; intro u _
  simp_rw [mul_assoc]; rw [← Finset.mul_sum, expand_two]; congr 1
  have H := threeMasks_observable p (fun z => passInd (spine u) A (reconstruct z))
  simp only [passInd, pass_reconstruct] at H ⊢
  convert H using 1
  apply Finset.sum_congr (Finset.ext fun z => by simp); intros; rfl

end
end Lemmata.SpanningTreeXcLowerBound.Cap
