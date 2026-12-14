module

public import Lemmata.SpanningTreeXcLowerBound.Cap.FirstFiber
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
def firstPool (A : Set (Subtour n)) (x : Fin n → Bool) (a : Fin n) :=
  univ.filter fun u : Triple n => (spine u).a = a ∧ legal A (spine u) x

theorem capture_invalid_fit (p : ℝ) (A : Set (Subtour n)) (s : Spine n) (o : Fin n → GX) (h : ¬ fits s o) : capturedMass p A s o = 0 := by
  have bad (z : Fin n → Fin 5) : ¬ ((∀ i, view s i (z i) = o i) ∧ pass s A (reconstruct z)) := by
    rintro ⟨hit,_⟩; apply h; intro i hi; simpa [view,hi] using (hit i).symm
  simp [capturedMass,bad]

theorem first_charge {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1/16) (A : Set (Subtour n)) (x : Fin n → Bool) (a : Fin n) :
    (∑ u ∈ firstPool A x a, exceptionMass p A (spine u) x) ≤ 16*(1/2:ℝ)^(n-1) / (2*q p) := by
  have qp := q_bounds hp h1; have den : 0 ≤ 2*q p := by linarith
  unfold exceptionMass; rw [sum_comm]
  calc
    _ ≤ ∑ g : Fin n → Bool, ∑ u ∈ firstGood p A a x g, capturedMass p A (spine u) (fun i => (g i,x i)) := by
      apply sum_le_sum; intro g _; unfold firstPool firstGood; rw [sum_filter,sum_filter]; apply sum_le_sum; intro u _
      let o (i : Fin n) : GX := (g i,x i)
      have H := captured_nonneg hp h1 A (spine u) o
      by_cases ha : (spine u).a = a <;> by_cases hl : legal A (spine u) x <;> simp [ha,hl]
      by_cases hf : fits (spine u) o
      · change (if _ then 0 else capturedMass p A (spine u) o) ≤ (if _ then capturedMass p A (spine u) o else 0)
        split_ifs <;> grind
      · have hz := capture_invalid_fit p A (spine u) o hf; simp [o] at hz; simp [hz]
    _ ≤ ∑ g : Fin n → Bool, singlePin p a (fun i => (g i,x i)) / (2*q p) := sum_le_sum fun g _ => first_fiber hp h1 A a x g
    _ ≤ _ := by rw [← sum_div]; exact div_le_div_of_nonneg_right (singlePin_total hp h1 a x) den

end
end Lemmata.SpanningTreeXcLowerBound.Cap
