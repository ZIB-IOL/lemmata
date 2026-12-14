module

public import Lemmata.SpanningTreeXcLowerBound.Cap.MaskMap
public import Lemmata.SpanningTreeXcLowerBound.Cap.Bias

@[expose] public section
namespace Lemmata.SpanningTreeXcLowerBound.Cap
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V]

def onSet (f : V → Bool) := Finset.univ.filter fun i => f i = true

def maskEquiv : (V → Bits) ≃ (Finset V × Finset V × Finset V) where
  toFun c := (onSet fun i => (c i).1, onSet fun i => (c i).2.1, onSet fun i => (c i).2.2)
  invFun u i := (decide (i ∈ u.1), decide (i ∈ u.2.1), decide (i ∈ u.2.2))
  left_inv c := by funext i; simp [onSet]
  right_inv u := by ext <;> simp [onSet]

theorem bias_vector (p : ℝ) (f : V → Bool) :
    bias p (onSet f) = ∏ i, bern p (f i) := by
  have h (i : V) : f i = true ↔ i ∈ onSet f := by simp [onSet]
  unfold bern bias
  simp_rw [h]
  rw [Finset.prod_ite]; simp [Finset.filter_notMem_eq_sdiff, Finset.card_sdiff_of_subset]

theorem maskWeight_eq (p : ℝ) (c : V → Bits) :
    bias p (maskEquiv c).1 * bias (theta p) (maskEquiv c).2.1 * bias (theta p) (maskEquiv c).2.2 =
      ∏ i, bitsWeight p (c i) := by
  simp only [maskEquiv, Equiv.coe_fn_mk, bias_vector, bitsWeight, Finset.prod_mul_distrib]

/-- Finset mask sums used in `twoProb` can now be transported to the five-state alphabet. -/
theorem threeMasks_observable (p : ℝ) (f : (V → Fin 5) → ℝ) :
    (∑ u : Finset V × Finset V × Finset V, bias p u.1 * bias (theta p) u.2.1 * bias (theta p) u.2.2 *
      f (classify ∘ maskEquiv.symm u)) = ∑ z : V → Fin 5, (∏ i, weight p (z i)) * f z := by
  rw [← maskEquiv.sum_comp]; simpa [maskWeight_eq] using classify_observable p f

end
end Lemmata.SpanningTreeXcLowerBound.Cap
