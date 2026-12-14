module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Prices

@[expose] public section

/-! Harmonic summation. The same reciprocal tag pays for the fractional kernel at all
sampling rates, or for all thresholds of the list in the integral argument. -/
namespace Lemmata.SpanningTreeXcLowerBound.Sharp
open Finset
open scoped Classical
noncomputable section

variable {n r D W : ℕ} {L z m u : ℝ}
  {A : Fin r → Finset (Fin n) → Prop} {X : Finset (Fin n)}

private lemma sum_rates (F : ℕ → Fin n → Fin n → Fin n → ℝ) (d : ℕ → ℝ)
    (G : Fin n → Fin n → Fin n → ℝ)
    (hp : ∀ b a t, (∑ k ∈ Icc D W, F k b a t / d k) ≤ G b a t) :
    ∑ k ∈ Icc D W, spineSum X (F k) / d k ≤ spineSum X G := by
  unfold spineSum
  simp only [sum_div]
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun t _ => ?_
  by_cases hv : Valid X b a t
  · simpa only [hv,ite_true] using hp b a t
  · simp [hv]

private theorem paid_of_rates (h : Regime n 0 L z) (hx : Prepared A X L z)
    (hm : 1 ≤ m) (hi : PriceInterval D W u)
    (F : ℕ → Fin r → Fin n → Fin n → Fin n → ℝ) (d : ℕ → ℝ)
    (hlo : ∀ k ∈ Icc D W, ((3/4:ℝ)^3-10/L) * (n:ℝ)^3 * m * (1/(k+1:ℝ)) ≤
      (∑ i, spineSum X (F k i)) / d k)
    (hhi : ∀ i b a t, (∑ k ∈ Icc D W, F k i b a t / d k) ≤ tagCost (A i) X z b a t) :
    Paid n r L m u := by
  have hL : 0 < L := lt_of_lt_of_le (by norm_num) h.hL
  have hnn : 0 ≤ (3/4:ℝ)^3-10/L := sub_nonneg.mpr ((div_le_iff₀ hL).mpr (by linarith [h.hL]))
  unfold Paid
  calc
    _ ≤ ((3/4:ℝ)^3-10/L) * (n:ℝ)^3 * m * (∑ k ∈ Icc D W, (1:ℝ)/(k+1)) :=
      mul_le_mul_of_nonneg_left (hi.2.2.trans (harmonic_interval D W hi.1 hi.2.1))
        (mul_nonneg (by positivity) (by linarith))
    _ ≤ ∑ k ∈ Icc D W, (∑ i, spineSum X (F k i)) / d k := by
      rw [mul_sum]; exact sum_le_sum hlo
    _ ≤ ∑ i, score (A i) X z := by
      simp only [sum_div]
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      exact (sum_rates (fun k => F k i) d (tagCost (A i) X z) (hhi i)).trans
        (tag_sum (A i) X z)
    _ ≤ _ := hx.budget

/-- Sum the lower bounds for the list sizes. Here only the threshold varies. -/
theorem paid_layer (h : Regime n 0 L z) (hx : Prepared A X L z)
    (hi : PriceInterval D W u)
    (hlo : ∀ U ∈ Icc D W, ((3/4:ℝ)^3-10/L) * (n:ℝ)^3 * (U:ℝ) ≤
      ∑ i, spineSum X (listSize (A i) X z U)) : Paid n r L 1 u := by
  refine paid_of_rates h hx le_rfl hi (fun U i => listSize (A i) X z U)
    (fun U => (U:ℝ)*(U+1)) ?_ (fun i => list_integral (A i) X z D W)
  intro U hU
  have hp : (0:ℝ) < U := by exact_mod_cast hi.1.trans (mem_Icc.mp hU).1
  refine le_trans ?_ (div_le_div_of_nonneg_right (hlo U hU) (by positivity : 0 ≤ (U:ℝ)*(U+1)))
  apply le_of_eq
  field_simp

/-- Sum the lower bounds for the marked-neighbor kernels over the rates `k/n`. -/
theorem paid_global (h : Regime n 0 L z) (hx : Prepared A X L z) (hm : 1 ≤ m)
    (hi : PriceInterval D W u) (hW : W ≤ n)
    (hlo : ∀ k ∈ Icc D W, ((3/4:ℝ)^3-10/L) * (n:ℝ)^3 * m ≤
      ∑ i, spineSum X (kernel (A i) X z ((k:ℝ)/n))) : Paid n r L m u := by
  refine paid_of_rates h hx hm hi (fun k i => kernel (A i) X z ((k:ℝ)/n))
    (fun k => (k:ℝ)) ?_ (fun i => kernel_integral (A i) X z D W n hi.1 hW)
  intro k hk
  have hp : (0:ℝ) < k := by exact_mod_cast hi.1.trans (mem_Icc.mp hk).1
  have hL : 0 < L := lt_of_lt_of_le (by norm_num) h.hL
  have hnn : 0 ≤ (3/4:ℝ)^3-10/L := sub_nonneg.mpr ((div_le_iff₀ hL).mpr (by linarith [h.hL]))
  rw [← mul_div_assoc, mul_one]
  exact (div_le_div_of_nonneg_left (mul_nonneg (by positivity) (by linarith)) hp
    (show (k:ℝ) ≤ k+1 by linarith)).trans (div_le_div_of_nonneg_right (hlo k hk) hp.le)

end
end Lemmata.SpanningTreeXcLowerBound.Sharp
