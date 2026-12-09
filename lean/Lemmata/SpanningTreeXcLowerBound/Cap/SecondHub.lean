module

public import Lemmata.SpanningTreeXcLowerBound.Cap.Remaining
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
theorem captured_nonneg {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1/16) (A : Set (Subtour n)) (s : Spine n) (o : Fin n → GX) :
    0 ≤ capturedMass p A s o := by
  apply sum_nonneg; intro z _; split_ifs; exacts [prod_nonneg fun i _ => mass_nonneg hp h1 (z i), le_rfl]

theorem exception_le_large {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1/16) (A : Set (Subtour n)) (s : Spine n) (x : Fin n → Bool) :
    exceptionMass p A s x ≤ largeMass p A s x := by
  rw [← sum_small]; apply sum_le_sum; intro g _; split_ifs; exacts [captured_nonneg hp h1 .., le_rfl]

/-- At fixed large ground and a prescribed second hub, all exceptional captures
cost at most one peak kernel. Used on each vertex in the small endpoint cover. -/
theorem second_charge {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1/16) (A : Set (Subtour n)) (x : Fin n → Bool) (b : Fin n) :
    (∑ u ∈ legalTriples A x b, exceptionMass p A (spine u) x) ≤ (1/2:ℝ)^(n-3) / (2*(2*p)) := by
  let D := demands A (onSet x) b; let E := forbidden A (onSet x) b
  let W := (1/2:ℝ)^(n-3); let K := W * (1-2*p)^(E.card-1)
  have W₀ : 0 < W := by unfold W; positivity
  have K₀ : 0 ≤ K := by
    have H : 0 ≤ 1-2*p := by linarith
    unfold K; positivity
  by_cases large : 2 ≤ D.card
  · have zero (u : Triple n) (hu : u ∈ legalTriples A x b) : exceptionMass p A (spine u) x = 0 := by
      have he := (mem_filter.mp hu).2.1; simp [exceptionMass,he,show 2 ≤ (demands A (onSet x) b).card from large]
    rw [sum_eq_zero zero]; positivity
  · have d : D.card ≤ 1 := by omega
    have one (u : Triple n) (hu : u ∈ legalTriples A x b) : exceptionMass p A (spine u) x ≤ K := by
      obtain ⟨_,he,h⟩ := mem_filter.mp hu
      have H := many_bound hp h1 A (spine u) x h.1; dsimp only at H
      rw [h.2.2.2.1,h.2.2.2.2,card_erase_of_mem h.2.1,card_erase_of_mem h.2.2.1,he] at H
      have hzero : (demands A (onSet x) b).card-1 = 0 := Nat.sub_eq_zero_of_le d
      apply (exception_le_large hp h1 ..).trans; simpa [K,W,E,hzero] using H
    have count : (legalTriples A x b).card ≤ E.card := (legal_card A x b).trans (by change D.card * E.card ≤ E.card; nlinarith [Nat.mul_le_mul_right E.card d])
    have peak : (E.card:ℝ)*(1-2*p)^(E.card-1) ≤ 1/(2*(2*p)) := by
      by_cases h : 1 ≤ E.card
      · exact peak_bound (by linarith) (by linarith) _ h
      · simp [show E.card = 0 by omega,show 0 ≤ p by linarith]
    calc
      _ ≤ ∑ _u ∈ legalTriples A x b, K := sum_le_sum one
      _ = ((legalTriples A x b).card:ℝ)*K := by simp
      _ ≤ (E.card:ℝ)*K := mul_le_mul_of_nonneg_right (by exact_mod_cast count) K₀
      _ = W * ((E.card:ℝ)*(1-2*p)^(E.card-1)) := by unfold K; ring
      _ ≤ _ := by simpa [W,div_eq_mul_inv] using mul_le_mul_of_nonneg_left peak W₀.le

end
end Lemmata.SpanningTreeXcLowerBound.Cap
