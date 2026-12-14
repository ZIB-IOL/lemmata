module

public import Lemmata.SpanningTreeXcLowerBound.Cap.CaptureFiber
public import Lemmata.SpanningTreeXcLowerBound.Cap.GroundAverage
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
theorem q_bounds {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1/16) : 3*p ≤ q p ∧ q p ≤ 4*p := by
  obtain ⟨_,_,H⟩ := theta_spec hp h1
  have O := overlap_pos hp h1
  have E : overlap p = p + (1-theta p)/2 := by unfold overlap mixed; rw [H]; ring
  have low : 1/4 ≤ overlap p := by rw [E]; nlinarith [mul_nonneg hp.le (sub_nonneg.mpr (theta_spec hp h1).2.1.le)]
  have high : overlap p ≤ 1/3 := by rw [E]; nlinarith [mul_nonneg hp.le (le_of_lt (theta_spec hp h1).1)]
  exact ⟨(le_div_iff₀ O).mpr (by nlinarith [mul_le_mul_of_nonneg_left high hp.le]),
    (div_le_iff₀ O).mpr (by nlinarith [mul_le_mul_of_nonneg_left low hp.le])⟩

private theorem capture_le_view {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1/16) (A : Set (Subtour n)) (s : Spine n) (o : Fin n → GX) :
    capturedMass p A s o ≤ viewMass p s o := by
  apply sum_le_sum; intro z _; have H := prod_nonneg (s := univ) (fun i _ => mass_nonneg hp h1 (z i))
  split_ifs <;> first | rfl | assumption | tauto

/-- Sparse-link contribution at a fixed large ground and ordered spine, summed
over every small ground. No division by the probability of an observed event. -/
theorem sparse_average {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1/16) (s : Spine n) (A : Set (Subtour n))
    (x : Fin n → Bool) (hx : ∀ i ∈ tags s, x i = true) (ht : s.t ∈ forbidden A (onSet x) s.b) :
    (∑ g : Fin n → Bool, if delta (q p) A s.a s.b (onSet g) (onSet x) ≤ 3*q p then
        capturedMass p A s (fun i => (g i,x i)) else 0) ≤
      (1/2 : ℝ)^(n-3) * (1-2*p)^((forbidden A (onSet x) s.b \ tags s).card) * (3*q p) := by
  let E := forbidden A (onSet x) s.b
  let D := E \ tags s
  have hd : ∀ i ∈ D, x i = true := by intro i hi; exact (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hi).1).1).2
  have htD : Disjoint D (tags s) := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have avg := average_forbidden hp h1 s x hx D hd htD
  rw [← avg, sum_mul]; apply sum_le_sum; intro g _
  let o (i : Fin n) : GX := (g i,x i)
  have oX : groundX o = onSet x := rfl
  have oG : groundG o = onSet g := rfl
  have W : 0 ≤ viewMass p s o := sum_nonneg fun z _ => by split_ifs <;> first | rfl | exact prod_nonneg (fun i _ => mass_nonneg hp h1 (z i))
  have qp := q_bounds hp h1
  have non : 0 ≤ 1-q p := by linarith
  have pos : 0 ≤ 3*q p := by linarith
  have fac : (∏ i ∈ D, if g i then 1-q p else 1) = (1-q p)^(E ∩ enabled s o).card := by
    rw [Finset.prod_ite]; simp only [prod_const, one_pow, mul_one]; congr 2; ext i; simp [D,enabled_eq,oX,oG,onSet]; grind
  rw [fac]; change (if _ then capturedMass p A s o else 0) ≤ viewMass p s o * _ * _
  by_cases hs : delta (q p) A s.a s.b (onSet g) (onSet x) ≤ 3*q p
  · simp only [hs,ite_true]; by_cases hf : fits s o
    · have C := capture_at_ground hp h1 A s o hf (oX ▸ ht)
      rw [oX,oG] at C
      exact C.trans (by dsimp only [E]; rw [mul_assoc]; gcongr)
    · have C := capture_le_view hp h1 A s o; rw [viewMass_invalid p s o hf] at C ⊢; simpa using C
  · simp only [hs,ite_false]; positivity

end
end Lemmata.SpanningTreeXcLowerBound.Cap
