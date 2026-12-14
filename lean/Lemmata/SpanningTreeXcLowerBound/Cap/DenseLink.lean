module

public import Lemmata.SpanningTreeXcLowerBound.Cap.LinkFamily
public import Lemmata.SpanningTreeXcLowerBound.Cap.CrossBiased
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

def delta (u : ℝ) (A : Set (Subtour n)) (a b : Fin n) (G X : Finset (Fin n)) :=
  ∑ R, if linkPass A a b G X R then bias u R else 0

private theorem marked_total (u : ℝ) (b : Fin n) :
    (∑ R : Finset (Fin n), if b ∈ R then bias u R else 0) = u := by
  let S := (univ : Finset (Fin n)).erase b
  have hb : b ∉ S := by simp [S]
  have he : insert b S = univ := insert_erase (mem_univ b)
  have eq : ∀ R ∈ S.powerset, bias u (insert b R) = u * bw u S R := by
    intro R hR; have h := mem_powerset.mp hR
    have H : Fintype.card (Fin n) = S.card+1 := by rw [← card_univ, ← he, card_insert_of_notMem hb]
    rw [bias,bw,card_insert_of_notMem (fun hr => hb (h hr)),H,Nat.add_sub_add_right,pow_succ]; ring
  calc
    _ = ∑ R ∈ (insert b S).powerset, if b ∈ R then bias u R else 0 := by simp [he]
    _ = ∑ R ∈ S.powerset, u * bw u S R := by
      rw [sum_powerset_insert hb]; simp only [mem_insert_self,ite_true]
      have zero : ∑ R ∈ S.powerset, (if b ∈ R then bias u R else 0) = 0 :=
        sum_eq_zero fun R hR => by simp [show b ∉ R from fun h => hb (mem_powerset.mp hR h)]
      rw [zero,zero_add]; exact sum_congr rfl eq
    _ = _ := by rw [← mul_sum]; simp [bw,sum_pow_mul_eq_add_pow]

private def trim (A : Set (Subtour n)) (a b c : Fin n) (G X : Finset (Fin n)) :=
  univ.filter fun R => linkPass A a b G X R ∧ c ∉ R

private theorem trim_loss {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (A : Set (Subtour n)) (a b c : Fin n) (G X : Finset (Fin n)) :
    delta u A a b G X ≤ (∑ R ∈ trim A a b c G X, bw u univ R) + u := by
  conv_rhs => rhs; rw [← marked_total u c]
  unfold delta trim; rw [sum_filter, ← sum_add_distrib]
  apply sum_le_sum; intro R _
  have he : bw u univ R = bias u R := by simp [bw,bias]
  rw [he]; by_cases h : linkPass A a b G X R <;> by_cases k : c ∈ R <;> simp [h,k,bias_nonneg h0 h1]

theorem dense_unique {u : ℝ} (h0 : 0 < u) (h1 : u ≤ 1/4) (A : Set (Subtour n)) (a b c : Fin n) (G X : Finset (Fin n))
    (hb : 3*u < delta u A a b G X) (hc : 3*u < delta u A a c G X) : b = c := by
  by_contra hne
  have ht := trim_loss h0.le (by linarith) A a b c G X
  have ht' := trim_loss h0.le (by linarith) A a c b G X
  have H := cross_biased h0 (by linarith) univ (trim A a b c G X) (trim A a c b G X)
    (by simp) (by simp) (fun R hR Q hQ => by
      obtain ⟨hl,hnc⟩ := (mem_filter.mp hR).2; obtain ⟨hl',hnb⟩ := (mem_filter.mp hQ).2
      exact trimmed_cross hne hl hl' hnc hnb)
  have L : 2*u < ∑ R ∈ trim A a b c G X, bw u univ R := by linarith
  have R : 2*u < ∑ R ∈ trim A a c b G X, bw u univ R := by linarith
  have B : u/(1-u) < 2*u := (div_lt_iff₀ (by linarith)).mpr (by nlinarith [mul_pos h0 (show 0 < 1-2*u by linarith)])
  have hn : 0 ≤ u/(1-u) := div_nonneg h0.le (by linarith)
  have H' := mul_lt_mul_of_pos_right (B.trans L) (lt_of_le_of_lt hn (B.trans R))
  nlinarith [mul_nonneg hn (sub_nonneg.mpr (B.trans R).le)]

end
end Lemmata.SpanningTreeXcLowerBound.Cap
