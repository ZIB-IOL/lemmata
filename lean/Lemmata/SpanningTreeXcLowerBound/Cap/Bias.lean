module

public import Lemmata.SpanningTreeXcLowerBound.Cap.Product
public import Mathlib.Combinatorics.SetFamily.FourFunctions

@[expose] public section
namespace Lemmata.SpanningTreeXcLowerBound.Cap
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

def bias (p : ℝ) (s : Finset V) := p^s.card * (1-p)^(Fintype.card V-s.card)

theorem bias_sum (p : ℝ) : ∑ s : Finset V, bias p s = 1 := by
  unfold bias; rw [Fintype.sum_pow_mul_eq_add_pow]; simp

theorem bias_nonneg {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (s : Finset V) : 0 ≤ bias p s := by
  unfold bias; positivity

theorem bias_modular (p : ℝ) (s t : Finset V) :
    bias p s * bias p t = bias p (s ∩ t) * bias p (s ∪ t) := by
  have h := Finset.card_union_add_card_inter s t
  have hs := Finset.card_le_univ s; have ht := Finset.card_le_univ t
  have hu := Finset.card_le_univ (s ∪ t); have hi := Finset.card_le_univ (s ∩ t)
  unfold bias
  conv_lhs => rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
  conv_rhs => rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
  congr 2 <;> omega

/-- Opposite monotonicities under a normalized biased product measure. -/
theorem biased_harris {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (D I : Finset V → Prop)
    (hd : ∀ ⦃s t⦄, s ⊆ t → D t → D s) (hi : ∀ ⦃s t⦄, s ⊆ t → I s → I t) :
    (∑ s, if D s ∧ I s then bias p s else 0) ≤
      (∑ s, if D s then bias p s else 0) * ∑ s, if I s then bias p s else 0 := by
  classical
  let d (s : Finset V) : ℝ := if D s then 1 else 0
  let i (s : Finset V) : ℝ := if I s then 1 else 0
  let c (s : Finset V) := 1 - d s
  have hc : Monotone c := by intro s t h; by_cases a : D s <;> by_cases b : D t <;> simp_all [c,d,hd h]
  have hI : Monotone i := by intro s t h; by_cases a : I s <;> by_cases b : I t <;> simp_all [i,hi h]
  have hc₀ : 0 ≤ c := by intro s; simp [c,d]; split_ifs <;> norm_num
  have hi₀ : 0 ≤ i := by intro s; simp [i]; split_ifs <;> norm_num
  have H := fkg c i (bias p) (fun s => bias_nonneg hp h1 s) hc₀ hi₀ hc hI
    (fun s t => (bias_modular p s t).le)
  rw [bias_sum, one_mul] at H
  simp only [c, sub_mul, mul_sub, one_mul, mul_one, Finset.sum_sub_distrib, bias_sum] at H
  simp only [d,i, mul_ite, mul_one, mul_zero] at H
  have sw (s : Finset V) : I s ∧ D s ↔ D s ∧ I s := and_comm
  simp only [← ite_and, sw] at H
  linarith

end
end Lemmata.SpanningTreeXcLowerBound.Cap
