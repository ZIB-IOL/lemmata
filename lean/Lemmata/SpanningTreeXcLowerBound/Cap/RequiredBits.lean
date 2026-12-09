module

public import Lemmata.SpanningTreeXcLowerBound.Cap.RestrictedBits

@[expose] public section
namespace Lemmata.SpanningTreeXcLowerBound.Cap
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem bias_require_avoid (u : ℝ) (D E : Finset V) (hne : Disjoint D E) :
    (∑ R : Finset V, if D ⊆ R ∧ Disjoint R E then bias u R else 0) = u^D.card * (1-u)^E.card := by
  let P (i : V) (b : Bool) := (i ∈ D → b = true) ∧ (i ∈ E → b = false)
  have pred (b : V → Bool) : (D ⊆ onSet b ∧ Disjoint (onSet b) E) ↔ ∀ i, P i (b i) := by
    simp [Finset.subset_iff,disjoint_left,onSet,P]; grind
  have W (i : V) : (∑ b, if P i b then bern u b else 0) = (if i ∈ D then u else 1) * (if i ∈ E then 1-u else 1) := by
    by_cases h : i ∈ D
    · have h' := disjoint_left.mp hne h; simp [P,h,h',bern]
    · by_cases h' : i ∈ E <;> simp [P,h,h',bern]
  rw [← bitsSetEquiv.sum_comp]
  calc
    _ = ∑ z : V → Bool, if ∀ i, P i (z i) then ∏ i, bern u (z i) else 0 := by
      apply sum_congr rfl; intro z _; simp only [bitsSetEquiv,Equiv.coe_fn_mk,pred,bias_vector]
    _ = ∏ i, ∑ b, if P i b then bern u b else 0 := by
      convert cylinder (fun _ : V => bern u) P using 1
      · apply sum_congr (Finset.ext fun i => by simp); intro z _; split_ifs <;> rfl
      · apply prod_congr rfl; intro i _; apply sum_congr rfl; intro b _; split_ifs <;> rfl
    _ = _ := by simp_rw [W]; simp only [prod_mul_distrib,Fintype.prod_ite_mem,prod_const]

end
end Lemmata.SpanningTreeXcLowerBound.Cap
