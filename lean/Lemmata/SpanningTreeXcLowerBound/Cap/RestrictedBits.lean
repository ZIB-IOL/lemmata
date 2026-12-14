module

public import Lemmata.SpanningTreeXcLowerBound.Cap.MaskVectors

@[expose] public section
namespace Lemmata.SpanningTreeXcLowerBound.Cap
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def bitsSetEquiv : (V → Bool) ≃ Finset V where
  toFun := onSet
  invFun R := fun i => decide (i ∈ R)
  left_inv f := by funext i; simp [onSet]
  right_inv R := by ext; simp [onSet]

/-- Pinned indicators and an arbitrary nonlocal test on a disjoint set are independent.
No fixed-size sampling or correlation inequality is used. -/
theorem avoid_project (u : ℝ) (D N : Finset V) (h : Disjoint D N) (f : Finset V → ℝ) :
    (∑ R, (if Disjoint R D then bias u R else 0) * f (R ∩ N)) =
      (1-u)^D.card * ∑ R, bias u R * f (R ∩ N) := by
  classical
  let P (i : V) (T : Finset V) (b : Bool) := (i ∈ N ∧ b = true) ↔ i ∈ T
  have obs (R T : Finset V) : R ∩ N = T ↔ ∀ i, P i T (decide (i ∈ R)) := by simp [P,Finset.ext_iff,and_comm]
  have dis (R : Finset V) : Disjoint R D ↔ ∀ i, i ∈ D → decide (i ∈ R) = false := by simp only [disjoint_left,decide_eq_false_iff_not]; grind
  let massD (T : Finset V) := ∑ R : Finset V, if R ∩ N = T then (if Disjoint R D then bias u R else 0) else 0
  let massN (T : Finset V) := ∑ R : Finset V, if R ∩ N = T then bias u R else 0
  have A (T : Finset V) : massD T = ∏ i, ∑ b, if P i T b ∧ (i ∈ D → b = false) then bern u b else 0 := by
    unfold massD; rw [← bitsSetEquiv.sum_comp]
    calc
      _ = ∑ z : V → Bool, if ∀ i, P i T (z i) ∧ (i ∈ D → z i = false) then ∏ i, bern u (z i) else 0 := by
        apply sum_congr rfl; intro z _
        have e (i : V) : decide (i ∈ onSet z) = z i := by simp [onSet]
        simp only [bitsSetEquiv,Equiv.coe_fn_mk,obs,dis,e,bias_vector,forall_and]
        split_ifs <;> tauto
      _ = _ := by
        convert cylinder (fun _ : V => bern u) (fun i b => P i T b ∧ (i ∈ D → b = false)) using 1
        · apply sum_congr (Finset.ext fun i => by simp); intro z _; split_ifs <;> rfl
        · apply prod_congr rfl; intro i _; apply sum_congr rfl; intro b _; split_ifs <;> rfl
  have B (T : Finset V) : massN T = ∏ i, ∑ b, if P i T b then bern u b else 0 := by
    unfold massN; rw [← bitsSetEquiv.sum_comp]
    calc
      _ = ∑ z : V → Bool, if ∀ i, P i T (z i) then ∏ i, bern u (z i) else 0 := by
        apply sum_congr rfl; intro z _
        have e (i : V) : decide (i ∈ onSet z) = z i := by simp [onSet]
        simp only [bitsSetEquiv,Equiv.coe_fn_mk,obs,e,bias_vector]
      _ = _ := by
        convert cylinder (fun _ : V => bern u) (fun i b => P i T b) using 1
        · apply sum_congr (Finset.ext fun i => by simp); intro z _; split_ifs <;> rfl
        · apply prod_congr rfl; intro i _; apply sum_congr rfl; intro b _; split_ifs <;> rfl
  have C (T : Finset V) : massD T = (1-u)^D.card * massN T := by
    rw [A,B,← prod_const, ← Fintype.prod_ite_mem D (fun _ => 1-u), ← prod_mul_distrib]
    apply prod_congr rfl; intro i _; by_cases hd : i ∈ D
    · have hn := disjoint_left.mp h hd; by_cases ht : i ∈ T <;> simp [P,hd,hn,ht,bern]
    · simp [hd]
  have pushD := pushExpectation (fun R : Finset V => R ∩ N) (fun R => if Disjoint R D then bias u R else 0) massD (fun _ => rfl) f
  have pushN := pushExpectation (fun R : Finset V => R ∩ N) (bias u) massN (fun _ => rfl) f
  rw [pushD,pushN,mul_sum]; simp only [C,mul_assoc]

end
end Lemmata.SpanningTreeXcLowerBound.Cap
