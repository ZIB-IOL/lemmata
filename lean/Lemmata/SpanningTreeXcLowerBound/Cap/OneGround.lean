module

public import Lemmata.SpanningTreeXcLowerBound.Cap.ConditionalMask

@[expose] public section
namespace Lemmata.SpanningTreeXcLowerBound.Cap
open Lemmata.SpanningTreeXcLowerBound Finset
open scoped Classical
noncomputable section

variable {n : ℕ}
/-- Conditional row law when only the large ground is known, including its exact
unnormalized probability. Holds for nonlocal observables such as packed implications. -/
theorem one_ground_mask {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1/16) (s : Spine n)
    (x : Fin n → Bool) (hx : ∀ i ∈ tags s, x i = true) (f : Finset (Fin n) → ℝ) :
    (∑ z : Fin n → Fin 5, (if ∀ i, (view s i (z i)).2 = x i then ∏ i, weight p (z i) else 0) * f (markSet s z)) =
      (1/2 : ℝ)^(n-3) * ∑ R, bias (2*p) R * f (R ∩ (onSet x \ tags s)) := by
  let w (i : Fin n) (l : Fin 5) := if (view s i l).2 = x i then weight p l else 0
  let k (i : Fin n) : ℝ := if i ∈ (tags s)ᶜ then 1/2 else 1
  let L (i : Fin n) (l : Fin 5) := decide (i ∉ tags s) && marked l
  let R (i : Fin n) (b : Bool) := decide (i ∈ onSet x \ tags s) && b
  have law (i : Fin n) (m : Bool) : (∑ l, if L i l = m then w i l else 0) = k i * ∑ b, if R i b = m then bern (2*p) b else 0 := by
    by_cases h : i ∈ tags s
    · cases m <;> simp [L,R,w,k,h,view,pinned,hx i h,weight_sum,bern]
    · have H := xmark_atom hp h1 (x i,m)
      simp only [Prod.mk.injEq, and_comm (a := obsX _ = _) (b := marked _ = _),ite_and] at H
      simp only [L,R,w,k,view,h,ite_false,mem_compl,not_false_eq_true,ite_true,decide_true,Bool.true_and,gx]
      rw [H]; congr 1; cases eq : x i <;> cases m <;> simp [eq,onSet,h,bern]
  have main := coordinate_transport w (fun _ => bern (2*p)) k L R law (fun v => f (onSet v))
  have pw (z : Fin n → Fin 5) : (∏ i, w i (z i)) = if ∀ i, (view s i (z i)).2 = x i then ∏ i, weight p (z i) else 0 := by
    unfold w; rw [Fintype.prod_ite_zero]; split_ifs <;> rfl
  have pl (z : Fin n → Fin 5) : onSet (fun i => L i (z i)) = markSet s z := by ext; simp [onSet,L,markSet,reconstruct,and_comm]
  have pr (b : Fin n → Bool) : onSet (fun i => R i (b i)) = onSet b ∩ (onSet x \ tags s) := by ext; simp [onSet,R,and_comm]
  have pk : (∏ i, k i) = (1/2:ℝ)^(n-3) := by
    have H : (tags s)ᶜ.card = n-3 := by simp [Finset.card_compl,tags,s.ab,s.at',s.bt]; omega
    simp only [k,Fintype.prod_ite_mem,prod_const,H]
  simp only [pw,pl,pr,pk,← bias_vector] at main
  rw [← bitsSetEquiv.sum_comp (fun R => bias (2*p) R * f (R ∩ (onSet x \ tags s)))]; exact main

end
end Lemmata.SpanningTreeXcLowerBound.Cap
