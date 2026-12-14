module

public import Lemmata.SpanningTreeXcLowerBound.Cap.Transport
public import Lemmata.SpanningTreeXcLowerBound.Cap.RestrictedBits
public import Lemmata.SpanningTreeXcLowerBound.Cap.ObservedGrounds

@[expose] public section
namespace Lemmata.SpanningTreeXcLowerBound.Cap
open Lemmata.SpanningTreeXcLowerBound Finset
open scoped Classical
noncomputable section

variable {n : ℕ}
def enabled (s : Spine n) (o : Fin n → GX) := (tags s)ᶜ.filter fun i => o i = (true,true)
def markSet (s : Spine n) (z : Fin n → Fin 5) := (reconstruct z).1 \ tags s

/-- At fixed eligible observations the *entire* marked-set observable can be
sampled by intersecting a fresh biased mask with the ordinary overlap. -/
theorem conditional_mask {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1/16) (s : Spine n)
    (o : Fin n → GX) (hf : fits s o) (f : Finset (Fin n) → ℝ) :
    (∑ z : Fin n → Fin 5, (if ∀ i, view s i (z i) = o i then ∏ i, weight p (z i) else 0) * f (markSet s z)) =
      viewMass p s o * ∑ R, bias (q p) R * f (R ∩ enabled s o) := by
  let w (i : Fin n) (l : Fin 5) := if view s i l = o i then weight p l else 0
  let k (i : Fin n) : ℝ := if i ∈ (tags s)ᶜ then obsMass p (o i).1 (o i).2 else 1
  let L (i : Fin n) (l : Fin 5) := decide (i ∉ tags s) && marked l
  let R (i : Fin n) (b : Bool) := decide (i ∈ enabled s o) && b
  have law (i : Fin n) (m : Bool) : (∑ l, if L i l = m then w i l else 0) = k i * ∑ b, if R i b = m then bern (q p) b else 0 := by
    by_cases h : i ∈ tags s
    · have h' := hf i h; cases m <;> simp [L,R,w,k,h,view,h',enabled,weight_sum,bern]
    · have H := joint_atom hp h1 ((o i).1,(o i).2,m)
      have H' (l : Fin 5) : (obsG l,obsX l,marked l) = ((o i).1,(o i).2,m) ↔ marked l = m ∧ gx l = o i := by simp [gx,Prod.ext_iff]; tauto
      simp only [H',ite_and] at H
      simp only [L,R,w,k,view,h,ite_false,mem_compl,not_false_eq_true,ite_true,decide_true,Bool.true_and]
      rw [H]; congr 1
      generalize eq : o i = t; rcases t with ⟨a,b⟩
      cases a <;> cases b <;> cases m <;> simp [enabled,eq,h,markGiven,bern]
  have main := coordinate_transport w (fun _ => bern (q p)) k L R law (fun v => f (onSet v))
  have pw (z : Fin n → Fin 5) : (∏ i, w i (z i)) = if ∀ i, view s i (z i) = o i then ∏ i, weight p (z i) else 0 := by
    unfold w; rw [Fintype.prod_ite_zero]; split_ifs <;> rfl
  have pl (z : Fin n → Fin 5) : onSet (fun i => L i (z i)) = markSet s z := by ext; simp [onSet,L,markSet,reconstruct,and_comm]
  have pr (b : Fin n → Bool) : onSet (fun i => R i (b i)) = onSet b ∩ enabled s o := by ext; simp [onSet,R,and_comm]
  have pk : (∏ i, k i) = viewMass p s o := by rw [viewMass_eq p s o hf]; exact Fintype.prod_ite_mem ..
  simp only [pw,pl,pr,pk,← bias_vector] at main
  rw [← bitsSetEquiv.sum_comp (fun R => bias (q p) R * f (R ∩ enabled s o))]; exact main

end
end Lemmata.SpanningTreeXcLowerBound.Cap
