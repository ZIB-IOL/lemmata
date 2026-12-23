module

public import Lemmata.TspBounds.Weave.Board
public import Lemmata.TspBounds.Weave.Charge

@[expose] public section

namespace Lemmata.TspBounds

/-! Each list contact is used by exactly one list link. The end links
run between copies, and all other links run between successive switches. -/
noncomputable section
namespace Weave
open Finset TspCount TspCount.Road
variable {l n : ℕ}

abbrev Node (l n : ℕ) := Bool × Switch l n
abbrev Mid (l n : ℕ) := Bool × Name n × Fin l
abbrev Link (l n : ℕ) := Mid l n ⊕ Loose n

def rim (l : ℕ) (b : Bool) (v : Name n) (d : Bool) : End (Node l n) :=
  ((b,v,if d then Fin.last l else 0),d)

def linkPin : Link l n × Bool → End (Node l n)
  | (.inl (b,v,j), false) => ((b,v,j.castSucc),true)
  | (.inl (b,v,j), true) => ((b,v,j.succ),false)
  | (.inr (v,d), b) => rim l b v d

lemma link_onto : Function.Surjective (linkPin (l := l) (n := n)) := by
  rintro ⟨⟨b,v,j⟩,d⟩
  cases d
  · cases j using Fin.cases with
    | zero => exact ⟨(.inr (v,false),b),rfl⟩
    | succ i => exact ⟨(.inl (b,v,i),true),rfl⟩
  · cases j using Fin.lastCases with
    | last => exact ⟨(.inr (v,true),b),rfl⟩
    | cast i => exact ⟨(.inl (b,v,i),false),rfl⟩

def linkOrder (l n : ℕ) : Link l n × Bool ≃ End (Node l n) :=
  Equiv.ofBijective linkPin ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨link_onto,by simp [Node,End,Link,Mid,Loose,Switch]; ring⟩)

def matching (E : Type) : Road (E × Bool) E :=
  ⟨fun e => (e,false), fun e => (e,true)⟩

def links (l n : ℕ) : Road (End (Node l n)) (Link l n) :=
  (matching _).change (linkOrder l n)

lemma degree_change {V W E : Type} [DecidableEq V] [DecidableEq W] [Fintype E]
    (G : Road V E) (f : V ≃ W) (m : E → ℕ) (x : V) :
    (G.change f).deg m (f x) = G.deg m x := by simp [deg,inc,mark,change]

lemma link_degree (m : Link l n → ℕ) (e : Link l n) (b : Bool) :
    (links l n).deg m (linkPin (e,b)) = m e := by
  classical
  change ((matching _).change (linkOrder l n)).deg m (linkOrder l n (e,b)) = _
  rw [degree_change]
  cases b <;> simp [deg,inc,matching,mark,mul_ite,eq_comm]

def atLink (b : Bool) (v : Name n) : Fin (l+2) → Link l n :=
  Fin.cases (.inr (v,false))
    (Fin.lastCases (.inr (v,true)) (fun j => .inl (b,v,j)))

lemma left_link (m : Link l n → ℕ) (b : Bool) (v : Name n) (j : Fin (l+1)) :
    (links l n).deg m ((b,v,j),false) = m (atLink b v j.castSucc) := by
  cases j using Fin.cases with
  | zero =>
    simp only [Fin.castSucc_zero,atLink,Fin.cases_zero]
    exact link_degree m (.inr (v,false)) b
  | succ i =>
    simp only [atLink,Fin.castSucc_succ,Fin.cases_succ,Fin.lastCases_castSucc]
    exact link_degree m (.inl (b,v,i)) true

lemma right_link (m : Link l n → ℕ) (b : Bool) (v : Name n) (j : Fin (l+1)) :
    (links l n).deg m ((b,v,j),true) = m (atLink b v j.succ) := by
  cases j using Fin.lastCases with
  | last =>
    simp only [atLink,Fin.cases_succ,Fin.lastCases_last]
    exact link_degree m (.inr (v,true)) b
  | cast i =>
    simp only [atLink,Fin.cases_succ,Fin.lastCases_castSucc]
    exact link_degree m (.inl (b,v,i)) false

theorem lists (l n : ℕ) : Lists (links l n) := by
  constructor
  · rintro m ⟨⟨b,v,j⟩,d⟩
    cases d
    · rw [left_link,left_link]
    rw [right_link,right_link]
  · rintro ⟨b,⟨c,i⟩,j⟩
    refine ⟨fun u => u.2.1.1 = c,rfl,⟨(b,(c+1,i),j),?_⟩,?_⟩
    · change c+1 ≠ c
      fin_cases c <;> decide
    rintro (⟨_,_,_⟩|⟨_,_⟩) <;> exact Iff.rfl

end Weave
