module

public import Lemmata.PolyhedralPPAD.Applications.WeakNash.Ports

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! A repeated simplex row supplies independent ports of each colour. The binary simplex supplies the three degree defects. -/

open Finset
open scoped Classical
noncomputable section
namespace Lemmata.PolyhedralPPAD.WeakNash
open Compiler

namespace Component

def system (r k : ℕ) : OccSystem (Fin r) (Fin (k+1)) where
  d _ := k+1
  d_pos _ := Nat.succ_pos _
  rowOf o := o.2

variable {r k : ℕ}

lemma row (p : Fin r → ℝ) (t : Fin (k+1)) :
    (∑ o ∈ univ.filter (fun o : (system r k).Occ => (system r k).rowOf o = t), p o.1)
      = ∑ a, p a := by
  rw [sum_filter,Fintype.sum_sigma]
  change (∑ a, ∑ j : Fin (k+1), if j = t then p a else 0) = _
  simp

lemma sol (p : Fin r → ℝ) : (system r k).Sol p ↔ p ∈ cube _ ∧ ∑ a, p a = 1 := by
  simp only [OccSystem.Sol,row,forall_const]
  rfl

lemma degree (t : Fin (k+1)) (c) :
    (system r k).H.deg (.inl (t,c)) = r := by
  rw [OccSystem.deg_row]
  have h := row (fun _ : Fin r => (1 : ℝ)) t
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin] at h
  exact_mod_cast h

lemma regular (v : (system 3 k).VH) : (system 3 k).H.deg v = 3 := by
  rcases v with ⟨t,c⟩|⟨o,f,c,i⟩
  · exact degree _ _
  · exact (system 3 k).deg_gadget _ _ _ _

abbrev dummy := system 2 0

lemma defects : dummy.H.DegreeProfile := by
  constructor
  · rintro (⟨t,c⟩|⟨o,f,c,i⟩)
    · exact Or.inl (degree _ _)
    · exact Or.inr (dummy.deg_gadget _ _ _ _)
  · intro c
    apply card_eq_one.mpr
    refine ⟨.inl (0,c),?_⟩
    ext (⟨t,a⟩|⟨o,f,a,i⟩)
    · rw [mem_filter,mem_singleton,degree]
      change (_ ∧ a = c ∧ _) ↔ _
      simp [show t = 0 by omega]
    · rw [mem_filter,mem_singleton,dummy.deg_gadget]
      simp

def act (a : Fin 3) : Bool := decide (a = 0)

def split (x : ℝ) : Fin 3 → ℝ := ![x,1-x,0]

lemma split_ok {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) : (system 3 k).Sol (split x) := by
  rw [sol]
  constructor
  · intro a; fin_cases a <;> norm_num [split] <;> constructor <;> linarith
  · simp [Fin.sum_univ_succ,split]

lemma weights {m : ℕ} (p : Fin m → Fin 3 → ℝ)
    (hp : ∀ i, ∑ a, p i a = 1) : Mass act (fun i => p i 0) p := by
  intro i f
  have h := hp i
  simp [Fin.sum_univ_succ,act,mix] at h ⊢
  linear_combination f false * h

lemma mass {m : ℕ} (x : Fin m → ℝ) : Mass act x (fun i => split (x i)) := by
  intro i f
  simp [Fin.sum_univ_succ,act,mix,split,add_comm]

def vertex (r : ℕ) [NeZero r] (a : Fin r) : ℝ := if a = 0 then 1 else 0

lemma vert_sol [NeZero r] : (system r k).Sol (vertex r) := by
  rw [sol]
  refine ⟨fun a => ?_,by simp [vertex]⟩
  unfold vertex
  split <;> norm_num

def pm (r k : ℕ) [NeZero r] (e : (system r k).EH) :=
  decide ((system r k).ext (vertex r) e = 1)

lemma pm_ok [NeZero r] : (system r k).H.IsPM (pm r k) :=
  (system r k).isPM_of ((system r k).ext_mem vert_sol)
    ((system r k).ext_01 (by intro a; unfold vertex; split <;> simp))

abbrev count (Q : ℕ) := Fintype.card (Slot (Fin 3) Q)
abbrev player (Q : ℕ) := system 3 (count Q)

/-- Assign each wire endpoint its own occurrence. Row zero supplies
the representatives from which the decoder reads. -/
def site (Q : ℕ) : Slot (Fin 3) Q ↪ (player Q).EH where
  toFun s := .inl (⟨if s.2 then s.1.2.1 else s.1.2.2.1,
    (Fintype.equivFin _ s).succ⟩,0)
  inj' := by
    intro s t h
    have he := (Prod.mk.inj (Sum.inl.inj h)).1
    have ht := congrArg (fun o : (player Q).Occ => o.2.val) he
    change (Fintype.equivFin _ s).val+1 = (Fintype.equivFin _ t).val+1 at ht
    exact (Fintype.equivFin _).injective (Fin.ext (Nat.succ.inj ht))

end Component

end Lemmata.PolyhedralPPAD.WeakNash
