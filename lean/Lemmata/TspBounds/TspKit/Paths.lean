module

public import Lemmata.TspBounds.TspKit.Network

@[expose] public section

namespace Lemmata.TspBounds

/-! Any spanning even multiset has constant parity on an arm. Two
omissions would separate an interval of private cities from both ends.
Compare the path argument in Vu-Le's TSP network appendix. -/
noncomputable section
namespace TspKit
open Weave (End Segment counts Point tip centerPt)
open Finset TspCount TspCount.Road
open TspWeighted (odd odd_false odd_add)
variable {J E F : Type} {k : ℕ}
variable {G : Road (Pin J) E} {H : Road (Pin J) F} {t : J → Bool}
  {a : Segment k J → ℕ} {r : End J → ℕ} {m : E → ℕ} {p : F → ℕ}

lemma no_gap (h : (net k G H t).Linked (counts a r m p))
    (v : J × Bool) (x y : Fin (k+1)) (hxy : x < y)
    (hx : a (v,x) = 0) (hy : a (v,y) = 0) : False := by
  let f (z : Point k J) := z.1 = v ∧ x.val < z.2.val ∧ z.2.val ≤ y.val
  have he (b) (d : End J) : ¬ f (tip k b d) := by
    cases hb : d.2 <;> simp [f,tip,hb]
    omega
  have hf : (net k G H t).Stable (counts a r m p) f := by
    rintro (⟨w,j⟩|u|e|e) hp
    · change 0 < a (w,j) at hp
      change f (w,j.castSucc) ↔ f (w,j.succ)
      by_cases hw : w = v
      · subst w
        have h₁ : j ≠ x := by rintro rfl; omega
        have h₂ : j ≠ y := by rintro rfl; omega
        simp only [f,Fin.val_castSucc,Fin.val_succ,eq_self,true_and]
        omega
      simp [f,hw]
    · exact iff_of_false (he _ _) (he _ _)
    · exact iff_of_false (he _ _) (he _ _)
    · exact iff_of_false (he _ _) (he _ _)
  have hh : f (v,x.succ) := ⟨rfl,by simp,by simp; omega⟩
  exact he v.2 (v.1,false) ((h f hf _ _).mp hh)

variable [DecidableEq J] [Fintype J] [Fintype E] [Fintype F]

lemma parity (h : (net k G H t).Spanning (counts a r m p)) (v : J × Bool)
    (j : Fin (k+1)) : odd (a (v,j)) = odd (a (v,0)) := by
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have he := h.even (centerPt v j)
    rw [middle,← odd_false,odd_add,ih] at he
    exact (by decide +kernel : ∀ a b : Bool, (a ^^ b) = false → b = a) _ _ he

def armFloor (k c : ℕ) := if odd c then k+1 else 2*k

lemma path_cost (h : (net k G H t).Spanning (counts a r m p))
    (v : J × Bool) : armFloor k (a (v,0)) ≤ ∑ j, a (v,j) := by
  unfold armFloor
  split
  next ht =>
    have hp (j : Fin (k+1)) : 1 ≤ a (v,j) := by
      have hh := (parity h v j).trans ht
      simp only [odd,decide_eq_true_eq] at hh
      omega
    refine le_trans ?_ (sum_le_sum (s := univ) (fun j _ => hp j))
    simp
  next ht =>
    obtain ⟨z,hz⟩ : ∃ z, ∀ j, j ≠ z → 0 < a (v,j) := by
      by_cases he : ∃ j, a (v,j) = 0
      · obtain ⟨z,hz⟩ := he
        refine ⟨z,fun j hj => ?_⟩
        by_contra! h₁
        rcases lt_or_gt_of_ne hj with h₂|h₂
        · exact no_gap h.linked v j z h₂ (by omega) hz
        exact no_gap h.linked v z j h₂ hz (by omega)
      exact ⟨0,fun j _ => Nat.pos_of_ne_zero (fun hh => he ⟨j,hh⟩)⟩
    have hh (j) (hj : j ∈ univ.erase z) : 2 ≤ a (v,j) := by
      have hp := hz j (mem_erase.mp hj).1
      have he := parity h v j
      have hn : odd (a (v,j)) = false := by rw [he]; exact Bool.eq_false_iff.mpr ht
      rw [odd_false,Nat.even_iff] at hn
      omega
    refine le_trans ?_ ((sum_le_sum hh).trans
      (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => Nat.zero_le _)))
    rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]
    simp

end TspKit
