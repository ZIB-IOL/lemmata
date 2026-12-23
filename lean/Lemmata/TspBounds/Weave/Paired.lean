module

public import Lemmata.TspBounds.Weave.Signs

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Flipping the check bit of a single untested switch gives identical
membership at both of its check contacts. A free contact counts as absent. -/
noncomputable section
namespace Weave
open Finset TspCount FixedHost.Rank
variable {l n : ℕ}

def markedBit (w : Wiring l n) (S : Finset (Row l n)) (v : Name n) : Addr l → Bool :=
  Sum.elim (fun t => decide (site w (v,t) ∈ S)) (fun _ => false)

def single (j : Switch l n) : Seed l n := fun i => decide (i = .inr j)

lemma check_single (w : Wiring l n) (S : Finset (Row l n)) (j : Switch l n) :
    chi S (dCheck w (single j)) =
      ∏ b, sign (markedBit w S j.1 ((alloc j.1.1).symm (j.2,b))) := by
  let f (v : Name n) (a : Addr l) :=
    if (v,(alloc v.1 a).1) = j then sign (markedBit w S v a) else 1
  rw [slots_product,Fintype.prod_prod_type]
  calc
    _ = ∏ v, ∏ a, f v a := by
      apply prod_congr rfl
      intro v _
      rw [Fintype.prod_sum_type]
      have ht (b) : f v (.inr b) = 1 := by simp [f,markedBit,sign]
      simp only [ht,prod_const_one,mul_one]
      apply prod_congr rfl
      intro t _
      change (if site w (v,t) ∈ S then
        sign (decide (Sum.inr (v,(alloc v.1 (Sum.inl t)).1) = (Sum.inr j : Key l n))) else 1) = _
      by_cases hs : site w (v,t) ∈ S <;> simp [f,markedBit,sign,hs]
    _ = ∏ a, f j.1 a := by
      apply prod_eq_single_of_mem _ (mem_univ _)
      intro v _ hv
      apply prod_eq_one
      intro a _
      exact ite_eq_right (fun h => hv (congrArg Prod.fst h))
    _ = _ := by
      rw [← Equiv.prod_comp (alloc j.1.1).symm,Fintype.prod_prod_type]
      simp only [f,Equiv.apply_symm_apply,Prod.ext_iff,and_self,eq_self, true_and]
      simp

variable {w : Wiring l n} {S : Finset (Row l n)} {A : Finset (Switch l n)}

lemma EqualSigns.pair (h : EqualSigns w A S) (v : Name n) (a b : Addr l)
    (he : (alloc v.1 a).1 = (alloc v.1 b).1) (hk : (v,(alloc v.1 a).1) ∉ A) :
    markedBit w S v a = markedBit w S v b := by
  let j := (v,(alloc v.1 a).1)
  have ht : chi A (dTwist (single j)) = 1 := by
    apply prod_eq_one
    intro k hmem
    have hu : k ≠ j := by rintro rfl; contradiction
    simp [dTwist,single,hu,sign]
  have hp := (h (single j)).symm.trans ht
  rw [check_single,Fintype.prod_bool] at hp
  let g (i : Bool) := markedBit w S v ((alloc v.1).symm (j.2,i))
  change sign (g true) * sign (g false) = 1 at hp
  have hc : g true = g false := by
    cases hx : g true <;> cases hy : g false <;> first | rfl | norm_num [hx,hy,sign] at hp
  have hu (x y) : g x = g y := by cases x <;> cases y <;> simp [hc]
  have hm := hu (alloc v.1 a).2 (alloc v.1 b).2
  change markedBit w S v ((alloc v.1).symm (alloc v.1 a)) =
    markedBit w S v ((alloc v.1).symm ((alloc v.1 a).1,(alloc v.1 b).2)) at hm
  rw [Equiv.symm_apply_apply,he,Prod.mk.eta,Equiv.symm_apply_apply] at hm
  exact hm

end Weave
