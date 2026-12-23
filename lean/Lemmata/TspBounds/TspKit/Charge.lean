module

public import Lemmata.TspBounds.TspKit.LocalCharge

@[expose] public section

namespace Lemmata.TspBounds

/-! Local finite tables and a link partition give a bound for every
connected even spanning walk. The price and the table can vary by device. -/
noncomputable section
namespace TspKit
open Finset TspCount TspCount.Road
open TspWeighted (Reading valid)
open Weave (End Segment Street counts total total_sum)
variable {J E F : Type} {k : ℕ}

def fare (half : ℕ) (D : J → Device) : Street k J E F → ℕ :=
  Sum.elim (fun e => (D e.1.1).step)
    (Sum.elim (fun e => (D e.1).rail) (Sum.elim (fun _ => 2*half) (fun _ => 4*half)))

variable [DecidableEq J] [Fintype J] [Fintype E] [Fintype F]
  {G : Road (Pin J) E} {H : Road (Pin J) F} {t : J → Bool} {D : J → Device}
  {a : Segment k J → ℕ} {r : End J → ℕ} {m : E → ℕ} {p : F → ℕ}

lemma outlay (h : (net k G H t).Linked (counts a r m p)) (hg : Links G) :
    (∑ i, (total (credit G H m p) (i,false) + total (credit G H m p) (i,true) +
       4*marks (total (credit G H m p) (i,false)) (total (credit G H m p) (i,true))
         (total r i))) ≤ 2*(∑ e, m e) + 4*(∑ e, p e) := by
  let L : Finset (J × Bool) := univ.filter (marked G H r m p)
  have he := funded h hg L (fun _ hi => (mem_filter.mp hi).2)
  have hl : (∑ i, marks (total (credit G H m p) (i,false)) (total (credit G H m p) (i,true))
         (total r i)) = L.card := by
    have hh : (∑ x : J × Bool, if marked G H r m p x then 1 else 0 : ℕ) = L.card := by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    rw [← hh,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool,add_comm]
    rfl
  have hc : ∑ i, (total (credit G H m p) (i,false) + total (credit G H m p) (i,true)) =
      2 * (∑ e, m e % 2) + 4 * (∑ e, p e) := by
    change ∑ i, total (total (credit G H m p)) i = _
    rw [total_sum,total_sum,← sum_deg G]
    simp only [credit,sum_add_distrib,hg.parity,← mul_sum,sum_deg]
    ring
  rw [sum_add_distrib,← mul_sum,hl,hc]
  omega

lemma arms_paid (D : J → Device) (h : (net k G H t).Spanning (counts a r m p)) :
    (∑ i, (armFloor k (a ((i,false),0)) + armFloor k (a ((i,true),0))) * (D i).step) ≤
      ∑ e, a e * (D e.1.1).step := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  rw [Fintype.sum_bool,add_comm]
  simp only [← sum_mul,← add_mul]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add (path_cost h _) (path_cost h _))

omit [DecidableEq J] in
lemma rails_paid (D : J → Device) (r : End J → ℕ) :
    (∑ i, total r i * (D i).rail) = ∑ e, r e * (D e.1).rail := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => by rw [Fintype.sum_bool,add_comm,total,add_mul]

theorem spanning_charge {half : ℕ} {bound : J → Reading → ℕ}
    (ht : Typed G H D) (hg : Links G) (hc : ∀ i, Table k half (D i) (t i) (bound i))
    (h : (net k G H t).Spanning (counts a r m p)) :
    (∀ i, valid (reading G H m p i)) ∧
    (∑ i, bound i (reading G H m p i)) ≤ prices (counts a r m p) (fare half D) := by
  have hl := local_charge ht hc h
  refine ⟨fun i => (hl i).1,(sum_le_sum (s := univ) (fun i _ => (hl i).2)).trans ?_⟩
  unfold localFee fees
  rw [sum_add_distrib,sum_add_distrib,rails_paid,← sum_mul]
  refine (Nat.add_le_add (Nat.add_le_add (arms_paid D h) le_rfl)
    (Nat.mul_le_mul_right half (outlay h.linked hg))).trans_eq ?_
  simp only [prices,Fintype.sum_sum_type,counts,fare,Sum.elim_inl,Sum.elim_inr,← sum_mul]
  ring

end TspKit
