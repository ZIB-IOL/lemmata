module

public import Lemmata.TspBounds.TspKit.VariableFund
public import Lemmata.TspBounds.TspKit.Charge

@[expose] public section

namespace Lemmata.TspBounds

/-! A charge estimate with a separate half-price at each check pin.
A support certificate splits the traversals of a check between pin
payments and edges available for the cut argument. -/
noncomputable section
namespace TspKit.Tariff
open Finset TspCount TspCount.Road
open Weave (End Segment Street counts total total_sum)
open TspWeighted (Reading valid)
variable {J E F : Type} {S u : ℕ}

def rate (P : J → Tariff) (x : Pin J) :=
  if x.1.2 then (P x.1.1).secondHalf else (P x.1.1).firstHalf

def edgePrice (H : Road (Pin J) F) (P : J → Tariff) (e : F) :=
  rate P (H.src e) + rate P (H.dst e)

def fee (S u : ℕ) (H : Road (Pin J) F) (P : J → Tariff) (R : J → ℕ) :
    Street (S+1) J E F → ℕ :=
  Sum.elim (fun e => (P e.1.1).arm)
    (Sum.elim (fun e => R e.1)
      (Sum.elim (fun _ => S*(2*u)) (fun e => S * edgePrice H P e)))

def Room (P : Tariff) (x : Reading) (v : ℕ) :=
  back x = v ∨ (back x + 2 ≤ v ∧ P.repeatFee ≤ 2*P.secondHalf)

lemma allocation {P : Tariff} (x : Reading) (n v : ℕ) (hu : P.firstHalf = u)
    (hm : P.repeatFee ≤ 4*u) (hr : Room P x v) :
    P.credit n x ≤ front x*u + v*P.secondHalf + 4*u*marks (front x) v n := by
  have hv : back x * P.secondHalf ≤ v * P.secondHalf :=
    Nat.mul_le_mul_right _ (by unfold Room at hr; omega)
  have he : back x = v ∨ back x*P.secondHalf + P.repeatFee ≤ v*P.secondHalf := by
    rcases hr with hh|⟨h₁,h₂⟩
    · exact Or.inl hh
    have := Nat.mul_le_mul_right P.secondHalf h₁
    rw [add_mul] at this
    exact Or.inr (by omega)
  unfold credit marks claim
  rw [hu]
  simp only [Bool.false_eq_true,ite_true,ite_false]
  split_ifs <;> norm_num <;> omega

variable [DecidableEq J] [Fintype J] [Fintype E] [Fintype F]
  {G : Road (Pin J) E} {H : Road (Pin J) F} {t : J → Bool}
  {a : Segment (S+1) J → ℕ} {r : End J → ℕ} {m : E → ℕ} {p q : F → ℕ}
  {P : J → Tariff} {R : J → ℕ} {z : Pin J → ℕ}

structure Budget (u : ℕ) (H : Road (Pin J) F) (P : J → Tariff)
    (p q : F → ℕ) (z : Pin J → ℕ) : Prop where
  cuts : Preserves H p q z
  cost : (∑ x, z x*rate P x) + 4*u*(∑ e, q e) ≤ ∑ e, p e * edgePrice H P e

structure Handles (u : ℕ) (G : Road (Pin J) E) (H : Road (Pin J) F) (P : J → Tariff)
    (m : E → ℕ) (p : F → ℕ) (z : Pin J → ℕ) : Prop where
  fixed : ∀ i, (P i).firstHalf = u
  cap : ∀ i, (P i).repeatFee ≤ 4*u
  short : ∀ e, rate P (G.src e) + rate P (G.dst e) = 2*u
  first : ∀ i, front (reading G H m p i) = total (supply G m z) (i,false)
  last : ∀ i, Room (P i) (reading G H m p i) (total (supply G m z) (i,true))

omit [Fintype F] in
lemma total_rate (P : J → Tariff) (G : Road (Pin J) E) (m : E → ℕ) (z : Pin J → ℕ)
    (hu : ∀ i, (P i).firstHalf = u) (hg : Links G)
    (he : ∀ e, rate P (G.src e)+rate P (G.dst e)=2*u) :
    (∑ i, (total (supply G m z) (i,false)*u +
       total (supply G m z) (i,true)*(P i).secondHalf)) =
       (∑ e, m e % 2)*(2*u) + ∑ x, z x * rate P x := by
  have hf : (∑ x, supply G m z x*rate P x) =
      (∑ e, m e % 2)*(2*u) + ∑ x, z x * rate P x := by
    simp only [supply,add_mul,sum_add_distrib,← hg.parity,deg_test,he,← sum_mul]
  rw [← hf,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool,rate,hu,total,Bool.false_eq_true,ite_true,ite_false]
  ring

theorem credit_bound (h : (net (S+1) G H t).Linked (counts a r m p)) (hg : Links G)
    (hb : Budget u H P p q z) (hc : Handles u G H P m p z) :
    (∑ i, (P i).credit (total r i) (reading G H m p i)) ≤
      (∑ e, m e)*(2*u) + (∑ e, p e * edgePrice H P e) + 4*u := by
  have hu := sum_le_sum (s := univ) (fun i _ =>
    allocation _ (total r i) _ (hc.fixed i) (hc.cap i) (hc.last i))
  simp only [hc.first] at hu
  rw [sum_add_distrib,total_rate _ _ _ _ hc.fixed hg hc.short,← mul_sum] at hu
  have he := Nat.mul_le_mul_left (4*u) (fund_bound h hg hb.cuts)
  have hm := sum_le_sum (s := univ) (fun e _ => keep_le m e)
  rw [sum_add_distrib,← mul_sum] at hm
  have hf := Nat.mul_le_mul_right (2*u) hm
  have hx := hb.cost
  linarith only [hu,he,hf,hx]

def parts (P : J → Tariff) : J → Device := fun i => ⟨(P i).arm,0,false⟩

theorem charge {B : J → Reading → ℕ} (ht : ∀ i, (P i).Check (t i) (B i))
    (hr : ∀ i, S*(P i).rail ≤ R i)
    (h : (net (S+1) G H t).Spanning (counts a r m p)) (hg : Links G)
    (hb : Budget u H P p q z) (hc : Handles u G H P m p z) :
    (∀ i, valid (reading G H m p i)) ∧
    (∑ i, ((P i).base S + S*B i (reading G H m p i))) ≤
      prices (counts a r m p) (fee S u H P R) + S*(4*u) := by
  have hi (i) := lift _ (ht i) S _ _ _ _ (read_mask h i)
  refine ⟨fun i => (hi i).1,(sum_le_sum (s := univ) (fun i _ => (hi i).2)).trans ?_⟩
  have ha := arms_paid (parts P) h
  simp only [parts] at ha
  have hl : (∑ i, total r i * ((P i).rail * S)) ≤ ∑ e, r e * R e.1 := by
    let D : J → Device := fun i => ⟨0,R i,false⟩
    rw [← show (∑ i, total r i * R i) = ∑ e, r e * R e.1 from rails_paid D r]
    exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (by rw [mul_comm]; exact hr i)
  have he := Nat.mul_le_mul_left S (credit_bound h.linked hg hb hc)
  simp only [cost,prices,Fintype.sum_sum_type,fee,counts,Sum.elim_inl,Sum.elim_inr,
    sum_add_distrib,← mul_sum,← sum_mul,show ∀ e, p e * (S * edgePrice H P e) =
        S * (p e * edgePrice H P e) from fun e => Nat.mul_left_comm _ _ _]
  simp only [← mul_assoc,← sum_mul] at hl
  unfold total at he hl
  linarith only [ha,hl,he]

end TspKit.Tariff
