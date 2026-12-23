module

public import Lemmata.TspBounds.TspKit.Factor

@[expose] public section

namespace Lemmata.TspBounds

/-! Exact cost for a clean factor. Both arms are used once, as is
one rail. Price each selected external incidence at its half edge price. -/
noncomputable section
namespace TspKit
open Finset TspCount TspCount.Road
open Weave (End Segment total total_sum counts)
variable {J E F : Type} {k : ℕ}

def facePrice (k half : ℕ) (D : Device) :=
  2*(k+1)*D.step + D.rail + (if D.shortV then 2 else 3)*half

lemma one_live (u : Phase J) (i : J) (a : Bool) :
    total (fun x => (live u x).toNat) (i,a) = 1 := by
  simp only [total,live]
  cases u i a <;> rfl

variable [DecidableEq J] [Fintype E] [Fintype F]
  {G : Road (Pin J) E} {H : Road (Pin J) F}
  {t : J → Bool} {u : Phase J} {m : E → ℕ} {p : F → ℕ}
  {D : J → Device}

lemma Fits.incidence (h : Fits G H t u m p) (ht : Typed G H D) (i : J) :
    total (total (fun x => G.deg m x + 2*H.deg p x)) i =
      (if (D i).shortV then 2 else 3) := by
  have he (a : Bool) : total (fun x => G.deg m x + H.deg p x) (i,a) = 1 := by
    simp only [h.exterior,one_live]
  have hc := ht.right m p i false
  have hd := ht.right m p i true
  have hu := he false
  have hv := he true
  cases hs : (D i).shortV <;>
    simp [hs,total,ht.left] at hc hd hu hv ⊢ <;> omega

variable [Fintype J]

lemma Fits.exterior_count (h : Fits G H t u m p) (ht : Typed G H D) :
    2*(∑ e, m e) + 4*(∑ e, p e) = ∑ i, (if (D i).shortV then 2 else 3) := by
  simp only [← h.incidence ht,total_sum,sum_add_distrib,← mul_sum,sum_deg]
  ring

omit [DecidableEq J] in
lemma steps_price (k : ℕ) (D : J → Device) :
    (∑ e : Segment k J, (D e.1.1).step) = ∑ i, 2*(k+1)*(D i).step := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [sum_const,card_univ,smul_eq_mul,Fintype.card_fin,Fintype.card_bool]
  ring

theorem Fits.price (k half : ℕ) (h : Fits G H t u m p) (ht : Typed G H D) :
    prices (factor k u m p) (fare half D) = ∑ i, facePrice k half (D i) := by
  simp only [prices,Fintype.sum_sum_type,factor,counts,fare,Sum.elim_inl,Sum.elim_inr,
    one_mul,steps_price,← rails_paid,bars_total,facePrice,sum_add_distrib,← sum_mul]
  rw [← h.exterior_count ht]
  ring

end TspKit
