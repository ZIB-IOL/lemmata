module

public import Lemmata.TspBounds.TspKit.PrismSaddle
public import Lemmata.TspBounds.TspKit.SplitFactor

@[expose] public section

namespace Lemmata.TspBounds

/-! The generating polynomial of a junction applies to arbitrary
nonnegative fugacities. Its product evaluates the unrestricted sum
over both short layers of a list. -/
noncomputable section
namespace Prism
open TspKit Finset TspCount Real
open scoped BigOperators
open Typical (Bits Arc Short Inner panel align index spread)
open TspWeighted (Reading valid)
open Histogram (pairing power freq)
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable {k : ℕ}

def weight (P : Tariff) (t : Bool) (x : Reading) : ℝ :=
  if valid x then exp (-((toll P t x:ℝ)/1000)) else 0
def cap (x : Reading) := weight joint false x
def bank (x : Short k) := ∏ j, cap (panel x j)

lemma weight_nn (P : Tariff) (t : Bool) (x : Reading) : 0 ≤ weight P t x := by
  unfold weight; split <;> positivity
lemma cap_nn (x : Reading) : 0 ≤ cap x := weight_nn _ _ _
lemma bank_nn (x : Short k) : 0 ≤ bank x := prod_nonneg fun _ _ => cap_nn _

def packCost (u v : Bool → ℝ) (z : Bits × Bits) :=
  cap (align z.1.1 z.1.2 z.2.1 z.2.2) *
  (u z.1.1 * v z.1.2 * (u z.2.1 * v z.2.2))

lemma packCost_sum (u v : Bool → ℝ) :
    (∑ z, packCost u v z) = Saddle.J (u false) (v false) (u true) (v true) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  norm_num [packCost,cap,weight,align,toll,valid,joint,Saddle.J,Saddle.a,Saddle.b]
  ring

lemma bank_sum (u v : Bool → ℝ) (k : ℕ) :
    (∑ x : Short k, bank x * (power u (x false)*power v (x true))) =
       Saddle.J (u false) (v false) (u true) (v true)^k := by
  have he := Fintype.prod_sum (fun (_ : Fin k) => packCost u v)
  rw [prod_const,card_univ,Fintype.card_fin,packCost_sum] at he
  refine Eq.trans ?_ he.symm
  rw [← Equiv.sum_comp (spread k)]
  refine sum_congr rfl fun x _ => ?_
  rw [bank,power,power,← prod_mul_distrib,← Equiv.prod_comp (index k),Fintype.prod_prod_type,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_bool,mul_comm (u (x false (index k (i,true))) * _)]
  rfl

def stitch {X : Type} : (X × X) ≃ (Bool → X) where
  toFun x b := if b then x.2 else x.1
  invFun x := (x false,x true)
  left_inv x := rfl
  right_inv x := by funext b; cases b <;> rfl

lemma bank_pair (u v : Bool → ℝ) (k : ℕ) :
    pairing (fun x : Arc k → Bool =>
      pairing (fun y : Arc k → Bool => bank (stitch (x,y))) v) u =
    Saddle.J (u false) (v false) (u true) (v true)^k := by
  rw [← bank_sum,← Equiv.sum_comp stitch,Fintype.sum_prod_type]
  simp only [pairing,sum_mul]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
    change bank (stitch (x,y))*power v y*power u x = bank (stitch (x,y))*(power u x*power v y)
    ring

def bitRate (x : ℝ) (b : Bool) := if b then Saddle.y x else 1
def shortBill (x : ℝ) (s : Short k) :=
  power (bitRate x) (s false)*power (bitRate x) (s true)
def gross (x : ℝ) := Saddle.q x^4*Saddle.W x
def shortCost (k : ℕ) (x : ℝ) := ((2*(k:ℝ)+1)^2)^2*gross x^k

lemma bitRate_nn {x : ℝ} (h : 0 ≤ x) (b : Bool) : 0 ≤ bitRate x b := by
  unfold bitRate; split; exact Saddle.y_nn h; exact zero_le_one
lemma shortBill_nn {x : ℝ} (h : 0 ≤ x) (s : Short k) : 0 ≤ shortBill x s :=
  mul_nonneg (Histogram.power_nn (bitRate_nn h) _) (Histogram.power_nn (bitRate_nn h) _)
lemma gross_pos (x : ℝ) : 0 < gross x :=
  mul_pos (pow_pos (Saddle.q_pos _) _) (Saddle.W_pos _)
lemma shortCost_pos (k : ℕ) (x : ℝ) : 0 < shortCost k x :=
  mul_pos (by positivity) (pow_pos (gross_pos x) _)

end Prism
