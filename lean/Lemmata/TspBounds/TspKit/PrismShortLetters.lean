module

public import Lemmata.TspBounds.TspKit.PrismShortBlocks

@[expose] public section

namespace Lemmata.TspBounds

/-! The auxiliary sign at every pin is independent. The fixed bit is
retained. Summing the four signs is an exact multilinear identity. -/
noncomputable section
namespace Prism.Strata.Short
open TspKit Finset TspCount Real
open Typical (Bits spin align)
open scoped BigOperators
set_option maxHeartbeats 2600000
abbrev Weights := Bits → ℝ
def localPay (z : Four Bits) :=
  Prism.cap (align z.1.1.1 z.2.1.1 z.1.2.1 z.2.2.1) *
    Link.price (spin z.1.1.2) (spin z.1.2.2) (spin z.2.1.2) (spin z.2.2.2)
def splitSigns : (Bits × Bits) × Four Bool ≃ Four Bits where
  toFun x := (((x.1.1.1,x.2.1.1),(x.1.2.1,x.2.1.2)),
    ((x.1.1.2,x.2.2.1),(x.1.2.2,x.2.2.2)))
  invFun z := (((z.1.1.1,z.2.1.1),(z.1.2.1,z.2.2.1)),
    ((z.1.1.2,z.1.2.2),(z.2.1.2,z.2.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl
def plain (a : Weights) (i : Bool) := a (i,false)+a (i,true)
def signed (a : Weights) (i : Bool) := a (i,false)-a (i,true)
def terms (a b c d : Weights) (u v w t : Bool) :=
  plain a u*plain b v*plain c w*plain d t -
    0.3*(signed a u*signed b v*plain c w*plain d t + plain a u*plain b v*signed c w*signed d t)

lemma positive (z : Four Bits) : 0 ≤ localPay z := by
  have he (b) : |spin b| ≤ 1 := by cases b <;> norm_num [spin]
  exact mul_nonneg (cap_nn _) (Link.pos (he _) (he _) (he _) (he _)).le

lemma expanded (a b c d : Weights) :
    single localPay a b c d =
      ∑ z : Bits × Bits, Prism.cap (align z.1.1 z.1.2 z.2.1 z.2.2) *
        terms a b c d z.1.1 z.2.1 z.1.2 z.2.2 := by
  rw [single,← Equiv.sum_comp splitSigns,Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,splitSigns,Equiv.coe_fn_mk,localPay,
    Link.price,Link.pair,terms,plain,signed,spin,ite_true,Bool.false_eq_true,ite_false]
  ring

lemma paired (a c : Weights) :
    single localPay a a c c =
      Saddle.J (plain a false) (plain c false) (plain a true) (plain c true) -
      0.3*(Saddle.J (signed a false) (plain c false) (signed a true) (plain c true) +
           Saddle.J (plain a false) (signed c false) (plain a true) (signed c true)) := by
  rw [expanded,← packCost_sum (plain a) (plain c),← packCost_sum (signed a) (plain c),
    ← packCost_sum (plain a) (signed c),← sum_add_distrib,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun z _ => by unfold packCost terms;ring

def unit (i : Bool) (x : ℝ) : Weights := fun z =>
  if i = z.1 then (1+spin z.2*x)/2 else 0
lemma unit_nn {x : ℝ} (hx : |x| ≤ 1) (i z) : 0 ≤ unit i x z := by
  unfold unit
  split
  · cases z.2 <;> norm_num [spin] <;> linarith only [abs_le.mp hx]
  exact le_rfl
lemma unit_plain (i x u) : plain (unit i x) u = if i = u then 1 else 0 := by
  by_cases h : i = u <;> simp [plain,unit,h,spin]
  ring
lemma unit_signed (i x u) : signed (unit i x) u = if i = u then x else 0 := by
  by_cases h : i = u <;> simp [signed,unit,h,spin]
  ring

lemma single_unit (i j k l a b c d) :
    single localPay (unit i a) (unit j b) (unit k c) (unit l d) =
      Prism.cap (align i k j l) * Link.price a b c d := by
  rw [expanded]
  let z : Bits × Bits := ((i,k),(j,l))
  rw [sum_eq_single_of_mem z (mem_univ _)]
  · simp only [terms,z,unit_plain,unit_signed,ite_true,Link.price,Link.pair]
    ring
  intro t _ ht
  have hn : ¬ (i = t.1.1 ∧ j = t.2.1 ∧ k = t.1.2 ∧ l = t.2.2) := by
    rintro ⟨rfl,rfl,rfl,rfl⟩
    exact ht rfl
  simp only [terms,unit_plain,unit_signed]
  split_ifs <;> simp
  tauto



lemma scale_single (a b c d : Weights) (w x y z : ℝ) :
    (w*x)*(y*z)*single localPay (fun i => a i/w) (fun i => b i/x) (fun i => c i/y)
      (fun i => d i/z) =
      single localPay (fun i => w*(a i/w)) (fun i => x*(b i/x)) (fun i => y*(c i/y))
        (fun i => z*(d i/z)) := by
  rw [single,single,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end Prism.Strata.Short
