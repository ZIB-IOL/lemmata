module

public import Lemmata.TspBounds.TspKit.PrismField

@[expose] public section

namespace Lemmata.TspBounds

/-! The completed matrix has a rank-two parametrization. The sum
and difference of the two H marginals determine the entire normalized
law and its price. -/
noncomputable section
namespace Prism.Pair
open TspKit Finset
open Typical (spin)
set_option maxHeartbeats 1300000
variable {x : ℝ} {r : Letter → ℝ}

def U (x : ℝ) (r : Letter → ℝ) :=
  A x*avg r false+C x*avg r true+D x*diff r true
def V (x : ℝ) (r : Letter → ℝ) :=
  C x*avg r false+B x*avg r true+D x*diff r false
def R (x u v : ℝ) := D x*(A x*v-C x*u)/det x
def S (x u v : ℝ) := D x*(B x*u-C x*v)/det x
def normQ (x u v : ℝ) := (B x*u^2-2*C x*u*v+A x*v^2)/det x
def lawAt (x h : ℝ) (i : Letter) :=
  if i.1 then ((1-h)+spin i.2*S x (1+h) (1-h))/4
  else ((1+h)+spin i.2*R x (1+h) (1-h))/4
def value (x h : ℝ) := 4/normQ x (1+h) (1-h)

lemma first (x : ℝ) (r : Letter → ℝ) :
    R x (U x r) (V x r) =
    D x*avg r true + g x*(A x*diff r false-C x*diff r true) := by
  have := det_pos x
  unfold R U V g
  field_simp
  unfold det
  ring

lemma second (x : ℝ) (r : Letter → ℝ) :
    S x (U x r) (V x r) =
    D x*avg r false + g x*(B x*diff r true-C x*diff r false) := by
  have := det_pos x
  unfold S U V g
  field_simp
  unfold det
  ring

lemma act (x : ℝ) (r : Letter → ℝ) (i : Letter) :
    Balance.act (M x) r i =
      if i.1 then (V x r+spin i.2*S x (U x r) (V x r))/2
      else (U x r+spin i.2*R x (U x r) (V x r))/2 := by
  rw [first,second]
  rcases i with ⟨h,p⟩
  cases h <;> cases p <;> simp only [Balance.act,Fintype.sum_prod_type,Fintype.sum_bool,M] <;>
    norm_num [L,L',T,spin,U,V,avg,diff] <;> ring

lemma full (x : ℝ) (r : Letter → ℝ) :
    (∑ i, Balance.act (M x) r i) = U x r + V x r := by
  simp only [act,Fintype.sum_prod_type,Fintype.sum_bool]
  norm_num [spin]
  ring

lemma price (x : ℝ) (r : Letter → ℝ) :
    Balance.form (M x) r = normQ x (U x r) (V x r) := by
  let u := U x r
  let v := V x r
  have hh : Balance.form (M x) r = avg r false*u + avg r true*v +
      diff r false*R x u v + diff r true*S x u v := by
    simp only [Balance.form,act,Fintype.sum_prod_type,Fintype.sum_bool]
    norm_num [spin,diff,avg,u,v]
    ring
  rw [hh]
  change _ = normQ x u v
  have := det_pos x
  unfold R S normQ
  field_simp
  unfold u v U V det
  ring

lemma present (hx : 0 ≤ x) (hr : 0 ≤ r) : 0 ≤ U x r ∧ 0 ≤ V x r := by
  have ha (i) := Balance.act_nn (positive hx) hr i
  have he (h : Bool) :
      Balance.act (M x) r (h,false) + Balance.act (M x) r (h,true) =
        if h then V x r else U x r := by
    rw [act,act]
    cases h <;> norm_num [spin] <;> ring
  exact ⟨(add_nonneg (ha (false,false)) (ha (false,true))).trans_eq (he false),
    (add_nonneg (ha (true,false)) (ha (true,true))).trans_eq (he true)⟩

lemma support (hx : 0 ≤ x) (hr : 0 ≤ r) :
    (C x-D x)*V x r ≤ B x*U x r ∧ (C x-D x)*U x r ≤ A x*V x r := by
  have hz := C_nn hx
  have hd := D_nn hx
  have hc : 0 ≤ C x-D x := by nlinarith [off hx,g_nn x]
  have ha := A_pos x
  have hb := B_pos x
  have ht := det_pos x
  unfold det at ht
  have hp (i) : 0 ≤ avg r i := div_nonneg (add_nonneg (hr _) (hr _)) (by norm_num)
  have he (i) : -avg r i ≤ diff r i ∧ diff r i ≤ avg r i := by
    unfold avg diff
    constructor <;> linarith [show 0 ≤ r (i,false) from hr _,show 0 ≤ r (i,true) from hr _]
  have hh : (C x-D x)*(C x+D x) ≤ A x*B x := by nlinarith [sq_nonneg (D x)]
  unfold U V
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hh (hp false),
      mul_le_mul_of_nonneg_left (he false).2 (mul_nonneg hc hd),
      mul_le_mul_of_nonneg_left (he true).1 (mul_nonneg hb.le hd)]
  linarith only [mul_le_mul_of_nonneg_right hh (hp true),
    mul_le_mul_of_nonneg_left (he true).2 (mul_nonneg hc hd),
    mul_le_mul_of_nonneg_left (he false).1 (mul_nonneg ha.le hd)]



structure Feasible (x h : ℝ) : Prop where
  x0 : 0 ≤ x
  x1 : x ≤ 1
  h0 : -1 ≤ h
  h1 : h ≤ 1
  left : (C x-D x)*(1-h) ≤ B x*(1+h)
  right : (C x-D x)*(1+h) ≤ A x*(1-h)
  nn : ∀ i, 0 ≤ lawAt x h i

end Prism.Pair

namespace Prism.Kind
open Pair (U V R S A B C D)
variable {l : ℕ}

def bias (a : Kind l) :=
  (U (x a) (field a) - V (x a) (field a))/total a

lemma total_eq (a : Kind l) : total a = U (x a) (field a) + V (x a) (field a) :=
  Pair.full _ _

lemma pos_bit (a : Kind l) : 1+bias a = 2*U (x a) (field a)/total a := by
  have ht := total_pos a
  unfold bias; field_simp; linarith [total_eq a]

lemma neg_bit (a : Kind l) : 1-bias a = 2*V (x a) (field a)/total a := by
  have ht := total_pos a
  unfold bias; field_simp; linarith [total_eq a]

lemma law_eq (a : Kind l) (i : Letter) : law a i = Pair.lawAt (x a) (bias a) i := by
  rw [law,image,Pair.act,Pair.lawAt,pos_bit,neg_bit]
  have ht := total_pos a
  have hd := Pair.det_pos (x a)
  split <;> (first | unfold R | unfold S) <;> field_simp <;> ring

lemma capacity_eq (a : Kind l) : capacity a = Pair.value (x a) (bias a) := by
  have he : Pair.normQ (x a) (U (x a) (field a)) (V (x a) (field a)) = 1 :=
    (Pair.price _ _).symm.trans (spec a).normal
  have ht := total_pos a
  have hi : Pair.normQ (x a) (1+bias a) (1-bias a) = 4/total a^2 := by
    conv_rhs => rw [← mul_one 4,← he]
    rw [pos_bit,neg_bit]
    have hd := Pair.det_pos (x a)
    unfold Pair.normQ; field_simp; ring
  rw [Pair.value,hi,capacity]
  field_simp

lemma feasible (a : Kind l) : Pair.Feasible (x a) (bias a) := by
  obtain ⟨hu,hv⟩ := Pair.present (limit a).1 (spec a).nn
  obtain ⟨hl,hr⟩ := Pair.support (limit a).1 (spec a).nn
  have ht := total_pos a
  refine ⟨(limit a).1,(limit a).2,?_,?_,?_,?_,fun i => (law_nn a i).trans_eq (law_eq a i)⟩
  · rw [bias,le_div_iff₀ ht,total_eq];linarith
  · rw [bias,div_le_iff₀ ht,total_eq];linarith
  · rw [pos_bit,neg_bit];field_simp;linarith
  rw [pos_bit,neg_bit];field_simp;linarith

end Prism.Kind
