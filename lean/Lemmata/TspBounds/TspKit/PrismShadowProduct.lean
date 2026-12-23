module

public import Lemmata.TspBounds.TspKit.PrismShadow

@[expose] public section

namespace Lemmata.TspBounds

/-! Transfer the short-side linear term back to the internal packets.
The only remaining cost is the sum of the label activities. -/
noncomputable section
namespace Prism.Strata
open TspKit Finset TspCount LocalTest Real
open Typical (Row Switch Twists Route Shorts Longs Bits Node Arc Seat pass decode lift halfspin)
open Weave (Color Name name_card)
open scoped BigOperators Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
variable {l n : ℕ}
namespace Plan
variable (p : Plan)

def activityBill (z : Kinds l n) :=
  (mass (5*l) n:ℝ)*(𝔼 i, p.activity (Scalar.label (z i)))
def shiftBill (D : Draw l n) (y : Twists (5*l) n) (z : Kinds l n) (x : Shorts (5*l) n)
    (v : Words l n) :=
  ∏ i, p.weight (leftAt D z i) (rightAt D z i) (inferred D y v i) ((splitShort D x).1 i)

lemma activity_total [NeZero n] (z : Kinds l n) :
    (∑ i, 2*((5*l:ℕ):ℝ)*p.activity (Scalar.label (z i))) = p.activityBill z := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [← mul_sum,activityBill,Fintype.expect_eq_sum_div_card,name_card,mass]
  push_cast
  field_simp
  ring

lemma shift_total (D : Draw l n) (y) (z : Kinds l n) (x : Shorts (5*l) n) (v) :
    exp (-(∑ i, ∑ j, p.eta (Scalar.label (z i))*
      Short.point (x i) (Link.localMarks (p.shadow D y z v) i) j)) = p.shiftBill D y z x v := by
  let F (i : Switch (5*l) n) := p.eta (Scalar.label (z i.1)) *
    (p.shadow D y z v i * halfspin (x i.1 false i.2,x i.1 true i.2))
  have he : (∑ i, ∑ j, p.eta (Scalar.label (z i))*
      Short.point (x i) (Link.localMarks (p.shadow D y z v) i) j) = ∑ i, F i := by
    rw [Fintype.sum_prod_type F]
    rfl
  have hh : ∑ i, F i = ∑ i, ∑ j, F (inside D (i,j)) := by
    rw [← Equiv.sum_comp (places D) F,Fintype.sum_sum_type,Fintype.sum_prod_type]
    have hz (b) : F (places D (.inr b)) = 0 := by
      change F (outside b) = 0
      dsimp only [F]
      rw [outer_shadow,zero_mul,mul_zero]
    simp only [hz,sum_const_zero,add_zero]
    rfl
  rw [he,hh,← sum_neg_distrib,exp_sum,shiftBill]
  refine prod_congr rfl fun i _ => ?_
  rw [weight,Tilt.multiplier,Tilt.tax]
  refine congrArg (fun r : ℝ => exp (-r)) (sum_congr rfl fun j _ => ?_)
  dsimp only [F]
  rw [inner_shadow,← mul_assoc]
  rfl

theorem linear_total [NeZero n] (D : Draw l n) (y) (z : Kinds l n) (x : Shorts (5*l) n) (v) :
    (∏ i, exp (Short.linear (x i) (Link.localMarks (p.shadow D y z v) i)
      (p.eta (Scalar.label (z i))))) = exp (p.activityBill z) * p.shiftBill D y z x v := by
  unfold Short.linear
  rw [← exp_sum,sum_sub_distrib,sub_eq_add_neg,exp_add,shift_total]
  exact congrArg (fun r : ℝ => exp r * p.shiftBill D y z x v) (p.activity_total z)

end Plan
end Prism.Strata
