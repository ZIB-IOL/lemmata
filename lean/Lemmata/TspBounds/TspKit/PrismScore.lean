module

public import Lemmata.TspBounds.TspKit.PrismOutside

@[expose] public section

namespace Lemmata.TspBounds

/-! Every valid record that passes the rows contributes its entire
exponential weight to one choice of short readings and exterior word.
No multiplicity assumption on repairs is needed. -/
noncomputable section
namespace Prism
open TspKit Finset TspCount Real LocalTest
open scoped BigOperators
open Typical (Row Switch Twists Route Short Shorts Longs Bits Node Arc Seat pass decode lift)
open TspWeighted (valid)
open Weave (Color Name)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {l n : ℕ}

def bankAll (σ : Route (5*l) n) (x : Shorts (5*l) n) :=
  ∏ i, bank (Shuffle.move (σ i) (x i))
def outsideAll (t : Ends l n Bool) (s : Ends l n Bits) (v : Words l n) :=
  ∏ i, exterior (t i) (s i) (v i)
def insideAll (D : Draw l n) (f : Question (Kind l)) (z : Kinds l n)
    (t : Blocks l n Bool) (s : Blocks l n Bits) (v : Words l n) :=
  ∏ i, reduced f (leftAt D z i) (rightAt D z i) (t i) (s i) (splitWord D v i)
def raw (D : Draw l n) (f : Question (Kind l)) (z : Kinds l n)
    (σ : Route (5*l) n) (y : Twists (5*l) n) (x : Shorts (5*l) n) (v : Words l n) :=
  bankAll σ x *
    (insideAll D f z (splitTwist D y).1 (splitShort D x).1 v *
     outsideAll (splitTwist D y).2 (splitShort D x).2 v)

lemma bankAll_nn (σ : Route (5*l) n) (x) : 0 ≤ bankAll σ x :=
  prod_nonneg fun _ _ => bank_nn _
lemma outsideAll_nn (t : Ends l n Bool) (s v) : 0 ≤ outsideAll t s v :=
  prod_nonneg fun _ _ => exterior_nn _ _ _
lemma insideAll_nn (D : Draw l n) (f z t s v) : 0 ≤ insideAll D f z t s v :=
  prod_nonneg fun _ _ => reduced_nn _ _ _ _ _ _
lemma raw_nn (D : Draw l n) (f z σ y x v) : 0 ≤ raw D f z σ y x v :=
  mul_nonneg (bankAll_nn _ _) (mul_nonneg (insideAll_nn _ _ _ _ _ _) (outsideAll_nn _ _ _))

def actual (D : Draw l n) (σ : Route (5*l) n) (y : Twists (5*l) n)
    (x : Shorts (5*l) n) (p : Longs (5*l) n) (i : Node (5*l) n) :=
  weight (atFlag (tags l n) (flagged (wire D) p) i) (lift y i) (decode σ x p i)

lemma actual_prod (D : Draw l n) (σ : Route (5*l) n) (y : Twists (5*l) n)
    (x : Shorts (5*l) n) (p : Longs (5*l) n) (hv : ∀ i, valid (decode σ x p i)) :
    exp (-(points (tags l n) σ (wire D) y x p:ℝ)/1000) =
    bankAll σ x *
      ((∏ i, weightAt ((splitTwist D y).1 i) ((splitShort D x).1 i) (face D y p i)
        ((splitLong D p).1 i)) *
       outsideAll (splitTwist D y).2 (splitShort D x).2 (emitted D y p)) := by
  have he : exp (-(points (tags l n) σ (wire D) y x p:ℝ)/1000) =
      ∏ i, actual D σ y x p i := by
    simp only [points,Nat.cast_sum,← sum_neg_distrib,Finset.sum_div,Real.exp_sum,actual,
      weight,hv,ite_true,neg_div]
  rw [he,Fintype.prod_sum_type,prod_switch D,mul_comm]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [Fintype.prod_prod_type]; rfl
  refine congrArg₂ (· * ·) ?_ ?_
  · refine prod_congr rfl fun i _ => prod_congr rfl fun a _ => ?_
    have ht : tags l n (inside D (i,a)) = true := tag_in _
    rw [actual,atFlag,Sum.elim_inl,top,ht,ite_eq_left rfl,flag_at D y p i a]
    rfl
  refine prod_congr rfl fun i _ => prod_congr rfl fun a _ => ?_
  have ht : tags l n (outside (i,a)) = false := tag_out _
  rw [actual,atFlag,Sum.elim_inl,top,ht,ite_eq_right (by decide)]
  exact (emitted_cost (y (outside (i,a))) ((splitShort D x).2 i a)
    ((splitLong D p).2 i a)).symm

lemma raw_lower (D : Draw l n) (f : Question (Kind l)) (z : Kinds l n)
    (σ : Route (5*l) n) (y : Twists (5*l) n) (x : Shorts (5*l) n) (p : Longs (5*l) n)
    (hp : pass (wire D) p) (hv : ∀ i, valid (decode σ x p i)) :
    exp (-(points (tags l n) σ (wire D) y x p:ℝ)/1000 - Test.debit f D y z) ≤
      raw D f z σ y x (emitted D y p) := by
  rw [sub_eq_add_neg,exp_add,actual_prod D σ y x p hv,raw,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (bankAll_nn _ _)
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (outsideAll_nn _ _ _)
  rw [Test.debit,← sum_neg_distrib,Real.exp_sum,← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => mul_nonneg (weightAt_nn _ _ _ _) (exp_pos _).le) ?_
  intro i _
  rw [← stamp_at D y p]
  exact mul_le_mul_of_nonneg_right (included _ _ _ _ (pass_at D y p hp i)) (exp_pos _).le

end Prism
