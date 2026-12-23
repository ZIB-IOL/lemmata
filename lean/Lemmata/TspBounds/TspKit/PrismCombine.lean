module

public import Lemmata.TspBounds.TspKit.PrismWitness

@[expose] public section

namespace Lemmata.TspBounds

/-! After the short shuffle estimate, every aligned one pays its
own rate. Internal rates are normalized once per internal position.
The resulting cost is independent of the wiring. -/
noncomputable section
namespace Prism
open TspKit Finset TspCount LocalTest
open scoped BigOperators Classical
open Typical (Row Switch Twists Route Short Shorts Longs Bits Node Arc Seat pass decode lift)
open Weave (Color Name)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
variable {l n : ℕ}

def shortPrice (a : Kind l) := shortCost (5*l) a.x * divisor a ^ (2*(4*l))
def bulk (z : Kinds l n) := ∏ i, shortPrice (z i)
def internal (D : Draw l n) (f : Question (Kind l)) (z : Kinds l n) (v : Words l n)
    (t : Blocks l n Bool) (s : Blocks l n Bits) :=
  ∏ i, innerLaw (leftAt D z i) (s i) *
    reduced f (leftAt D z i) (rightAt D z i) (t i) (s i) (splitWord D v i)
def external (z : Kinds l n) (v : Words l n) (t : Ends l n Bool) (s : Ends l n Bits) :=
  ∏ i, scaledExterior (z i) (t i) (s i) (v i)

lemma shortPrice_pos (a : Kind l) : 0 < shortPrice a :=
  mul_pos (shortCost_pos _ _) (pow_pos (divisor_pos _) _)
lemma bulk_pos (z : Kinds l n) : 0 < bulk z := prod_pos fun _ _ => shortPrice_pos _
lemma internal_nn (D : Draw l n) (f z v t s) : 0 ≤ internal D f z v t s :=
  prod_nonneg fun _ _ => mul_nonneg (innerLaw_nn _ _) (reduced_nn _ _ _ _ _ _)
lemma external_nn (z : Kinds l n) (v t s) : 0 ≤ external z v t s :=
  prod_nonneg fun _ _ => scaledExterior_nn _ _ _ _

lemma distribute (D : Draw l n) (z : Kinds l n) (x : Shorts (5*l) n) :
    (∏ i, shortBill (z i).x (x i)) =
    (∏ i, divisor (z i) ^ (2*(4*l))) *
    (∏ i, innerLaw (leftAt D z i) ((splitShort D x).1 i)) *
    (∏ i, ∏ j, ratePair (z i).x ((splitShort D x).2 i j)) := by
  let F (i : Switch (5*l) n) :=
    ratePair (z i.1).x (x i.1 false i.2,x i.1 true i.2)
  have he : (∏ i, shortBill (z i).x (x i)) = ∏ j, F j := by
    rw [Fintype.prod_prod_type F]
    simp only [shortBill,Histogram.power,← prod_mul_distrib]
    rfl
  have hh : (∏ i, divisor (z i) ^ (2*(4*l))) =
      ∏ i : Row l n, ∏ a : Fin 6, divisor (leftAt D z i a) := by
    have hg := Equiv.prod_comp D.1 (fun j => divisor (z j.1))
    rw [Fintype.prod_prod_type,Fintype.prod_prod_type (α₁ := Name n)] at hg
    simp only [prod_const,card_univ,Fintype.card_fin] at hg
    exact hg.symm
  rw [he,prod_switch D,hh,← prod_mul_distrib]
  refine congrArg₂ (· * ·) ?_ rfl
  refine prod_congr rfl fun i _ => ?_
  rw [innerLaw,← prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  rw [coef,mul_div_cancel₀ _ (divisor_pos _).ne']
  rfl

lemma bank_average [NeZero l] {z : Kinds l n} {x : Shorts (5*l) n} (hx : x ∈ pools z) :
    (𝔼 σ, bankAll σ x) ≤
    (∏ i, shortCost (5*l) (z i).x) * ∏ i, shortBill (z i).x (x i) := by
  unfold bankAll
  rw [mean_prod (fun i a => bank (Shuffle.move a (x i))),← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => expect_nonneg fun _ _ => bank_nn _) (fun i _ => ?_)
  rw [Kind.x,(mem_filter.mp hx).2.2 i]
  exact short_bound (x i) ((mem_filter.mp hx).2.1 i)

lemma raw_average [NeZero l] (D : Draw l n) (f : Question (Kind l)) (z : Kinds l n)
    (y : Twists (5*l) n) {x : Shorts (5*l) n} (hx : x ∈ pools z) (v : Words l n) :
    (𝔼 σ, raw D f z σ y x v) ≤ bulk z *
      (internal D f z v (splitTwist D y).1 (splitShort D x).1 *
       external z v (splitTwist D y).2 (splitShort D x).2) := by
  unfold raw
  rw [← expect_mul]
  refine (mul_le_mul_of_nonneg_right (bank_average hx) (mul_nonneg
    (insideAll_nn _ _ _ _ _ _) (outsideAll_nn _ _ _))).trans_eq ?_
  rw [distribute D,internal,external]
  simp only [scaledExterior,prod_mul_distrib,bulk,shortPrice,insideAll,outsideAll]
  ring

end Prism
