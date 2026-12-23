module

public import Lemmata.TspBounds.TspKit.PrismShadowProduct
public import Lemmata.TspBounds.TspKit.PrismPaidSum

@[expose] public section

namespace Lemmata.TspBounds

/-! Average all the marked short shuffles, conditional on the long
wiring, twists, exterior letters and unpermuted short bits. -/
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

def overheadBill (z : Kinds l n) :=
  Short.extra (5*l)^(3*n)*exp (p.activityBill z)
def markedBulk (z : Kinds l n) := p.overheadBill z * bulk z

lemma markedBulk_pos (z : Kinds l n) : 0 < p.markedBulk z :=
  mul_pos (mul_pos (pow_pos (by unfold Short.extra;positivity) _) (exp_pos _)) (bulk_pos z)

lemma bank_bound [NeZero l] [NeZero n] (D : Draw l n) (y) {z : Kinds l n}
    {x : Shorts (5*l) n} (hx : x ∈ pools z) (v) :
    (𝔼 σ, bankAll σ x * Link.ratio σ (p.shadow D y z v)) ≤
      p.overheadBill z * ((∏ i, shortCost (5*l) (z i).x) * ∏ i, shortBill (z i).x (x i)) *
      p.shiftBill D y z x v := by
  let m := p.shadow D y z v
  let r (i : Name n) := p.eta (Scalar.label (z i))
  have hm (i j) : |Link.localMarks m i j| ≤ 1 := p.shadow_abs _ _ _ _ (i,j)
  have he (i) : (z i).x = root (Prism.level (x i)) := by rw [Kind.x,(mem_filter.mp hx).2.2 i]
  have hz (i) (h : (z i).x = 0) (j) : Link.localMarks m i j = 0 :=
    p.shadow_zero D y z v (i,j) h
  unfold bankAll Link.ratio
  simp only [← prod_mul_distrib]
  change (𝔼 σ : Route (5*l) n, ∏ i, Short.actual (x i) (Link.localMarks m i) (σ i)) ≤ _
  rw [mean_prod (fun i a => Short.actual (x i) (Link.localMarks m i) a)]
  refine (prod_le_prod₀ (s := univ) (fun i _ => expect_nonneg fun σ _ =>
    Short.actual_nn (x i) (hm i) σ) (fun i _ => Short.bound_list
      ((mem_filter.mp hx).2.1 i) (hm i) (he i) (hz i) (r i))).trans_eq ?_
  simp only [Short.unitCost,prod_mul_distrib,prod_const,card_univ,name_card,r,m,linear_total,
    overheadBill]
  ring

def score (D : Draw l n) (z : Kinds l n) (σ : Route (5*l) n) (y : Twists (5*l) n)
    (x : Shorts (5*l) n) (v : Words l n) :=
  raw D p.ask z σ y x v * Link.ratio σ (p.shadow D y z v)

lemma score_nn (D : Draw l n) (z σ y x v) : 0 ≤ p.score D z σ y x v := by
  rw [score,Link.ratio_eq _ (p.shadow_abs _ _ _ _)]
  exact mul_nonneg (raw_nn _ _ _ _ _ _ _) (exp_pos _).le

lemma score_mean [NeZero l] [NeZero n] (D : Draw l n) (z : Kinds l n)
    (y : Twists (5*l) n) {x : Shorts (5*l) n} (hx : x ∈ pools z) (v : Words l n) :
    (𝔼 σ, p.score D z σ y x v) ≤ p.markedBulk z *
      (internal D p.charged z v (splitTwist D y).1 (splitShort D x).1 *
       external z v (splitTwist D y).2 (splitShort D x).2) := by
  simp only [score,raw,mul_right_comm (bankAll _ _) (_ * _) (Link.ratio _ _),← expect_mul]
  refine (mul_le_mul_of_nonneg_right (p.bank_bound D y hx v) (mul_nonneg
    (insideAll_nn _ _ _ _ _ _) (outsideAll_nn _ _ _))).trans_eq ?_
  rw [distribute D,internal,external]
  simp only [scaledExterior,prod_mul_distrib,bulk,shortPrice,insideAll,outsideAll,markedBulk,
    shiftBill,charged,inferred]
  ring

end Plan
end Prism.Strata
