module

public import Lemmata.TspBounds.TspKit.PrismPacketMajorant

@[expose] public section

namespace Lemmata.TspBounds

/-! The complete analytic price for the exact tilted packet. The two
remaining list charges pay for the activity and the ideal junction. -/
noncomputable section
namespace Prism.Strata.Plan
open Tensor Real Finset
open Tensor.Pack.Quad (s)
open Scalar (Label)
open LocalTest (tiny)
open scoped BigOperators
set_option maxHeartbeats 1300000
variable (p : Plan)

def logPay (u : Core Label) (v : Rim Label) (d : Signs) :=
  log (tiny*exp (-1)+Tilt.shifted (p.tilt u v d) (freq u) v d)

lemma settle (u v) :
    (𝔼 d, p.logPay u v d) ≤ Joint.lost s v +
      score (freq u) (Joint.common s ∘ v) + (𝔼 d, ∑ i, p.fee i u v d) := by
  have he (d) : p.logPay u v d ≤ Joint.lost s v +
      log (Tensor.sample (freq u) (Joint.newBias s v) d) + ∑ i, p.fee i u v d :=
    Tilt.log_bound (freq_ok u) (p.tilt_abs u v d) (by norm_num [s]) v d
  have hh := expect_le_expect (s := univ) (fun d _ => he d)
  rw [expect_add_distrib,expect_add_distrib,Fintype.expect_const] at hh
  refine hh.trans (add_le_add (add_le_add le_rfl (weaken (freq_ok u) (Joint.new_ok s v)
    (fun _ => Joint.common_ok _ _) ?_)) le_rfl)
  intro j
  rw [Function.comp_apply,abs_of_nonneg (Joint.common_nn _ _)]
  exact Joint.common_le _ _ _

variable {L : Type} [Fintype L] [Nonempty L] {w : L → Label}
def average (w : L → Label) := 𝔼 a : Core L, 𝔼 b : Rim L, 𝔼 d, p.logPay (w ∘ a) (w ∘ b) d

lemma reduce (w : L → Label) :
    p.average w ≤ (𝔼 k, Joint.debit s (w k)) + Tensor.mean (price ∘ w) (Joint.common s ∘ w) +
      (𝔼 a : Core L, 𝔼 b : Rim L, 𝔼 d, ∑ i, p.fee i (w ∘ a) (w ∘ b) d) := by
  refine (expect_le_expect (s := univ) (fun a _ => expect_le_expect (s := univ)
    (fun b _ => p.settle (w ∘ a) (w ∘ b)))).trans_eq ?_
  simp only [expect_add_distrib,Joint.mean_lost,Fintype.expect_const]
  rfl

theorem Ready.price {p : Plan} (h : p.Ready w) :
    (𝔼 k, Scalar.fee (w k)) + 2/15*p.average w +
      (𝔼 k, p.activity (w k)) + (𝔼 k, p.junction (w k))/2 ≤ target := by
  have hb := h.budget
  simp only [base,Joint.cost,expect_add_distrib,← mul_expect] at hb
  linarith only [hb,h.packets,p.reduce w]

end Prism.Strata.Plan
