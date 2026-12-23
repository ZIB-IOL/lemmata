module

public import Lemmata.TspBounds.TspKit.PrismPlanUniform

@[expose] public section

namespace Lemmata.TspBounds

/-! Average the Taylor bound for a tilted packet. We use 0.53 instead
of 1/2 for the exponential remainder. This still gives 0.14 in (9). -/
noncomputable section
namespace Prism.Strata.Plan
open Tensor Finset TspCount
open Tensor.Pack.Quad (s)
open Scalar (Label)
open Prediction (estimate)
open scoped BigOperators
set_option maxHeartbeats 1300000
variable {L : Type} [Fintype L] [Nonempty L] {w : L → Label} (p : Plan)

def fee (i : Fin 6) (u : Core Label) (v : Rim Label) (d : Signs) :=
  -(p.tilt u v d i * estimate i u v d) + 3.18 * p.tilt u v d i ^ 2
def packet (v : Label) := -(p.eta v * p.level v) + 3.18 * p.eta v ^ 2 * p.level v
def activity (v : Label) := p.eta v ^ 2 / 0.936
def junction (v : Label) := 0.112 * p.level v ^ 2

lemma budget (v : Label) :
    p.packet v + p.activity v + (p.junction v)/2 ≤ -0.14 * p.level v ^ 2 := by
  have he := mul_le_mul_of_nonneg_right (p.levels v).2 (sq_nonneg (p.level v))
  unfold packet activity junction eta
  norm_num at he ⊢
  linarith only [he,sq_nonneg (p.level v)]

lemma fee_abs (i u v d) : |p.fee i u v d| ≤ 0.03 := by
  have hu := p.tilt_abs u v d i
  have hz : |estimate i u v d| ≤ 1 := Prediction.z_bound (freq_ok u) (Joint.new_ok _ v) _ _
  have hh := mul_le_mul hu hz (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at hh
  have he := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at he
  rw [fee,abs_le]
  constructor <;> linarith only [hh,he,sq_nonneg (p.tilt u v d i)]

variable {p}

omit [Nonempty L] in
lemma Ready.at_label (h : p.Ready w) (v : Label) :
    0.8 * (𝔼 i, 𝔼 a, 𝔼 b : Rim L, 𝔼 d, p.fee i (pin w v i a) (w ∘ b) d) ≤ p.packet v := by
  have he (i a) : pin w v i a i = v := Function.update_self _ _ _
  have hp := mul_le_mul_of_nonneg_left (h.paid v) (p.eta_bounds v).1
  have hh := congrArg (fun x => p.eta v ^ 2 * x) ((p.mark_square w v).trans (h.exactLevel v))
  simp only [fee,tilt,he,mul_assoc,mul_pow,expect_add_distrib,expect_neg_distrib,← mul_expect,packet]
  linarith only [hh,hp]

theorem Ready.packets (h : p.Ready w) :
    2/15 * (𝔼 a : Core L, 𝔼 b : Rim L, 𝔼 d, ∑ i, p.fee i (w ∘ a) (w ∘ b) d) ≤
      𝔼 k, p.packet (w k) := by
  rw [condition w p.fee,← mul_assoc,show (2:ℝ)/15*6 = 0.8 by norm_num,mul_expect]
  exact expect_le_expect fun k _ => h.at_label _

omit [Nonempty L] in
theorem Ready.budget (h : p.Ready w) :
    base w + (𝔼 k, p.packet (w k)) + (𝔼 k, p.activity (w k)) + (𝔼 k, p.junction (w k))/2 ≤ target := by
  have hh := expect_le_expect (s := univ) (fun k _ => p.budget (w k))
  simp only [expect_add_distrib,← expect_div,← mul_expect] at hh
  linarith only [hh,h.cost]

end Prism.Strata.Plan
