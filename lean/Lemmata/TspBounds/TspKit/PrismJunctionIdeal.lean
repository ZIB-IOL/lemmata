module

public import Lemmata.TspBounds.TspKit.PrismJunction
public import Lemmata.TspBounds.TspKit.PrismPlanCredit

@[expose] public section

namespace Lemmata.TspBounds

/-! The reference distribution for a single list. One out of five
ordinary switches is exterior. An internal switch has a uniform position
and its eight other packet slots receive independent list names. -/
noncomputable section
namespace Prism.Strata
open Tensor Real Finset TspCount
open Scalar (Label)
open scoped BigOperators
set_option maxHeartbeats 1300000

namespace Link
variable {I : Type} [Fintype I] [Nonempty I]
def cost (m : I → ℝ) :=
  𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, loss (m a) (m b) (m c) (m d)

lemma pair_average {m : I → ℝ} (h : (𝔼 i, m i) = 0) :
    (𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, pair (m a) (m b) (m c) (m d)^2) =
      (𝔼 i, m i ^ 2)^2/2 := by
  have he (a b c d) : pair a b c d ^ 2 =
      (a^2*b^2 + 2*(a*b*c)*d + c^2*d^2)/4 := by unfold pair;ring
  simp only [he,← expect_div,expect_add_distrib,← mul_expect,← expect_mul,
    Fintype.expect_const,h,mul_zero]
  ring

theorem ideal_loss {m : I → ℝ} (hm : ∀ i, |m i| ≤ 1) (e : Equiv.Perm I)
    (he : ∀ i, m (e i) = -m i) :
    cost m ≤ 0.112*(𝔼 i, m i^2)^2 := by
  have hu : (𝔼 i, m i) = 0 := by
    have hh : (𝔼 i, m (e i)) = 𝔼 i, m i := Fintype.expect_equiv e _ _ fun _ => rfl
    simp only [he,expect_neg_distrib] at hh
    linarith only [hh]
  have hs : (𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, loss (-m a) (m b) (-m c) (m d)) = cost m := by
    unfold cost
    refine Fintype.expect_equiv e _ _ (fun a => expect_congr rfl fun b _ =>
      Fintype.expect_equiv e _ _ fun c => ?_)
    rw [he,he]
  have hh := expect_le_expect (s := univ) (fun a _ => expect_le_expect (s := univ) (fun b _ =>
    expect_le_expect (s := univ) (fun c _ => expect_le_expect (s := univ) (fun d _ =>
      opposite (hm a) (hm b) (hm c) (hm d)))))
  simp only [expect_add_distrib,hs,← mul_expect,pair_average hu] at hh
  unfold cost at *
  linarith only [hh]
end Link

abbrev Source (L : Type) := Fin 5 × Fin 6 × Core L × Rim L × Signs

namespace Plan
variable {L : Type} (p : Plan) (w : L → Label)
def incoming (v : Label) (q : Source L) :=
  if q.1 = 0 then 0 else
    p.mark q.2.1 (pin w v q.2.1 q.2.2.1) (w ∘ q.2.2.2.1) q.2.2.2.2

lemma incoming_abs (v q) : |p.incoming w v q| ≤ 1 := by
  unfold incoming
  split
  · simp
  exact p.mark_abs _ _ _ _

def turn : Equiv.Perm (Source L) :=
  Function.Involutive.toPerm (fun q => (q.1,q.2.1,q.2.2.1,q.2.2.2.1,
    shift (delta q.2.1) q.2.2.2.2)) (by intro q;simp only [shift_shift])

lemma incoming_neg (v q) : p.incoming w v (turn q) = -p.incoming w v q := by
  change p.incoming w v (q.1,q.2.1,q.2.2.1,q.2.2.2.1,shift (delta q.2.1) q.2.2.2.2) = _
  unfold incoming
  dsimp only
  split
  · simp
  exact p.mark_neg _ _ _ _

variable [Fintype L] [Nonempty L]

lemma incoming_mean (v) (F : ℝ → ℝ) :
    (𝔼 q, F (p.incoming w v q)) = 0.2 * F 0 +
      0.8 * (𝔼 i, 𝔼 a, 𝔼 b : Rim L, 𝔼 d, F (p.mark i (pin w v i a) (w ∘ b) d)) := by
  rw [mean_pair,Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,incoming,ite_true,Fin.succ_ne_zero,ite_false,
    mean_pair,Fintype.expect_const,Nat.cast_ofNat]
  ring

variable {p w}
lemma Ready.incoming_sq (h : p.Ready w) (v) :
    (𝔼 q, p.incoming w v q ^ 2) = p.level v := by
  rw [p.incoming_mean w v (fun x => x^2)]
  simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] using
    (p.mark_square w v).trans (h.exactLevel v)
theorem Ready.ideal (h : p.Ready w) (v) : Link.cost (p.incoming w v) ≤ p.junction v := by
  have he := Link.ideal_loss (p.incoming_abs w v) turn (p.incoming_neg w v)
  rw [h.incoming_sq] at he
  exact he

end Plan
end Prism.Strata
