module

public import Lemmata.TspBounds.TspKit.PrismPrediction

@[expose] public section

namespace Lemmata.TspBounds

/-! Pair the regularized packet weights at two opposite sign words.
The central conditional prediction is defined by the signed mass. -/
noncomputable section
namespace Prism.Strata.Prediction
open Tensor Finset TspKit.LogChord
open scoped BigOperators
set_option maxHeartbeats 1300000

def signed (i : Fin 6) (y : Core ℝ) (B : Rim ℝ) (d : Signs) :=
  (Tensor.sample (Function.update y i 0) B d -
    Tensor.sample (Function.update y i 0) B (shift (delta i) d) * y i ^ 2)/(1+y i ^ 2)
def z (i : Fin 6) (y : Core ℝ) (B : Rim ℝ) (d : Signs) :=
  signed i y B d / Tensor.sample y B d
def diff (i : Fin 6) (y : Core ℝ) (B : Rim ℝ) (d : Signs) :=
  (z i y B d - z i y B (shift (delta i) d))/2

lemma diff_neg (i y B d) : diff i y B (shift (delta i) d) = -diff i y B d := by
  rw [diff,shift_shift,diff]
  ring

lemma paired_product (i y B) :
    (𝔼 d, diff i y B d * z i y B d) = 𝔼 d, diff i y B d ^ 2 := by
  have he : (𝔼 d, diff i y B d * z i y B d) = 𝔼 d, -diff i y B d * z i y B (shift (delta i) d) :=
    Fintype.expect_equiv (changeSign (delta i)) _ _ (by
      intro d
      change _ = -diff i y B (shift (delta i) d) * z i y B (shift (delta i) (shift (delta i) d))
      rw [shift_shift,diff_neg,neg_neg])
  have hh (d) : diff i y B d ^ 2 =
      (diff i y B d * z i y B d + -diff i y B d * z i y B (shift (delta i) d))/2 := by
    unfold diff
    ring
  simp only [hh,← expect_div,expect_add_distrib]
  linarith only [he]

variable {y : Core ℝ} {B : Rim ℝ} (hy : ∀ i, allowed (y i)) (hb : ∀ j, bounded (B j))
include hy hb

lemma reciprocal (i d) :
    Reciprocal (fun x => Tensor.sample (Function.update y i x) B d)
      (fun x => Tensor.sample (Function.update y i x) B (shift (delta i) d)) := by
  refine Reciprocal.add (Reciprocal.const LocalTest.tiny_pos.le) ?_
  unfold fair
  apply Reciprocal.sum
  intro h
  simp only [shift_comm (offset h) (delta i)]
  refine Reciprocal.mul (lawH_nn hb h) ?_
  unfold total
  apply Reciprocal.sum
  exact fun p => entry_pair (fun j => (hy j).1) i _ p

lemma representation (i d) : ∃ a b c, 0 < a ∧ 0 ≤ b ∧ 0 < c ∧
    z i y B d = mean a b c (y i) ∧ z i y B (shift (delta i) d) = mean c b a (y i) ∧
    Walsh.R i y B d = raw a b c := by
  obtain ⟨a,b,c,_,h₁,_,e⟩ := reciprocal hy hb i d
  have e0 := e 0
  have e1 := (e 1).1
  have ey := e (y i)
  norm_num at e0 e1
  simp only [Function.update_eq_self] at ey
  refine ⟨a,b,c,?_,h₁,?_,?_,?_,?_⟩
  · rw [← e0.1]
    exact sample_pos (Walsh.updated hy _ (by norm_num [allowed])) hb _
  · rw [← e0.2]
    exact sample_pos (Walsh.updated hy _ (by norm_num [allowed])) hb _
  · rw [z,signed,e0.1,e0.2,ey.1,mean,part,div_div_div_cancel_right₀ (by positivity)]
  · rw [z,signed,shift_shift,e0.1,e0.2,ey.2,mean,part,div_div_div_cancel_right₀ (by positivity)]
  rw [Walsh.R_eq hy hb,e0.1,e0.2,e1,raw,mul_div_cancel₀ _ (by norm_num)]

lemma z_bound (i d) : |z i y B d| ≤ 1 := by
  obtain ⟨a,b,c,ha,h₁,hc,hz,_⟩ := representation hy hb i d
  rw [hz]
  exact mean_abs ha h₁ hc (hy i)

lemma diff_bound (i d) : |diff i y B d| ≤ 1 := by
  have h₁ := abs_le.mp (z_bound hy hb i d)
  have h₂ := abs_le.mp (z_bound hy hb i (shift (delta i) d))
  rw [diff,abs_le]
  constructor <;> linarith only [h₁,h₂]

theorem diff_lower (i d) :
    Warp.X (y i) ^ 4 * (Walsh.R i y B d ^ 2 +
      2*(1-Warp.X (y i) ^ 2)*Walsh.R i y B d ^ 4) ≤ diff i y B d ^ 2 := by
  obtain ⟨a,b,c,ha,h₁,hc,he,hf,hg⟩ := representation hy hb i d
  rw [hg,diff,he,hf]
  exact square ha h₁ hc (hy i)

end Prism.Strata.Prediction
