module

public import Lemmata.TspBounds.TspKit.PrismChartLabel

@[expose] public section

namespace Lemmata.TspBounds

/-! The three inequalities needed from each rectangle. The chart
bounds both exterior biases, so their smaller magnitude is covered. -/
noncomputable section
namespace Prism.Chart.Covers
open TspKit.Directed TspKit.Directed.Form TspKit.LogChord Real
open Scalar (Label)
open Tensor (price)
open Tensor.Pack.Quad (s)
set_option maxHeartbeats 1300000
variable {i : Input} {z : Point} {v : Label}

lemma cost (h : Covers i z v) : i.cost.Fits z (Tensor.Joint.cost s v) := by
  have hd := (h.d.lg h.d0).stretch 2
  have hw := (h.W.lg h.W0).times 3 2 (by decide)
  have hf := (h.f.lg h.f0).times 4 5 (by decide)
  have hc := (h.cap.lg h.cap0).times 1 5 (by decide)
  have he (j) := (h.charge j).lg (h.charge0 j)
  refine fit_eq (((((hd.sub hw).add hf).add hc).add ((he false).times 4 15 (by decide))).add
    ((he true).times 2 15 (by decide))) ?_
  have hp := Saddle.q_pos v.x
  have ha := Saddle.W_pos v.x
  have hb := h.d.pos h.d0
  rw [Tensor.Joint.cost,Tensor.Joint.debit,Fin.sum_univ_three,Scalar.fee,gross,
    log_mul (pow_pos hp _).ne' ha.ne',log_pow,Saddle.q,log_div hb.ne' ha.ne']
  have h0 : Tensor.Joint.which 0 = false := by decide
  have h1 : Tensor.Joint.which 1 = false := by decide
  have h2 : Tensor.Joint.which 2 = true := by decide
  rw [h0,h1,h2]
  push_cast
  ring

lemma inLog (h : Covers i z v) : 2*TspKit.LogChord.inside (price v) ≤ exp (i.inLog.up z/Q) := by
  have he : (i.y.stretch 2 / i.f).Fits z (2*TspKit.LogChord.inside (price v)) := by
    refine fit_eq ((h.y.stretch 2).div h.f h.f0) ?_
    unfold TspKit.LogChord.inside price;push_cast;ring
  apply he.level
  rw [price,TspKit.LogChord.inside,← mul_div_assoc,div_le_one (by positivity)]
  linarith only [sq_nonneg (Saddle.y v.x - 1)]

lemma outLog (h : Covers i z v) (j : Bool) :
    TspKit.LogChord.outside (Tensor.Joint.bias s j v) ≤ exp ((i.outLog j).up z/Q) := by
  have he := (one_ok z).sub ((h.bias j).mul (h.bias j))
  rw [TspKit.LogChord.outside,sq]
  exact he.level (sub_le_self _ (mul_self_nonneg _))

lemma exterior (h : Covers i z v) {u : ℝ} (hu : ∀ j, (i.outLog j).up z ≤ Q*u) :
    TspKit.LogChord.outside (Tensor.Joint.common s v) ≤ exp u := by
  have he (j) : TspKit.LogChord.outside |Tensor.Joint.bias s j v| ≤ exp u := by
    rw [TspKit.LogChord.outside,sq_abs]
    exact (h.outLog j).trans (exp_le_exp.mpr ((div_le_iff₀ Qpos).mpr (by rw [mul_comm];exact hu j)))
  unfold Tensor.Joint.common
  cases le_total |Tensor.Joint.bias s false v| |Tensor.Joint.bias s true v| with
  | inl h => rw [min_eq_left h];exact he false
  | inr h => rw [min_eq_right h];exact he true

end Prism.Chart.Covers
