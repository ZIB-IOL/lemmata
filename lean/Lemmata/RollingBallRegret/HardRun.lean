module

public import Lemmata.RollingBallRegret.SequentialRun
public import Lemmata.RollingBallRegret.TruncatedBody
public import Mathlib.Tactic

/-! Uniform prefix simulation for every learner. The next query is a
function only of the previously exposed frame coordinates. On a clean
frame it agrees with the full oracle and each relevant fixed truncation. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Minimax
open scoped RealInnerProductSpace
variable {k Q m T : ℕ} {D r L ε : ℝ}

def callTime {m : ℕ} (t : ℕ) (j : Fin m) := (t-1)*m+j.val

theorem call_lt_end {t : ℕ} (ht : 0 < t) (j : Fin m) : callTime t j < t*m := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  simp only [callTime,Nat.succ_sub_one,Nat.succ_mul,Nat.add_lt_add_iff_left,j.isLt]

theorem prev_grad_time {s t : ℕ} (lt : s < t) (j : Fin m) : s*m ≤ callTime t j := by
  apply (Nat.mul_le_mul_right m (show s ≤ t-1 by omega)).trans (Nat.le_add_right ..)

noncomputable def hardGradient (F : Labels k Q) (hk : 0 < k) (m : ℕ) (L ε : ℝ) (t : ℕ) :=
  tiltedGradient L ε (baseLoss (directionFrame F) (slotAt hk (t*m))) (verticalAxis k Q)

noncomputable def hardInstance (F : Labels k Q) (hk : 0 < k) (hd : 2*r < D) (hr : 0 ≤ r)
    (hL : 0 ≤ L) (ε : ℝ) (m T c : ℕ) : Instance (dimension k Q) T D L r where
  body := (hardCore F hk hd c).body hr
  oracle := hardOracle F hk hd hr c
  measurable_oracle := hardOracle_measurable F hk hd hr c
  gradient := hardGradient F hk m L ε
  norm_gradient t _ := (norm_tiltedGradient hL ε _ _ (baseLoss_norm _ (directionFrame_orth F) (slotAt hk (t*m)))
    (norm_verticalAxis ..) ((real_inner_comm ..).trans (loss_flat _ _ (fun h => (perpendicular_frame F h).1) _))).le

noncomputable def simAnswers (F : Labels k Q) (D r w : ℝ) (hk : 0 < k) : Responses (dimension k Q) m :=
  fun t j => answer F D r w hk (callTime t j+1)

noncomputable def hardTrace (A : Strategy (Space (dimension k Q)) m) (F : Labels k Q)
    (D r w L ε : ℝ) (hk : 0 < k) :=
  simRun A (simAnswers F D r w hk) (hardGradient F hk m L ε)

theorem adaptive_probe_agree (A : Strategy (Space (dimension k Q)) m) {F F' : Labels k Q}
    (D r w L ε : ℝ) (hk : 0 < k) (t : ℕ) (j : Fin m) (hi : callTime t j < k*k)
    (agree : Agree F F' (2*callTime t j)) :
    probe A (hardTrace A F D r w L ε hk) t j = probe A (hardTrace A F' D r w L ε hk) t j := by
  apply probe_congr
  · intro s hs
    have le := prev_grad_time hs j
    have eq := agree_loss (slotAt hk (s*m)) (agree.mono (by rw [stamp_slot hk (le.trans_lt hi)]; omega))
    simp only [hardGradient,eq]
  · intro s ht hs z
    have less := (call_lt_end ht z).trans_le (prev_grad_time hs j)
    exact agree_answer w hk _ (less.trans hi) (agree.mono (by omega))
  · intro z hz
    have less : callTime t z < callTime t j := Nat.add_lt_add_left hz _
    exact agree_answer w hk _ (less.trans hi) (agree.mono (by omega))

def Good (A : Strategy (Space (dimension k Q)) m) (F : Labels k Q) (D r w L ε : ℝ)
    (hk : 0 < k) (T : ℕ) : Prop :=
  ∀ t < T, 0 < t → ∀ j : Fin m, Clean F w (callTime t j)
    (probe A (hardTrace A F D r w L ε hk) t j)

theorem good_position (A : Strategy (Space (dimension k Q)) m) (F : Labels k Q)
    (hk : 0 < k) (hd : 2*r < D) (hr : 0 ≤ r) (hL : 0 ≤ L) (ε : ℝ)
    (good : Good A F D r ((D-2*r)/3) L ε hk T) (t : ℕ) (ht : t < T)
    (c : ℕ) (tc : t*m ≤ c) (ck : c ≤ k*k) :
    (hardInstance F hk hd hr hL ε m T c).play A t =
      A.position 0 (hardTrace A F D r ((D-2*r)/3) L ε hk) t := by
  let w := (D-2*r)/3
  have hw : 0 < w := by dsimp [w]; linarith
  let R : Responses (dimension k Q) m := simAnswers F D r w hk
  let g := hardGradient F hk m L ε
  let O := hardOracle F hk hd hr c
  have hc : A.Consistent O (simRun A R g) (t+1) := by
    apply consistent_sim
    intro s hs st j
    have sic := (call_lt_end hs j).trans_le ((Nat.mul_le_mul_right m (by omega : s ≤ t)).trans tc)
    exact (clean_answer (D := D) (r := r) hw hk sic ck (good s (by omega) hs j)).symm
  have he := A.run_prefix O (simRun A R g) hc g (fun s _ => (sim_grad A R g s).symm)
  exact A.position_prefix (fun s hs => he s (by omega))

end Lemmata.RollingBallRegret.Minimax
