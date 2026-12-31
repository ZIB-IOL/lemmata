module

public import Lemmata.RollingBallRegret.Known.Separation
public import Lemmata.RollingBallRegret.HardPayoff
public import Mathlib.Tactic

/-! Feed the policy the next prefix oracle at each slot. All probes
are causal in the labels. On the good event every fixed later prefix
agrees with the simulation through the play in question. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Known.Setup
open Minimax Real
open scoped Classical RealInnerProductSpace
variable {k Q T m : ℕ} {D r L : ℝ} {kind : PublicSet} (P : Setup k D r kind)
  (F : Labels k Q) (hL : 0 ≤ L)

def game (m T c : ℕ) : Instance (dimension k Q) T D L r where
  body := P.body F c
  oracle := P.oracle F c
  measurable_oracle := (P.data F c).measurable P.width P.hr
  gradient := hardGradient F P.hk m L P.ε
  norm_gradient t _ := (norm_tiltedGradient hL P.ε _ _
    (baseLoss_norm _ (directionFrame_orth F) (slotAt P.hk (t*m))) (norm_verticalAxis ..)
    ((real_inner_comm ..).trans (loss_flat _ _ (fun h => (perpendicular_frame F h).1) _))).le

def replies : Responses (dimension k Q) m :=
  fun t j => (P.oracle F (callTime t j + 1)).answer

variable (A : Strategy (Space (dimension k Q)) m)

def trace (L : ℝ) :=
  simRun A (P.replies F) (hardGradient F P.hk m L P.ε)

def normal (L : ℝ) (A : Strategy (Space (dimension k Q)) m) (F : Labels k Q)
    (t : ℕ) (j : Fin m) :=
  -unitDirection (probe A (P.trace F A L) t j)

theorem agree_normal {F G : Labels k Q} (t : ℕ) (j : Fin m) (hi : callTime t j < k*k)
    (agree : Agree F G (2*callTime t j)) :
    P.normal L A F t j = P.normal L A G t j := by
  apply congrArg (fun q => -unitDirection q)
  apply probe_congr
  · intro s hs
    have le := prev_grad_time hs j
    have eq := agree_loss (slotAt P.hk (s*m)) (agree.mono (by rw [stamp_slot P.hk (le.trans_lt hi)]; omega))
    simp only [hardGradient,eq]
  · intro s ht hs z
    have less := (call_lt_end ht z).trans_le (prev_grad_time hs j)
    exact P.agree_answer (less.trans hi) (agree.mono (by omega))
  intro z hz
  have less : callTime t z < callTime t j := Nat.add_lt_add_left hz _
  exact P.agree_answer (less.trans hi) (agree.mono (by omega))

theorem few (L : ℝ) (hQ : 0 < Q) (fits : (T-1)*m < k*k)
    (large : 100*√k*(Fintype.card (Tests T m k):ℝ) ≤ Q*P.η^2) :
    100*√k*(∑ F, if ProbesSmall (P.normal L A) P.η T F then (0:ℝ) else 1) ≤
      Fintype.card (Labels k Q) := by
  refine probe_count _ P.eta_pos P.hk hQ fits ?_ (P.agree_normal A) large
  intro F t j
  unfold normal
  by_cases hz : probe A (P.trace F A L) t j = 0
  · simp [hz,unitDirection]
  rw [norm_neg,norm_unitDirection hz]

theorem play (good : ProbesSmall (P.normal L A) P.η T F) (t : ℕ) (ht : t < T)
    (c : ℕ) (tc : t*m ≤ c) (ck : c ≤ k*k) :
    (P.game F hL m T c).play A t = A.position 0 (P.trace F A L) t := by
  let R : Responses (dimension k Q) m := P.replies F
  let g := hardGradient F P.hk m L P.ε
  let O := P.oracle F c
  have hc : A.Consistent O (simRun A R g) (t+1) := by
    apply consistent_sim
    intro s hs st j
    have sic := (call_lt_end hs j).trans_le ((Nat.mul_le_mul_right m (by omega : s ≤ t)).trans tc)
    exact (P.stable sic ck (q := probe A (P.trace F A L) s j) (good s (by omega) hs j)).symm
  have he := A.run_prefix O (simRun A R g) hc g (fun s _ => (sim_grad A R g s).symm)
  exact A.position_prefix (fun s hs => he s (by omega))

end Lemmata.RollingBallRegret.Known.Setup
end
