module

public import Lemmata.RollingBallRegret.HardPayoff
public import Lemmata.RollingBallRegret.MinimaxGame
public import Mathlib.Tactic

/-! Average over the finite frames and then over an arbitrary independent
learner seed. All prefix-feasibility events are intersected before a
seed-dependent good frame or truncation can be selected. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Minimax
open MeasureTheory Finset Filter
open scoped Classical RealInnerProductSpace
variable {k Q m T : ℕ} {D r L ε : ℝ} {S : Type*} [MeasurableSpace S]

/-- Shared finite-frame calculation. Each round pays a fraction of
the signal scale, except for a loss of at most 4w on exceptional frames. -/
theorem frame_sum {I : Type} [Fintype I] {n : ℕ} (e : I → Instance n T D L r)
    (u : I → Space n) (hu : ∀ i, u i ∈ (e i).body.carrier) (A : Strategy (Space n) m)
    (bad : I → ℝ) {a w c γ : ℝ} (a0 : 0 ≤ a) (c0 : 0 ≤ c) (hε : 0 ≤ ε)
    (hγ : 55/100 ≤ γ) (ac : a*Real.sqrt k = w)
    (count : 100*Real.sqrt k*(∑ i, bad i) ≤ Fintype.card I)
    (each : ∀ i, ∀ t : Fin T, c*(ε*(γ*a-4*w*bad i)-r*ε^2/2) ≤
      ⟪(e i).gradient t,(e i).play A t-u i⟫) :
    (Fintype.card I:ℝ)*(c*T*(ε*(a/2)-r*ε^2/2)) ≤ ∑ i, (e i).regret A := by
  let B := ∑ i, bad i
  let N := (Fintype.card I:ℝ)
  have N0 : 0 ≤ N := Nat.cast_nonneg _
  have err : 100*w*B ≤ a*N := by
    calc 100*w*B = a*(100*Real.sqrt k*B) := by rw [← ac]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left count a0
  let reward (i : I) := c*(ε*(γ*a-4*w*bad i)-r*ε^2/2)
  have total : N*(ε*(a/2)-r*ε^2/2) ≤ ∑ i, (ε*(γ*a-4*w*bad i)-r*ε^2/2) := by
    rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,← mul_sum (a := 4*w)]
    simp only [sum_const,card_univ,nsmul_eq_mul]
    change _ ≤ ε*(N*(γ*a)-4*w*B)-N*(r*ε^2/2)
    linarith only [mul_le_mul_of_nonneg_left err hε,mul_nonneg (mul_nonneg hε a0) N0,
      mul_le_mul_of_nonneg_right hγ (mul_nonneg (mul_nonneg hε a0) N0)]
  have accumulated : N*(c*T*(ε*(a/2)-r*ε^2/2)) ≤ ∑ i, (T:ℝ)*reward i := by
    dsimp only [reward]; simp_rw [← mul_assoc]; rw [← mul_sum]
    convert! mul_le_mul_of_nonneg_left total (mul_nonneg (Nat.cast_nonneg T) c0) using 1
    ring
  refine accumulated.trans (sum_le_sum fun i _ => ?_)
  apply le_trans _ ((e i).loss_le_regret _ (hu i))
  rw [Instance.loss,← Fin.sum_univ_eq_sum_range (fun t => ⟪(e i).gradient t,(e i).play A t-u i⟫)]
  exact (le_of_eq (by simp : (T:ℝ)*reward i = ∑ _ : Fin T, reward i)).trans
    (sum_le_sum fun t _ => each i t)

theorem hard_average (hk : 0 < k) (hQ : 0 < Q) (hd : 2*r < D) (hr : 0 ≤ r) (hL : 0 ≤ L)
    (hε : 0 ≤ ε) (fits : (T-1)*m < k*k)
    (large : 100*Real.sqrt k*(Fintype.card (Tests T m k):ℝ) ≤ Q*(coordTolerance ((D-2*r)/3) k)^2)
    (μ : Measure S) [IsProbabilityMeasure μ] (A : RandomStrategy S (dimension k Q) m)
    (feasible : A.Feasible μ T D L r) :
    let a := ((D-2*r)/3)/Real.sqrt k
    (Fintype.card (Labels k Q):ℝ)*((L/Real.sqrt (1+ε^2))*T*(ε*(a/2)-r*ε^2/2)) ≤
      ∑ F : Labels k Q, expected μ A (hardInstance F hk hd hr hL ε m T (k*k)) := by
  let w := (D-2*r)/3
  let a := w/Real.sqrt k
  let c := L/Real.sqrt (1+ε^2)
  let N : ℝ := Fintype.card (Labels k Q)
  let env (F : Labels k Q) (cut : ℕ) := hardInstance F hk hd hr hL ε m T cut
  let u (F : Labels k Q) := lastAtom F w hk-r • verticalAxis k Q
  have hw : 0 < w := by dsimp [w]; linarith
  have c0 : 0 ≤ c := by dsimp [c]; positivity
  have a0 : 0 ≤ a := by dsimp [a]; positivity
  have hu (F : Labels k Q) : u F ∈ (env F (k*k)).body.carrier := by
    refine ⟨_,last_mem F hk hd,-(r • verticalAxis k Q),?_,(sub_eq_add_neg ..).symm⟩
    simp [Metric.mem_closedBall,norm_smul,norm_verticalAxis,abs_of_nonneg hr]
  have ok : ∀ᵐ s ∂μ, ∀ (F : Labels k Q) (t : Fin T) (cut : ℕ),
      (env F cut).play (A.policy s) t ∈ (env F cut).body.carrier :=
    ae_all_iff.mpr fun F => ae_all_iff.mpr fun t => ae_all_iff.mpr fun cut => feasible _ t t.isLt
  have path : ∀ᵐ s ∂μ, N*(c*T*(ε*(a/2)-r*ε^2/2)) ≤
      ∑ F, (env F (k*k)).regret (A.policy s) := by
    filter_upwards [ok] with s fs
    let bad (F : Labels k Q) : ℝ := if Good (A.policy s) F D r w L ε hk T then 0 else 1
    let B := ∑ F, bad F
    have count : 100*Real.sqrt k*B ≤ N := clean_count (A.policy s) D r w L ε hw hk hQ fits large
    exact frame_sum (fun F => env F (k*k)) u hu (A.policy s) bad a0 c0 hε
      (γ := 59/100) (w := w) (by norm_num) (div_mul_cancel₀ _ (by positivity)) count
      (fun F t => round_payoff F (A.policy s) hk hd hr hL hε t t.isLt fits (fun cut _ => fs F t cut))
  have hi := fun F => A.integrable_regret feasible (env F (k*k))
  have he := integral_mono_ae (integrable_const _) (integrable_finsetSum _ (fun F _ => hi F)) path
  rw [integral_finsetSum _ (fun F _ => hi F)] at he
  change N*(c*T*(ε*(a/2)-r*ε^2/2)) ≤ ∑ F, ∫ s, (env F (k*k)).regret (A.policy s) ∂μ
  simpa only [integral_const,probReal_univ,one_smul] using he

end Lemmata.RollingBallRegret.Minimax
