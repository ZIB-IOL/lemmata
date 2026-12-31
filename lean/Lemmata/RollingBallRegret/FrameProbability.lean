module

public import Lemmata.RollingBallRegret.HardRun
public import Mathlib.Tactic

/-! A union bound over the actual simulated queries and unseen frame
coordinates, uniform in the learner. The ambient dimension can be chosen
before the learner is given the instance distribution. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Minimax
open Finset
open scoped Classical RealInnerProductSpace
variable {k Q m T : ℕ}

abbrev Tests (T m k : ℕ) := Fin T × Fin m × FrameIndex k

theorem dimension_choice (T m k : ℕ) (η : ℝ) (hp : 0 < η) :
    ∃ Q : ℕ, 0 < Q ∧ 100*Real.sqrt k*(Fintype.card (Tests T m k):ℝ) ≤ Q*η^2 := by
  obtain ⟨z,hz⟩ := exists_nat_gt (100*Real.sqrt k*(Fintype.card (Tests T m k):ℝ)/η^2)
  refine ⟨z+1,by omega,?_⟩
  apply (div_le_iff₀ (sq_pos_of_pos hp)).mp
  exact hz.le.trans (by exact_mod_cast Nat.le_succ z)

/-- The counting argument only depends on the query at a slot being
unchanged when a still-hidden coordinate is resampled. -/
def ProbesSmall (v : Labels k Q → ℕ → Fin m → Space (dimension k Q)) (η : ℝ)
    (T : ℕ) (F : Labels k Q) : Prop :=
  ∀ t < T, 0 < t → ∀ j h, 2 * callTime t j < arrival h →
    |v F t j (coordBlock k Q h (F h))| ≤ η

theorem probe_count (v : Labels k Q → ℕ → Fin m → Space (dimension k Q))
    {η : ℝ} (ηpos : 0 < η) (hk : 0 < k) (hQ : 0 < Q) (fits : (T-1)*m < k*k)
    (norm : ∀ F t j, ‖v F t j‖ ≤ 1)
    (agree_v : ∀ {F F'} t j, callTime t j < k*k → Agree F F' (2*callTime t j) →
      v F t j = v F' t j)
    (large : 100*Real.sqrt k*(Fintype.card (Tests T m k):ℝ) ≤ Q*η^2) :
    100*Real.sqrt k*(∑ F : Labels k Q, if ProbesSmall v η T F then (0:ℝ) else 1) ≤
      Fintype.card (Labels k Q) := by
  classical
  let q (F : Labels k Q) (e : Tests T m k) := v F e.1 e.2.1
  let used (e : Tests T m k) := 0 < e.1.val ∧ 2*callTime (e.1:ℕ) e.2.1 < arrival e.2.2
  let hit (F : Labels k Q) (e : Tests T m k) : ℝ :=
    if used e ∧ η < |q F e (coordBlock k Q e.2.2 (F e.2.2))| then 1 else 0
  have pos (F e) : 0 ≤ hit F e := by dsimp only [hit]; split_ifs <;> norm_num
  have union (F : Labels k Q) : (if ProbesSmall v η T F then (0:ℝ) else 1) ≤ ∑ e, hit F e := by
    by_cases good : ProbesSmall v η T F
    · simpa only [ite_eq_left good] using sum_nonneg (s := univ) (fun e _ => pos F e)
    · rw [ite_eq_right good]
      simp only [ProbesSmall,not_forall,not_le] at good
      obtain ⟨t,ht,ht0,j,h,later,big⟩ := good
      let e : Tests T m k := (⟨t,ht⟩,j,h)
      have yes : hit F e=1 := ite_eq_left ⟨⟨ht0,later⟩,big⟩
      exact yes ▸ single_le_sum (f := hit F) (fun b _ => pos F b) (mem_univ e)
  have each (e : Tests T m k) : (Q:ℝ)*η^2*(∑ F, hit F e) ≤ Fintype.card (Labels k Q) := by
    by_cases use : used e
    · have lt := (call_lt_end use.1 e.2.1).trans_le (Nat.mul_le_mul_right m
          (show e.1.val ≤ T-1 by have := e.1.isLt; omega))
      have fresh (F : Labels k Q) (z : Fin Q) : q (Function.update F e.2.2 z) e = q F e := by
        have agree : Agree (Function.update F e.2.2 z) F (2*callTime e.1 e.2.1) :=
          fun h before => Function.update_of_ne (by rintro rfl; exact (not_le_of_gt use.2) before) ..
        exact agree_v _ _ (lt.trans fits) agree
      have hnorm (F : Labels k Q) : ‖q F e‖ ≤ 1 := norm F _ _
      simpa only [hit,use,true_and,Fintype.card_fin] using
        hidden_coordinate_count e.2.2 (coordBlock k Q e.2.2) (fun F => q F e) fresh hnorm ηpos.le
    · simp [hit,use]
  let B := ∑ F : Labels k Q, if ProbesSmall v η T F then (0:ℝ) else 1
  let C : ℝ := Fintype.card (Labels k Q)
  let M : ℝ := Fintype.card (Tests T m k)
  have aggregate : (Q:ℝ)*η^2*B ≤ M*C := by
    have hu := sum_le_sum (s := (univ : Finset (Labels k Q))) (fun F _ => union F)
    rw [sum_comm (f := hit)] at hu
    apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (Q:ℝ)*η^2)).trans
    rw [mul_sum]
    exact (sum_le_sum (s := (univ : Finset (Tests T m k))) fun e _ => each e).trans_eq
      (by simp [M,C])
  have M0 : 0 ≤ M := by dsimp [M]; positivity
  have B0 : 0 ≤ B := sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  have Qp : 0 < (Q:ℝ)*η^2 := by positivity
  change 100*Real.sqrt k*B ≤ C
  apply le_of_mul_le_mul_left (a := (Q:ℝ)*η^2) _ Qp
  nlinarith only [mul_le_mul_of_nonneg_left aggregate (by positivity : 0 ≤ 100*Real.sqrt k),
    mul_le_mul_of_nonneg_right large (by dsimp [C]; positivity : 0 ≤ C)]

theorem clean_count (A : Strategy (Space (dimension k Q)) m) (D r w L ε : ℝ)
    (hw : 0 < w) (hk : 0 < k) (hQ : 0 < Q) (fits : (T-1)*m < k*k)
    (large : 100*Real.sqrt k*(Fintype.card (Tests T m k):ℝ) ≤ Q*(coordTolerance w k)^2) :
    100*Real.sqrt k*(∑ F : Labels k Q, if Good A F D r w L ε hk T then (0:ℝ) else 1) ≤
      Fintype.card (Labels k Q) := by
  let v (F : Labels k Q) t j := unitDirection (horizontal (verticalAxis k Q)
    (probe A (hardTrace A F D r w L ε hk) t j))
  refine probe_count v (η := coordTolerance w k) (by
    unfold coordTolerance tailTolerance decoyRadius; positivity) hk hQ fits ?_ ?_ large
  · intro F t j
    unfold v
    by_cases hz : horizontal (verticalAxis k Q) (probe A (hardTrace A F D r w L ε hk) t j) = 0
    · simp [hz,unitDirection]
    rw [norm_unitDirection hz]
  intro F F' t j hi agree
  exact congrArg (fun x => unitDirection (horizontal (verticalAxis k Q) x))
    (adaptive_probe_agree A D r w L ε hk t j hi agree)

end Lemmata.RollingBallRegret.Minimax
