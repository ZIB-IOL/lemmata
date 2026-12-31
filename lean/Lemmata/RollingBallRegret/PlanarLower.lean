module

public import Lemmata.RollingBallRegret.MinimaxGame
public import Lemmata.RollingBallRegret.Stadium
public import Lemmata.RollingBallRegret.Signs
public import Mathlib.Tactic

/-! The fixed planar lower bound for arbitrary independently randomized
learners. The learner may know the stadium and its entire selector. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Minimax
open Finset MeasureTheory
open scoped RealInnerProductSpace
variable {n m T : ℕ} {D L r : ℝ}

/-- The current play can depend on the current oracle replies. Those replies
are fully determined before the current gradient is supplied. -/
theorem position_before (A : Strategy (Space n) m) {C : Body (0 : Space n) D r} (O : Oracle C)
    (g g' : ℕ → Space n) (t : ℕ) (h : ∀ j < t, g j = g' j) :
    A.position 0 (A.run O g) t = A.position 0 (A.run O g') t := by
  have hp := A.run_prefix O (A.run O g') (A.run_consistent O g' t) g
    (fun j hj => (h j hj).trans (A.run_grad O g' j).symm)
  have past : (fun i : Fin t => A.run O g i) = (fun i : Fin t => A.run O g' i) :=
    funext fun i => hp i i.isLt
  have now : (A.run O g t).1 = (A.run O g' t).1 := by
    conv_lhs => rw [Strategy.run]
    conv_rhs => rw [Strategy.run]
    exact congrArg (A.slots O t) past
  by_cases ht : t=0
  · simp [Strategy.position,ht]
  · simp only [Strategy.position,ite_eq_right ht,past,now]

noncomputable def axisGradient (v : Space n) (L : ℝ) (w : Signs.Word T) (t : ℕ) : Space n :=
  if ht : t<T then (L*Signs.sign (w ⟨t,ht⟩)) • v else 0

noncomputable def axisInstance (v : Space n) (hv : ‖v‖ = 1) {C : Body (0 : Space n) D r} (O : Oracle C)
    (ho : Measurable O.answer) (hL : 0 ≤ L)
    (w : Signs.Word T) : Instance n T D L r where
  body := C
  oracle := O
  measurable_oracle := ho
  gradient := axisGradient v L w
  norm_gradient t ht := by
    simp [axisGradient,hv,ht,Signs.sign,apply_ite,norm_smul,abs_of_nonneg hL]


/-- The cancellation proof only needs the two endpoints and the same
fixed oracle on every sign word. -/
theorem axis_average (v : Space n) (hv : ‖v‖ = 1) {C : Body (0 : Space n) D r} (O : Oracle C)
    (ho : Measurable O.answer) (hD : 0 ≤ D)
    (extremes : (D/2) • v ∈ C.carrier ∧ -((D/2) • v) ∈ C.carrier)
    (hL : 0 ≤ L) (hT : 0 < T)
    (A : Strategy (Space n) m) :
    (Fintype.card (Signs.Word T):ℝ)*(L*D*Real.sqrt T/(2*Real.sqrt 3)) ≤
      ∑ w : Signs.Word T, (axisInstance v hv O ho hL w).regret A := by
  let e (w : Signs.Word T) := axisInstance v hv O ho hL w
  let f (t : Fin T) (w : Signs.Word T) := L*⟪v,(e w).play A t⟫
  have play_m (t : Fin T) (w : Signs.Word T) : f t (Signs.flip t w) = f t w := by
    have same := position_before A O (axisGradient v L (Signs.flip t w))
      (axisGradient v L w) t (by
        intro j hj
        have hjT := hj.trans t.isLt
        have hne : (⟨j,hjT⟩ : Fin T) ≠ t := fun he => (Nat.ne_of_lt hj) (congrArg Fin.val he)
        simp [axisGradient,hjT,Signs.flip,hne])
    exact congrArg (fun x : Space n => L*⟪v,x⟫) same
  have cancel : (∑ w, ∑ t : Fin T, Signs.sign (w t)*f t w) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun t _ => Signs.cancel t (f t) (play_m t)
  have each (w : Signs.Word T) :
      (∑ t : Fin T, Signs.sign (w t)*f t w) + (L*D/2)*|Signs.walk w| ≤ (e w).regret A := by
    let s : ℝ := if Signs.walk w < 0 then 1 else -1
    let u : Space n := (s*(D/2)) • v
    have hu : u ∈ (e w).body.carrier := by
      change u ∈ C.carrier
      by_cases h : Signs.walk w < 0
      · simpa [u,s,h] using extremes.1
      · simpa [u,s,h] using extremes.2
    apply le_trans ?_ ((e w).loss_le_regret A hu)
    apply le_of_eq
    unfold Instance.loss
    rw [← Fin.sum_univ_eq_sum_range (fun t => ⟪(e w).gradient t,(e w).play A t-u⟫)]
    have walk : |Signs.walk w| = -s*Signs.walk w := by
      by_cases h : Signs.walk w < 0 <;> simp [s,h,abs_of_neg,abs_of_nonneg,le_of_not_gt]
    rw [walk]
    simp only [Signs.walk,Finset.mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    change _ = ⟪axisGradient v L w t,(e w).play A t-u⟫
    simp only [axisGradient,dite_eq_left t.isLt,inner_sub_right,real_inner_smul_left,
      u,real_inner_smul_right,real_inner_self_eq_norm_sq,hv,one_pow,mul_one,f]
    ring
  have total := sum_le_sum (s := (univ : Finset (Signs.Word T))) fun w _ => each w
  rw [sum_add_distrib,cancel,zero_add,← mul_sum] at total
  have bound := mul_le_mul_of_nonneg_left (Signs.abs_walk T hT) (by positivity : 0 ≤ L*D/2)
  exact (le_of_eq (by ring)).trans (bound.trans total)

noncomputable abbrev signGradient (L : ℝ) (w : Signs.Word T) (t : ℕ) : Space 2 :=
  axisGradient axisX L w t

noncomputable def signInstance {C : Body (0 : Space 2) D r} (O : Oracle C)
    (ho : Measurable O.answer) (hL : 0 ≤ L)
    (w : Signs.Word T) : Instance 2 T D L r :=
  axisInstance axisX norm_axisX O ho hL w

/-- The cancellation proof only needs the two endpoints and the same
fixed oracle on every sign word. -/
theorem sign_average {C : Body (0 : Space 2) D r} (O : Oracle C)
    (ho : Measurable O.answer) (hD : 0 ≤ D)
    (extremes : (D/2) • axisX ∈ C.carrier ∧ -((D/2) • axisX) ∈ C.carrier)
    (hL : 0 ≤ L) (hT : 0 < T)
    (A : Strategy (Space 2) m) :
    (Fintype.card (Signs.Word T):ℝ)*(L*D*Real.sqrt T/(2*Real.sqrt 3)) ≤
      ∑ w : Signs.Word T, (signInstance O ho hL w).regret A :=
  axis_average axisX norm_axisX O ho hD extremes hL hT A

noncomputable def stadiumInstance (hd : 2*r ≤ D) (hr : 0 ≤ r) (hL : 0 ≤ L)
    (w : Signs.Word T) : Instance 2 T D L r :=
  signInstance (stadiumOracle hd hr) (stadium_measurable hd hr) hL w

theorem stadium_average (hd : 2*r ≤ D) (hr : 0 ≤ r) (hL : 0 ≤ L) (hT : 0 < T)
    (A : Strategy (Space 2) m) :
    (Fintype.card (Signs.Word T):ℝ)*(L*D*Real.sqrt T/(2*Real.sqrt 3)) ≤
      ∑ w : Signs.Word T, (stadiumInstance hd hr hL w).regret A := by
  exact sign_average (stadiumOracle hd hr) (stadium_measurable hd hr) (by linarith)
    ((stadiumCore hd).extremes hr) hL hT A

theorem planar_lower {b : ℝ} (hd : 2*r ≤ D) (hr : 0 ≤ r) (hL : 0 ≤ L) (hT : 0 < T)
    (hb : Achievable T m D L r b) : L*D*Real.sqrt T/(2*Real.sqrt 3) ≤ b :=
  finite_hard_lower (n := 2) (by decide) (stadiumInstance hd hr hL)
    (fun _ _ _ _ A _ => Filter.Eventually.of_forall fun s => stadium_average hd hr hL hT (A.policy s)) hb

end Lemmata.RollingBallRegret.Minimax
