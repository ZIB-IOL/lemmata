module

public import Lemmata.RollingBallRegret.Unknown.BallStep
public import Mathlib.Tactic

/-! The one-grid-step inequality for both the core point and the actual
rounded reply. The tag payment is the formal coefficient before embedding. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree.Frame
open Finset Classical Real LowerUnits Minimax Node
open scoped RealInnerProductSpace
variable {n T m : ℕ} {C η : ℝ} {U : LowerUnits T m C} (F : Frame U n η)
  {x : Node (slots T m)} {v : Space n} {s : Finset (Node (slots T m))} {a : Coord (slots T m)}

def p (T m : ℕ) (g : Guess (slots T m)) : Coord (slots T m) → ℝ
  | .inl (i,j) => if g i = j then σ T m else 0
  | .inr _ => 0

def w (U : LowerUnits T m C) (x : Node (slots T m)) : Coord (slots T m) → ℝ
  | .inl _ => 0
  | .inr b => if b ∈ x.path then b.coeff U else 0

theorem read_prediction (a : Coord (slots T m)) (g : Guess (slots T m)) :
    ⟪F.axis a, F.prediction g⟫ = p T m g a := by
  rw [prediction, inner_sum]
  cases a with
  | inl a =>
    obtain ⟨i, j⟩ := a
    rw [sum_eq_single i]
    · simp [axis, real_inner_smul_right, F.orth, p, eq_comm]
    · intro k _ h
      simp [axis, real_inner_smul_right, F.orth, Ne.symm h]
    simp
  | inr b =>
    rw [p]
    apply sum_eq_zero
    intro i _
    rw [real_inner_smul_right, real_inner_comm]
    simp [axis, F.transverse _ _ (F.mem b)]

theorem read_correction (hx : x.Legal U) (ha : Valid U a) :
    |⟪F.axis a, F.correction x.grid⟫ - Grid.value (τ T m) x.grid a| ≤ τ T m / 2 := by
  have he := read_error (s := x.grid.toFinset) (w := Grid.value (τ T m) x.grid)
    (u := F.axis) (v := F.axis a) (η := η) (fun b => if b = a then 1 else 0)
    (fun _ _ => Grid.nonneg (step_pos U).le _ _) (by
      intro b hb
      by_cases h : b = a
      · subst b; simpa [F.axis_unit ha] using F.accuracy.nonneg
      simpa [h] using F.off_diag ha (valid_grid hx hb) (Ne.symm h))
  have hr := he.trans (F.accuracy.error (grid_size hx) (grid_energy hx))
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq'] at hr
  split_ifs at hr with h
  · exact hr
  rw [Grid.zero (Multiset.mem_toFinset.not.mp h)]
  exact hr

theorem read_penalty (hx : x.Legal U) (ha : Valid U a) :
    |⟪F.axis a, F.penalty x.path⟫ - w U x a| ≤ τ T m / 2 := by
  cases a with
  | inl i =>
    simp [axis, penalty, inner_sum, real_inner_smul_right, F.transverse _ _ (F.mem _), w]
    exact div_nonneg (step_pos U).le (by norm_num)
  | inr b =>
    have he := read_error (s := x.path) (w := fun i => i.coeff U)
      (u := F.tag) (v := F.tag b) (η := η) (fun i => if i = b then 1 else 0)
      (fun _ _ => sqrt_nonneg _) (by
        intro i hi
        by_cases h : i = b
        · subst i; simpa [F.norm b (ha b rfl)] using F.accuracy.nonneg
        simpa [h] using F.coherent _ (ha b rfl) _ (hx.dep (x.path_subset hi)) (Ne.symm h))
    simpa [axis, penalty, w] using he.trans (F.accuracy.error (path_size hx) hx.tag_energy)

def Step (F : Frame U n η) (x : Node (slots T m)) (Y : Space n) :=
  ∀ a, Valid U a → ⟪F.axis a, Y⟫ ≤ p T m x.guess a +
    3 * Grid.value (τ T m) x.grid a - w U x a + 4 * τ T m

theorem read_point (hx : x.Legal U) (ha : Valid U a) :
    ⟪F.axis a, F.point x⟫ ≤ p T m x.guess a + Grid.value (τ T m) x.grid a -
      w U x a + τ T m := by
  rw [point, inner_sub_right, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_comm F.e (F.axis a), F.flat, F.read_prediction]
  linarith only [(abs_le.mp (F.read_correction hx ha)).2, (abs_le.mp (F.read_penalty hx ha)).1]

theorem core_step (hx : x.Legal U) : F.Step x (F.point x) := by
  intro a ha
  linarith only [F.read_point hx ha, Grid.nonneg (step_pos U).le x.grid a, step_pos U]

variable {F}

theorem ApproxBest.grid_step {δ : ℝ} (h : F.ApproxBest v x δ) (hide : F.Hidden v s) (hs : Marked U s)
    (hn : s.card < (slots T m)) (low : x.height T m ≤ U.d ^ 2 / 4) :
    F.Step x (F.point x + U.a • v) := by
  intro a ha
  rw [inner_add_right, real_inner_smul_right]
  linarith only [F.read_point h.legal ha, h.ball_step hide hs hn low ha]

theorem Best.grid_step (h : F.Best v x) (hide : F.Hidden v s) (hs : Marked U s)
    (hn : s.card < (slots T m)) (low : x.height T m ≤ U.d ^ 2 / 4) :
    F.Step x (F.point x + U.a • v) := by
  exact h.approx.grid_step hide hs hn low

end Lemmata.RollingBallRegret.Unknown.Tree.Frame
