module

public import Lemmata.PolyhedralPPAD.Compiler.ThreeColour

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Two-action degree-three polymatrix games in the weak Nash reduction.
Each player has three incidence slots. Reverse indices give an involution,
and unused slots are fixed points with zero payoffs. -/

open Finset
open scoped Classical
noncomputable section
namespace Lemmata.PolyhedralPPAD.WeakNash
open Compiler

abbrev Seat (m : ℕ) := Fin m × Fin 3

structure Game (m : ℕ) where
  rev : Equiv.Perm (Seat m)
  invol : Function.Involutive rev
  pay : Seat m → Bool → Bool → ℚ
  bounds : ∀ s a b, 0 ≤ pay s a b ∧ pay s a b ≤ 1/3
  loop : ∀ s, (rev s).1 = s.1 → ∀ a b, pay s a b = 0

def mix (x : ℝ) (u : Bool → ℝ) := (1-x) * u false + x * u true

lemma mix_le {x c : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) {u : Bool → ℝ} (hu : ∀ a, u a ≤ c) :
    mix x u ≤ c := by
  unfold mix
  nlinarith [mul_le_mul_of_nonneg_left (hu false) (sub_nonneg.mpr hx.2),
    mul_le_mul_of_nonneg_left (hu true) hx.1]

lemma mix_abs {x c : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) {u v : Bool → ℝ}
    (h : ∀ a, |u a - v a| ≤ c) : |mix x u - mix x v| ≤ c := by
  have hp := mix_le hx (u := fun a => u a - v a) (fun a => (abs_le.mp (h a)).2)
  have hn := mix_le hx (u := fun a => v a - u a) (c := c) (fun a => by
    linarith [(abs_le.mp (h a)).1])
  unfold mix at *
  apply abs_le.mpr
  constructor <;> linarith

lemma mix_move {x y c : ℝ} {u : Bool → ℝ} (hu : ∀ a, 0 ≤ u a ∧ u a ≤ c) :
    |mix x u - mix y u| ≤ |x-y| * c := by
  rw [show mix x u - mix y u = (x-y)*(u true-u false) by unfold mix; ring,abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr (by
    constructor <;> linarith [(hu true).1,(hu true).2,(hu false).1,(hu false).2])) (abs_nonneg _)

lemma sum_three {c : ℝ} {f g : Fin 3 → ℝ} (h : ∀ j, |f j - g j| ≤ c) :
    |∑ j, f j - ∑ j, g j| ≤ 3*c := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s := univ) (fun j _ => h j)).trans
    (by simp))

variable {m : ℕ} (G : Game m)

def reward (x : Fin m → ℝ) (i : Fin m) (a : Bool) : ℝ :=
  ∑ j : Fin 3, mix (x (G.rev (i,j)).1) (fun b => G.pay (i,j) a b)

def field (x : Fin m → ℝ) (i : Fin m) := reward G x i true - reward G x i false

def changePay (x : Fin m → ℝ) (i : Fin m) (z : ℝ) :=
  mix z (reward G x i) - mix (x i) (reward G x i)

def regret (x : Fin m → ℝ) (i : Fin m) :=
  max (reward G x i false) (reward G x i true) - mix (x i) (reward G x i)

def best (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  if reward G x i false ≤ reward G x i true then 1 else 0

def Weak (ε δ : ℝ) (x : Fin m → ℝ) : Prop :=
  x ∈ cube (Fin m) ∧ ((univ.filter fun i => ε < regret G x i).card : ℝ) ≤ δ * m

variable (x : Fin m → ℝ) (i : Fin m)

lemma changePay_eq (z : ℝ) : changePay G x i z = (z - x i) * field G x i := by
  unfold changePay mix field
  ring

lemma change_le {z : ℝ} (hz : 0 ≤ z ∧ z ≤ 1) : changePay G x i z ≤ regret G x i :=
  sub_le_sub (mix_le hz (fun a => by cases a; exact le_max_left _ _; exact le_max_right _ _)) le_rfl

lemma best_box : best G x ∈ cube (Fin m) := by
  intro j
  unfold best
  split <;> norm_num

lemma best_eq : changePay G x i (best G x i) = regret G x i := by
  unfold changePay regret best
  split
  · rename_i h; simp [mix,max_eq_right h]
  · rename_i h; simp [mix,max_eq_left (le_of_not_ge h)]

/-- The maximum is attained by simultaneous best responses, also for a tie. -/
theorem weakavg : IsGreatest ((fun z : Fin m → ℝ => ndot (z-x) (field G x)) '' cube (Fin m))
    ((∑ j, regret G x j) / m) := by
  refine ⟨⟨best G x,best_box G x,?_⟩,?_⟩
  · simp only [ndot,dot,Fintype.card_fin,Pi.sub_apply,← changePay_eq,best_eq]
  · rintro _ ⟨z,hz,rfl⟩
    simp only [ndot,dot,Fintype.card_fin,Pi.sub_apply,← changePay_eq]
    exact div_le_div_of_nonneg_right (sum_le_sum (fun j _ => change_le G x j (hz j)))
      (Nat.cast_nonneg _)

lemma pay_range (s : Seat m) (a b) :
    0 ≤ (G.pay s a b : ℝ) ∧ (G.pay s a b : ℝ) ≤ 1/3 := by
  exact ⟨by exact_mod_cast (G.bounds s a b).1, by
    simpa using (Rat.cast_le (K := ℝ)).mpr (G.bounds s a b).2⟩

lemma reward_range (hx : x ∈ cube (Fin m)) (a) :
    0 ≤ reward G x i a ∧ reward G x i a ≤ 1 := by
  constructor
  · exact sum_nonneg fun j _ => add_nonneg
      (mul_nonneg (sub_nonneg.mpr (hx _).2) (pay_range G (i,j) a false).1)
      (mul_nonneg (hx _).1 (pay_range G (i,j) a true).1)
  · exact (sum_le_sum (s := univ) (fun j _ => mix_le (hx (G.rev (i,j)).1)
      (fun b => (pay_range G (i,j) a b).2))).trans (by norm_num)

lemma regret_stable (hx : x ∈ cube (Fin m)) {y : Fin m → ℝ} (hy : y ∈ cube (Fin m)) {e : ℝ}
    (h : ∀ j, |y j - x j| ≤ e) : regret G y i ≤ regret G x i + 3*e := by
  have hr (a) : |reward G y i a - reward G x i a| ≤ e := by
    apply le_trans (sum_three (c := e * (1/3)) ?_) (by linarith)
    exact fun j => (mix_move (fun b => pay_range G (i,j) a b)).trans
      (mul_le_mul_of_nonneg_right (h _) (by norm_num))
  have hm := mix_abs (hy i) hr
  have hp := (mix_move (x := y i) (y := x i) (reward_range G x i hx)).trans (mul_le_mul_of_nonneg_right (h i) zero_le_one)
  have hg := max_le (show reward G y i false ≤ max (reward G x i false) (reward G x i true) + e
    by linarith [(abs_le.mp (hr false)).2,le_max_left (reward G x i false) (reward G x i true)])
    (show reward G y i true ≤ _ by
      linarith [(abs_le.mp (hr true)).2,le_max_right (reward G x i false) (reward G x i true)])
  unfold regret
  linarith [(abs_le.mp hm).1,(abs_le.mp hp).1]

end Lemmata.PolyhedralPPAD.WeakNash
