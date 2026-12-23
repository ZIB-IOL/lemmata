module

public import Lemmata.TspBounds.Weave.Switch

@[expose] public section

namespace Lemmata.TspBounds

/-! A common operator norm bound works for every pair of unit slot vectors. -/
noncomputable section
namespace Weave
open Finset TspCount
open TspWeighted (Reading valid Vec Mat applyM sq_nn product suffix suffix_step)

lemma diag_bound (p r : ℝ) (hp : p+r ≤ 1) :
    2*(E*p+B*r) ≤ center+slope*(p-r)+(offset+tilt*(p-r)) ∧
    2*(A*p+F*r) ≤ center+slope*(p-r)-(offset+tilt*(p-r)) := by
  have he : 0 ≤ E + B := by unfold E B; have := z_pos; positivity
  have ha : 0 ≤ A + F := by unfold A F; have := z_pos; positivity
  unfold center slope offset tilt
  constructor
  · linear_combination (E+B)*hp
  · linear_combination (A+F)*hp

def Controlled (M : Mat) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧ (∀ X : Vec, (∀ i, 0 ≤ X i) → TspWeighted.sq (applyM M X) ≤ C^2 * TspWeighted.sq X)

lemma matrix_bound {X Y : Vec} (hx : UnitPair X) (hy : UnitPair Y) :
    Controlled (matrix X Y) := by
  have hn (i j) : 0 ≤ matrix X Y i j :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (mass_nn _) (hx.pos _).le) (hy.pos _).le
  refine ⟨hn, ?_⟩
  intro Z hz
  let v := X false*Y false - X true*Y true
  let q := X false*Y true + X true*Y false
  have hq : v^2+q^2=1 := by
    unfold v q
    convert congrArg₂ (· * ·) hx.normal hy.normal using 1 <;> ring
  obtain ⟨h₁,h₂,h₃⟩ := disc hq
  have he : X false*Y false + X true*Y true ≤ 1 := by
    nlinarith [hx.normal,hy.normal,sq_nonneg (X false-Y false),sq_nonneg (X true-Y true)]
  obtain ⟨d₁,d₂⟩ := diag_bound _ _ he
  obtain ⟨e,f,g,k⟩ := matrix_formula X Y
  have hn' (i) : 0 ≤ applyM (matrix X Y) Z i :=
    sum_nonneg fun _ _ => mul_nonneg (hn _ _) (hz _)
  refine le_trans ?_ (symmetric_estimate _ _ _ (Z false) (Z true) h₁ h₂ h₃)
  apply add_le_add
  · apply pow_le_pow_left₀ (hn' _)
    rw [applyM,Fintype.sum_bool,e,f,add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_right d₁ (hz _)) le_rfl
  · apply pow_le_pow_left₀ (hn' _)
    rw [applyM,Fintype.sum_bool,g,k,add_comm]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right d₂ (hz _))

variable {l : ℕ}

lemma suffix_bound (M : Fin l → Mat) (hb : ∀ i, Controlled (M i)) :
    TspWeighted.sq (suffix M) ≤ 2*(C^l)^2 := by
  induction l with
  | zero => simp [TspWeighted.sq,suffix,product]; norm_num
  | succ l ih =>
    rw [suffix_step]
    have hn (i) : 0 ≤ suffix (fun j : Fin l => M j.succ) i :=
      sum_nonneg fun _ _ => prod_nonneg fun _ _ => (hb _).1 _ _
    refine ((hb _).2 _ hn).trans ?_
    have ht := ih (fun i => M i.succ) (fun i => hb _)
    exact (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans_eq (by rw [pow_succ C]; ring)

theorem chain_bound (M : Fin l → Mat) (hb : ∀ i, Controlled (M i)) :
    (∑ x, product M x) ≤ 2*C^l := by
  rw [uncons]
  change ∑ a, suffix M a ≤ _
  rw [Fintype.sum_bool]
  have h := suffix_bound M hb
  unfold TspWeighted.sq at h
  have hp := pow_pos C_pos l
  nlinarith [sq_nonneg (suffix M false - suffix M true)]

end Weave
