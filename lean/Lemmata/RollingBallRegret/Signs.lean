module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic

/-! Exact second and fourth moments of a simple symmetric walk and the
first absolute moment used in the fixed planar lower bound. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Signs
open Finset

abbrev Word (T : ℕ) := Fin T → Bool

def sign (b : Bool) : ℝ := if b then 1 else -1

def walk {T : ℕ} (w : Word T) := ∑ t, sign (w t)

def flip {T : ℕ} (t : Fin T) : Word T ≃ Word T where
  toFun w := Function.update w t (!(w t))
  invFun w := Function.update w t (!(w t))
  left_inv w := by ext j; by_cases h : j=t <;> simp [h]
  right_inv w := by ext j; by_cases h : j=t <;> simp [h]

theorem cancel {T : ℕ} (t : Fin T) (f : Word T → ℝ)
    (hf : ∀ w, f (flip t w) = f w) : (∑ w, sign (w t)*f w) = 0 := by
  let g (w : Word T) := sign (w t)*f w
  have neg (w : Word T) : g (flip t w) = -g w := by
    dsimp only [g]; rw [hf]
    change sign (Function.update w t (!(w t)) t)*f w = _
    rw [Function.update_self]
    cases w t <;> simp [sign]
  have h := (flip t).sum_comp g
  simp_rw [neg,sum_neg_distrib] at h
  change (∑ w, g w) = 0
  linarith

private def prepend (T : ℕ) : Bool × Word T ≃ Word (T+1) where
  toFun p := Fin.cons p.1 p.2
  invFun w := (w 0,fun j => w j.succ)
  left_inv p := by simp
  right_inv w := by funext i; cases i using Fin.cases <;> simp

private theorem sum_step {T : ℕ} (f : ℝ → ℝ) :
    (∑ w : Word (T+1), f (walk w)) = ∑ w : Word T, (f (walk w+1)+f (walk w-1)) := by
  rw [← (prepend T).sum_comp (fun w => f (walk w)), Fintype.sum_prod_type, Fintype.sum_bool]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  simp [prepend,walk,Fin.sum_univ_succ,sign,add_comm,sub_eq_add_neg]

theorem moments (T : ℕ) :
    (∑ w : Word T, (walk w)^2) = 2^T*(T:ℝ) ∧
    (∑ w : Word T, (walk w)^4) = 2^T*(3*(T:ℝ)^2-2*T) := by
  induction T with
  | zero => simp [walk]
  | succ T ih =>
    have card : (Fintype.card (Word T):ℝ) = 2^T := by simp [Word]
    constructor
    · rw [sum_step (fun z => z^2)]
      simp_rw [show ∀ x : ℝ, (x+1)^2+(x-1)^2 = 2*x^2+2 by intro x; ring]
      rw [sum_add_distrib,← mul_sum,ih.1,sum_const,card_univ,nsmul_eq_mul,card]
      push_cast; ring
    · rw [sum_step (fun z => z^4)]
      simp_rw [show ∀ x : ℝ, (x+1)^4+(x-1)^4 = 2*x^4+12*x^2+2 by intro x; ring]
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,ih.1,ih.2,
        sum_const,card_univ,nsmul_eq_mul,card]
      push_cast; ring

/-- A quartic minorant of the absolute value avoids any asymptotic or
distributional approximation. -/
theorem abs_walk (T : ℕ) (hT : 0 < T) :
    (Fintype.card (Word T):ℝ)*(Real.sqrt T/Real.sqrt 3) ≤ ∑ w : Word T, |walk w| := by
  let c := Real.sqrt T*Real.sqrt 3
  have hc : 0 < c := by dsimp [c]; positivity
  have hc2 : c^2 = 3*(T:ℝ) := by dsimp [c]; rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by norm_num)]; ring
  have point (x : ℝ) : 3*c^2*x^2-x^4 ≤ (2*c^3)*|x| := by
    have h := mul_nonneg (mul_nonneg (abs_nonneg x) (sq_nonneg (|x|-c)))
      (add_nonneg (abs_nonneg x) (by linarith : 0 ≤ 2*c))
    have h4 : |x|^4 = x^4 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]
    nlinarith only [h,sq_abs x,h4]
  have h := sum_le_sum (s := (univ : Finset (Word T))) (fun w _ => point (walk w))
  rw [sum_sub_distrib,← mul_sum,← mul_sum,(moments T).1,(moments T).2] at h
  have card : (Fintype.card (Word T):ℝ) = 2^T := by simp [Word]
  rw [card]
  have e : Real.sqrt T/Real.sqrt 3 = c/3 := by
    dsimp only [c]; field_simp; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [e]
  apply le_of_mul_le_mul_left (a := 2*c^3) ?_ (by positivity)
  refine le_trans ?_ h
  have hc4 := congrArg (·^2) hc2
  nlinarith only [mul_nonneg (by positivity : 0 ≤ (2:ℝ)^T) (by positivity : 0 ≤ (T:ℝ)),
    congrArg (fun z : ℝ => (2:ℝ)^T*z) hc4,congrArg (fun z : ℝ => (2:ℝ)^T*T*z) hc2]

end Lemmata.RollingBallRegret.Signs
