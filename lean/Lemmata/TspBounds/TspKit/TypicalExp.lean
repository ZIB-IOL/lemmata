module

public import Lemmata.TspBounds.TspKit.TypicalPrices

@[expose] public section

namespace Lemmata.TspBounds

/-! Elementary exponential estimates, including the row tilt and
a directed rounding test for the numerical witnesses. -/
noncomputable section
namespace Typical
open Finset Real

def lam : ℝ := 0.3917
def eta : ℝ := lam ^ 2
def X : ℝ := 0.14392
def top : ℝ := 0.8844
def tau : ℝ := 0.48342
def eps : ℝ := 0.00002
def rho : ℝ := 0.00001
def stepA : ℝ := 3.140
def stepW : ℝ := 2.613
def pairU : ℝ := 2.228

lemma eta_pos : 0 < eta := by norm_num [eta,lam]

def taylor (z : ℝ) :=
  1+z+z^2/2+z^3/6+z^4/24+z^5/120+7*z^6/4320

lemma series {x : ℝ} (h : |x| ≤ 1) : exp x ≤ taylor x := by
  have ha := (abs_le.mp (Real.exp_bound h (by decide : 0 < 6))).2
  rw [Even.pow_abs (by decide : Even 6)] at ha
  norm_num [sum_range_succ, Nat.factorial] at ha
  unfold taylor
  linarith

def up (x : ℝ) : ℝ := taylor (x/32)^32

lemma ceiling {x y : ℝ} (h : |x| ≤ 32) (he : up x ≤ y) : exp x ≤ y := by
  have ht : |x/32| ≤ 1 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<32)]; linarith
  refine le_trans ?_ he
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le (series ht) 32)
  rw [← Real.exp_nat_mul]
  exact le_of_eq (by push_cast; congr 1; ring)

lemma row_tilt {x : ℝ} (h : |x| ≤ 1) :
    cosh x - x*sinh x ≤ 1 - x^2/2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have h₁ := mul_le_mul_of_nonneg_left (series h) (by linarith : 0 ≤ 1-x)
  have h₂ := mul_le_mul_of_nonneg_left (series (by rwa [abs_neg] : |-x| ≤ 1)) (by linarith : 0 ≤ 1+x)
  rw [Real.cosh_eq, Real.sinh_eq]
  unfold taylor at *
  have h₄ : 0 ≤ x^4 := by positivity
  have h₆ : 0 ≤ x^6 := by positivity
  linear_combination h₁/2 + h₂/2 + h₄/8 + 29*h₆/4320

lemma saving : top^3 * exp (4*lam^3+6*(tau+eps+rho)) < 16 := by
  have ht := ceiling (x := 4*lam^3+6*(tau+eps+rho)) (y := up (4*lam^3+6*(tau+eps+rho)))
    (by norm_num [tau,lam,eps,rho,abs_of_pos]) le_rfl
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht (by norm_num [top] : 0 ≤ top^3)) ?_
  norm_num [tau,lam,eps,rho,top,up,taylor]

end Typical
