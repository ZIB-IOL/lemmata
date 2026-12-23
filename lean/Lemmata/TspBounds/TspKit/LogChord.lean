module

public import Lemmata.TspBounds.TspKit.BalanceForm

@[expose] public section

namespace Lemmata.TspBounds

/-! A logarithmic chord for a positive polynomial with nonnegative
coefficients. The input may be zero, so that no endpoint at minus
infinity is needed. -/
noncomputable section
namespace TspKit.LogChord
open Real Finset
open scoped BigOperators
set_option maxHeartbeats 600000
variable {x l r q a b c : ℝ}

def blend (q a b : ℝ) := (1-q)*a+q*b
structure Fits (x l r q : ℝ) : Prop where
  x0 : 0 ≤ x
  l0 : 0 < l
  r0 : 0 < r
  q0 : 0 ≤ q
  q1 : q ≤ 1
  bound : x ≤ exp (blend q (log l) (log r))

lemma convex (hq : 0 ≤ q) (hq' : q ≤ 1) (a b : ℝ) :
    exp (blend q a b) ≤ blend q (exp a) (exp b) := by
  simpa only [smul_eq_mul,blend] using convexOn_exp.2
    (Set.mem_univ a) (Set.mem_univ b) (sub_nonneg.mpr hq') hq (by ring)

lemma mono (hq : 0 ≤ q) (hq' : q ≤ 1) {u v w z : ℝ} (h : u ≤ v) (g : w ≤ z) :
    blend q u w ≤ blend q v z :=
  add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hq')) (mul_le_mul_of_nonneg_left g hq)

lemma atom (h : Fits x l r q) (u v : ℝ) (n : ℕ) :
    x^n * exp (blend q u v) ≤ blend q (l^n*exp u) (r^n*exp v) := by
  calc
    _ ≤ exp (blend q (log l) (log r))^n*exp (blend q u v) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.x0 h.bound _) (exp_pos _).le
    _ = exp (blend q (n*log l+u) (n*log r+v)) := by
      rw [← exp_nat_mul,← exp_add]
      congr 1
      unfold blend
      ring
    _ ≤ _ := by
      simpa only [exp_add,exp_nat_mul,exp_log h.l0,exp_log h.r0] using
        convex h.q0 h.q1 (n*log l+u) (n*log r+v)

def poly (a b c x : ℝ) := a + b*x + c*x^2

theorem upper (h : Fits x l r q) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 < poly a b c x) (hl : 0 < poly a b c l) (hr : 0 < poly a b c r) :
    log (poly a b c x) ≤ blend q (log (poly a b c l)) (log (poly a b c r)) := by
  let L := -log (poly a b c l)
  let R := -log (poly a b c r)
  have he : poly a b c x * exp (blend q L R) ≤
      blend q (poly a b c l * exp L) (poly a b c r * exp R) := by
    have h0 := mul_le_mul_of_nonneg_left (atom h L R 0) ha
    have h1 := mul_le_mul_of_nonneg_left (atom h L R 1) hb
    have h2 := mul_le_mul_of_nonneg_left (atom h L R 2) hc
    unfold blend poly at *
    linear_combination h0+h1+h2
  have H (y : ℝ) (hy : 0 < y) : y * exp (-log y) = 1 := by rw [exp_neg,exp_log hy,mul_inv_cancel₀ hy.ne']
  change _ ≤ blend q (_ * exp (-log _)) (_ * exp (-log _)) at he
  rw [H _ hl,H _ hr,show blend q 1 1 = 1 by unfold blend;ring] at he
  have hh : log (poly a b c x)+blend q L R ≤ 0 := by
    rw [← exp_le_one_iff,exp_add,exp_log hx]
    exact he
  unfold L R blend at *
  linarith

end TspKit.LogChord
