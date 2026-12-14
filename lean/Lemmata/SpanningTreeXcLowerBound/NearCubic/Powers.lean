module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Bounds

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Tail bounds and conditional amplification on the whole core. The
tolerance absorbs the loss in a coarse near-mode estimate.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
open Filter
variable {n s k r : ℕ} {L : ℝ}
namespace Scale
variable (c : Scale n s k L)
include c
set_option exponentiation.threshold 2500

lemma two_pow : (2:ℝ)^(4*k) ≤ (n:ℝ)^404 := by
  have h : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  calc
    _ ≤ (exp 1)^(4*k) := pow_le_pow_left₀ (by norm_num) h _
    _ = exp ((4*k:ℕ):ℝ) := by rw [← exp_nat_mul,mul_one]
    _ ≤ exp (↑(404:ℕ)*L) := by rw [exp_le_exp]; push_cast; linarith [c.khi]
    _ = _ := by rw [exp_nat_mul,c.expL]

lemma four_lower (m q : ℕ) (h : (m:ℝ)*L ≤ q) : (n:ℝ)^m ≤ (4:ℝ)^q := by
  calc
    _ = exp (↑m*L) := by rw [exp_nat_mul,c.expL]
    _ ≤ exp (↑q * 1) := by rw [exp_le_exp,mul_one]; exact h
    _ ≤ _ := by rw [exp_nat_mul]; exact pow_le_pow_left₀ (exp_pos _).le BranchingScale.exp_one_four _

lemma moments_ok : (2:ℝ)^(4*k)*(1/4)^moments L ≤ tolerance n := by
  have hh := c.four_lower 1000 (moments L) (by simpa [moments] using Nat.le_ceil (1000*L))
  have hn := c.np
  rw [div_pow,one_pow,tolerance]
  refine (mul_le_mul c.two_pow (one_div_le_one_div_of_le (by positivity) hh)
    (by positivity) (by positivity)).trans ?_
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ c.n1 (by decide)

lemma mask_ok : (2:ℝ)^(4*k)*tiny n ≤ tolerance n := by
  have hn := c.np
  unfold tiny tolerance
  refine (mul_le_mul_of_nonneg_right c.two_pow (by positivity : (0:ℝ) ≤ 1/(n:ℝ)^1000)).trans ?_
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ c.n1 (by decide)

lemma repair_tail : (n+1:ℝ)*(1/2)^repairs L ≤ rare n*riskLimit n L/16 := by
  have hn := c.np
  have hp := c.Lp
  have hh : (n:ℝ)^4000 ≤ (2:ℝ)^repairs L := by
    have ht := Nat.le_ceil (10000*L)
    let t := ⌈4000*L⌉₊
    have ht' : (4000:ℝ)*L ≤ t := Nat.le_ceil _
    have ht'' : (t:ℝ) < 4000*L+1 := Nat.ceil_lt_add_one (by positivity)
    have he : 2*t ≤ repairs L := by
      apply Nat.cast_le (α := ℝ) |>.mp
      unfold repairs
      push_cast
      linarith [c.big]
    refine le_trans (c.four_lower 4000 t (by simpa using ht')) ?_
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) he
  rw [div_pow,one_pow]
  refine (mul_le_mul (show (n+1:ℝ) ≤ 2*n by linarith [c.n1])
    (one_div_le_one_div_of_le (by positivity) hh) (by positivity) (by positivity)).trans ?_
  have he : (32:ℝ) ≤ 10^14*L^2 := by linarith [one_le_pow₀ (n := 2) c.L1]
  unfold rare riskLimit
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he hn.le) (by positivity)) (by norm_num))
  field_simp
  nlinarith [one_le_pow₀ (n := 1998) c.n1]

lemma no_owner : ((2*s:ℕ):ℝ)*(15/16)^k ≤ 1/8 := by
  have hn := c.np
  have hh : (15/16:ℝ)^k ≤ 1/(n:ℝ)^2 := by
    calc
      _ ≤ (exp (-(1/16)))^k := pow_le_pow_left₀ (by norm_num)
        (by linarith [add_one_le_exp (-(1/16))]) _
      _ = exp (↑k * -(1/16)) := by rw [exp_nat_mul]
      _ ≤ exp (-(↑(2:ℕ)*L)) := by
        rw [exp_le_exp]
        push_cast
        linarith [c.klo,c.Lp]
      _ = _ := by rw [exp_neg,exp_nat_mul,c.expL,one_div]
  refine (mul_le_mul c.bmax hh (by positivity) hn.le).trans ?_
  field_simp
  linarith [c.nbig]

end Scale
end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
