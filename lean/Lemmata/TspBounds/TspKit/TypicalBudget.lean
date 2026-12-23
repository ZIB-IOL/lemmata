module

public import Lemmata.TspBounds.TspKit.TypicalRare
public import Lemmata.TspBounds.TspKit.TypicalTotal

@[expose] public section

namespace Lemmata.TspBounds

/-! Polynomial overhead is absorbed in two stages. First choose a
fixed list size large enough for both tests, then choose a sufficiently
large number of sheets to pay for the empirical histogram. -/
noncomputable section
namespace Typical
open Real Finset TspCount Filter
open scoped BigOperators
variable {k n : ℕ}

def threshold (k n : ℕ) := exp (6*(k:ℝ)*n*(tau+eps))
def gain := exp (4*eps^2)
def growth := quota^4*top^3*exp (6*(tau+eps))
def Large (k : ℕ) : Prop :=
  0 < k ∧ 64*8*loss k^3 ≤ gain^k ∧ 64*8*(4*(k:ℝ)+1)^6 ≤ gain^k

lemma growth_pos : 0 < growth := by
  have := quota_pos
  unfold growth top
  positivity

lemma gain_growth : gain*growth ≤ 1 := by
  have hs : 4*eps^2+4*lam^3+6*(tau+eps) ≤ 4*lam^3+6*(tau+eps+rho) := by
    norm_num [eps,rho,lam,tau]
  have ht := (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hs) (by norm_num [top] : 0 ≤ top^3)).trans saving.le
  unfold gain growth quota
  rw [exp_add,exp_add,show (4:ℝ)*lam^3 = ((4:ℕ):ℝ)*lam^3 by norm_num,
    exp_nat_mul] at ht
  linear_combination ht/16

lemma large : ∀ᶠ k : ℕ in atTop, Large k := by
  have he : 1 < gain := one_lt_exp_iff.mpr (by norm_num [eps])
  filter_upwards [absorb_poly 4 (by norm_num) 30 he,eventually_gt_atTop (0:ℕ)] with k h hk
  let A := 4*(k:ℝ)+1
  have ha : 2 ≤ A := by unfold A; linarith [show (1:ℝ) ≤ k by exact_mod_cast hk]
  have hb : 64*8 ≤ A^9 := by
    exact le_trans (by norm_num : (64:ℝ)*8 ≤ 2^9) (pow_le_pow_left₀ (by norm_num) ha _)
  have hc : loss k ≤ A^7 := by
    unfold loss
    rw [show A^7=A*A^6 by ring]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (show 2*(k:ℝ)+1 ≤ A by unfold A; linarith) 6)
      (by positivity)
  have hd : 0 ≤ loss k := by unfold loss; positivity
  have hd' : 1 ≤ A := by linarith
  refine ⟨hk,?_,?_⟩
  · refine le_trans (mul_le_mul hb (pow_le_pow_left₀ hd hc 3) (by positivity) (by positivity)) ?_
    rw [← pow_mul,← pow_add]
    exact h
  · refine le_trans (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ A^6)) ?_
    rw [← pow_add]
    exact (pow_le_pow_right₀ hd' (by decide : 9+6 ≤ 30)).trans h

lemma price_identity (k n : ℕ) :
    2^(3*n) * threshold k n * budget k n =
    correction k n * (8*loss k^3*growth^k)^n := by
  have ht : threshold k n = (exp (6*(tau+eps))^k)^n := by
    unfold threshold
    rw [← exp_nat_mul,← exp_nat_mul]
    congr 1;ring
  rw [ht,budget,rate,growth,show (2:ℝ)^(3*n)=8^n by rw [pow_mul]; norm_num]
  simp only [mul_pow,pow_mul]
  ring

lemma alert_identity (k n : ℕ) :
    2^(3*n) * alerts k n =
    2 * (8*(4*(k:ℝ)+1)^6 * (gain^k)⁻¹)^n := by
  have ht : exp (-4*eps^2*k*n) = ((gain^k)⁻¹)^n := by
    rw [gain,← exp_nat_mul,← exp_neg,← exp_nat_mul]
    congr 1; ring
  rw [alerts,ht,show (2:ℝ)^(3*n)=8^n by rw [pow_mul]; norm_num,pow_mul]
  simp only [mul_pow]
  ring

lemma volume_decay (h : Large k) :
    ∀ᶠ n : ℕ in atTop, 2 * (2^(3*n) * threshold k n * budget k n) < 1/8 := by
  filter_upwards [absorb_poly (12*k) (by positivity) ((4*k+1)^2*4) (by norm_num : (1:ℝ)<2),
    eventually_ge_atTop (1:ℕ)] with n hc hn
  let x := 8*loss k^3*growth^k
  have hp : 0 ≤ x := by have := growth_pos; unfold x loss; positivity
  have hu : 64*x ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right h.2.1 (pow_nonneg growth_pos.le k)
    rw [← mul_pow] at hh
    have hg : 0 ≤ gain*growth := mul_nonneg (exp_pos _).le growth_pos.le
    unfold x
    linarith only [hh.trans (pow_le_one₀ hg gain_growth)]
  rw [price_identity]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (pow_nonneg hp n))
    (by norm_num : (0:ℝ) ≤ 2)) ?_
  rw [← mul_pow]
  have hr : 2*x ≤ 1/32 := by linarith
  have hh := (pow_le_pow_left₀ (by positivity) hr n).trans
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/32) (by norm_num) hn)
  norm_num at hh
  linarith

lemma alert_decay (h : Large k) (hn : 1 ≤ n) : 2^(3*n) * alerts k n < 1/2 := by
  rw [alert_identity]
  have hp : 0 < gain^k := pow_pos (exp_pos _) _
  have hx : 8*(4*(k:ℝ)+1)^6*(gain^k)⁻¹ ≤ 1/64 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hp]
    linarith only [h.2.2]
  have hh := (pow_le_pow_left₀ (by positivity) hx n).trans
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num) hn)
  norm_num at hh
  linarith

end Typical
