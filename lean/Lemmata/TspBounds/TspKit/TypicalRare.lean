module

public import Lemmata.TspBounds.TspKit.TypicalMoment

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Uniformly test all label assignments. Penalizing the sum of
exponentials works directly with the hard-translate selection rule. -/
noncomputable section
namespace Typical
open Real Finset TspCount TspKit
open scoped BigOperators
open FixedHost.Rank (Cube)
open Weave (Color Name name_card)
variable {k n d t K : ℕ} {w : Wiring k n}

abbrev Hints (k n : ℕ) := Name n → Tag k
def field (w : Wiring k n) (z : Hints k n) (i : Row k n) :=
  guess fun c => z (names w (i,c))
def test (w : Wiring k n) (y : Twists k n) (z : Hints k n) :=
  ∑ i, spin (affine w y i)*field w z i
def standard (w : Wiring k n) (y : Twists k n) : Prop :=
  ∀ z, test w y z ≤ 6*(k:ℝ)*n*eps
def flag (w : Wiring k n) (y : Twists k n) :=
  ∑ z, exp (eps*(test w y z - 6*(k:ℝ)*n*eps))
def alerts (k n : ℕ) :=
  2 * (4*(k:ℝ)+1)^(6*n) * exp (-4*eps^2*k*n)

lemma flag_nn (w : Wiring k n) (y : Twists k n) : 0 ≤ flag w y :=
  sum_nonneg fun _ _ => (exp_pos _).le

lemma below {y : Twists k n} (h : flag w y < 1) : standard w y := by
  intro z
  have he := (single_le_sum (f := fun z => exp (eps*(test w y z - 6*(k:ℝ)*n*eps)))
    (fun _ _ => (exp_pos _).le) (mem_univ z)).trans_lt h
  have ht := exp_lt_one_iff.mp he
  exact le_of_not_gt fun hh => ht.not_ge (mul_nonneg (by norm_num [eps]) (sub_nonneg.mpr hh.le))

lemma field_sq (w : Wiring k n) (z : Hints k n) (i : Row k n) :
    (eps*field w z i)^2 ≤ eps^2 := by
  have hh : |field w z i| ≤ 1 := tilt_small _ _
  rw [mul_pow,← sq_abs (field w z i)]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) hh)

lemma Regular.fixed_tag (r : Regular w d t K) (z : Hints k n) :
    (𝔼 y, exp (eps*(test w y z - 6*(k:ℝ)*n*eps))) ≤ 2 * exp (-4*eps^2*k*n) := by
  let X (i) := eps*field w z i
  have hm := r.moment X
  have hb : (∏ i, cosh (X i)) ≤ exp (eps^2/2)^(4*k*n) := by
    refine le_trans (prod_le_prod₀ (fun _ _ => (cosh_pos _).le)
      (fun i _ => (cosh_le_exp_half_sq (X i)).trans (exp_le_exp.mpr
        (div_le_div_of_nonneg_right (field_sq w z i) (by norm_num : (0:ℝ) ≤ 2))))) ?_
    rw [prod_const,card_univ,Fintype.card_fin]
  have hi (y) : eps*(test w y z - 6*(k:ℝ)*n*eps) =
      (∑ i, spin (affine w y i)*X i) + (-6*eps^2*k*n) := by
    unfold test X
    rw [mul_sub,mul_sum]
    simp_rw [mul_left_comm eps (spin _)]
    ring
  simp_rw [hi,exp_add]
  rw [← expect_mul]
  refine le_trans (mul_le_mul_of_nonneg_right
    (hm.trans (mul_le_mul_of_nonneg_left hb (by norm_num))) (exp_pos _).le) (le_of_eq ?_)
  rw [mul_assoc,← Real.exp_nat_mul,← exp_add]
  push_cast
  ring_nf

lemma Regular.alert (r : Regular w d t K) :
    (𝔼 y, flag w y) ≤ alerts k n := by
  unfold flag
  rw [expect_sum_comm]
  refine le_trans (sum_le_sum (fun z _ => r.fixed_tag z)) (le_of_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,name_card,
    Fintype.card_prod,Fintype.card_fin,alerts]
  push_cast
  rw [← sq,← pow_mul,show 2*(3*n)=6*n by omega]
  ring

end Typical
