module

public import Lemmata.RollingBallRegret.Signs
public import Lemmata.RollingBallRegret.Statement
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Tactic

/-! Exponential moments and a two-sided counting bound for a uniform
sign word. Tests can point anywhere in the ambient unit ball. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree
open Finset Real Signs
open scoped RealInnerProductSpace
variable {p n : ℕ}

def signedSum (a : Fin p → ℝ) (w : Word p) := ∑ i, sign (w i) * a i

theorem sign_moment (a : Fin p → ℝ) (ha : ∑ i, a i ^ 2 ≤ 1) (t : ℝ) :
    ∑ w : Word p, exp (t * signedSum a w) ≤ Fintype.card (Word p) * exp (t ^ 2 / 2) := by
  let f (i : Fin p) (b : Bool) := exp (t * (sign b * a i))
  have each (i) : ∑ b, f i b ≤ 2 * exp ((t * a i) ^ 2 / 2) := by
    have h := cosh_le_exp_half_sq (t * a i)
    rw [cosh_eq] at h
    simp only [f, Fintype.sum_bool, sign, Bool.false_eq_true, ite_false, ite_true,
      one_mul, neg_mul, mul_neg]
    linarith
  calc
    _ = ∑ w : Word p, ∏ i, f i (w i) := by simp only [signedSum, mul_sum, exp_sum, f]
    _ = ∏ i, ∑ b, f i b := (Fintype.prod_sum (κ := fun _ => Bool) f).symm
    _ ≤ ∏ i, 2 * exp ((t * a i) ^ 2 / 2) :=
      prod_le_prod₀ (fun i _ => sum_nonneg fun b _ => (exp_pos _).le) fun i _ => each i
    _ ≤ _ := by
      rw [prod_mul_distrib, ← exp_sum]
      simp only [prod_const, card_univ, Word, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, mul_pow, ← sum_div, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
        linarith [mul_le_mul_of_nonneg_left ha (sq_nonneg t)])) (by positivity)

theorem sign_tail (a : Fin p → ℝ) (ha : ∑ i, a i ^ 2 ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ((univ.filter fun w => t < |signedSum a w|).card : ℝ) * exp (t ^ 2 / 2) ≤
      2 * Fintype.card (Word p) := by
  let f (w : Word p) := exp (t * signedSum a w) + exp (-t * signedSum a w)
  apply le_of_mul_le_mul_right _ (exp_pos (t ^ 2 / 2))
  rw [mul_assoc, ← exp_add, show t ^ 2 / 2 + t ^ 2 / 2 = t ^ 2 by ring,
    ← nsmul_eq_mul, ← sum_const]
  refine le_trans ?_ ((sum_le_univ_sum_of_nonneg
    (s := univ.filter fun w => t < |signedSum a w|) (f := f)
    fun w => by unfold f; positivity).trans ?_)
  · apply sum_le_sum
    intro w hw
    have h := mul_le_mul_of_nonneg_left (mem_filter.mp hw).2.le ht
    rw [← sq, show t * |signedSum a w| = |t * signedSum a w| by rw [abs_mul, abs_of_nonneg ht]] at h
    rcases le_abs.mp h with h | h
    · exact (exp_le_exp.mpr h).trans (le_add_of_nonneg_right (exp_pos _).le)
    rw [← neg_mul] at h
    exact (exp_le_exp.mpr h).trans (le_add_of_nonneg_left (exp_pos _).le)
  · unfold f
    rw [sum_add_distrib]
    have h := sign_moment a ha (-t)
    rw [neg_sq] at h
    linarith only [h, sign_moment a ha t]

def signVector (u : Fin p → Space n) (w : Word p) :=
  (√(p : ℝ))⁻¹ • ∑ i, sign (w i) • u i

theorem signVector_unit {u : Fin p → Space n} (hu : Orthonormal ℝ u)
    (hp : 0 < p) (w : Word p) : ‖signVector u w‖ = 1 := by
  have hs (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]
  have h : ‖signVector u w‖ ^ 2 = 1 := by
    rw [signVector, norm_smul, mul_pow, ← real_inner_self_eq_norm_sq (∑ i, sign (w i) • u i), hu.inner_sum]
    simp [hs, Real.norm_eq_abs, sq_sqrt, hp.ne']
  nlinarith [norm_nonneg (signVector u w)]

theorem signVector_tail {u : Fin p → Space n} (hu : Orthonormal ℝ u)
    (hp : 0 < p) {η : ℝ} (hη : 0 ≤ η) {v : Space n} (hv : ‖v‖ ≤ 1) :
    ((univ.filter fun w => η < |⟪v, signVector u w⟫|).card : ℝ) * exp (p * η ^ 2 / 2) ≤
      2 * Fintype.card (Word p) := by
  let a (i) := ⟪u i, v⟫
  have ha : ∑ i, a i ^ 2 ≤ 1 := by
    simpa [a, Real.norm_eq_abs] using (hu.sum_inner_products_le (s := univ) v).trans
      (pow_le_pow_left₀ (norm_nonneg _) hv 2)
  have he (w : Word p) : η < |⟪v, signVector u w⟫| ↔ √(p : ℝ) * η < |signedSum a w| := by
    rw [real_inner_comm, signVector, real_inner_smul_left, sum_inner, abs_mul,
      abs_of_pos (by positivity : 0 < (√(p : ℝ))⁻¹), lt_inv_mul_iff₀ (by positivity)]
    simp only [real_inner_smul_left, signedSum, a]
  simp_rw [he]
  simpa only [mul_pow, sq_sqrt (Nat.cast_nonneg p)] using
    sign_tail a ha (show 0 ≤ √(p : ℝ) * η by positivity)

end Lemmata.RollingBallRegret.Unknown.Tree
