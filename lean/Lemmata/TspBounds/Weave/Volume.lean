module

public import Lemmata.TspBounds.Weave.Convolution
public import Lemmata.TspBounds.Weave.Power

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Adapted from Weighted.Volume. Use the exponential saving for the
two free ends of each type, the translation and the shuffle losses. -/
noncomputable section
namespace Weave
open Finset TspCount Filter
open FixedHost.Rank (Cube translate evaluate)
open TspWeighted (valid shiftBy)
open scoped BigOperators

theorem rare :
    ∀ᶠ n : ℕ in atTop, 8 * (2:ℝ)^(3*n) * bound blocks n <
      z^(target*n) * 2^(3*(blocks+1)*n) := by
  filter_upwards [absorb_poly 1 (by norm_num) (9*blocks) (show (1:ℝ) < 2 by norm_num),
    eventually_ge_atTop (1:ℕ)] with n hn hn'
  rw [one_mul] at hn
  have hp := C_pos
  unfold bound
  calc
    _ = ((2:ℝ)^(3+3*n+6*n) * (n+1:ℝ)^(9*blocks) *
         C^(3*(blocks+1)*n)) * 2^(blocks*n) := by
      rw [pow_add,pow_add,pow_add]; ring
    _ ≤ (2^(3+3*n+6*n) * 2^n * C^(3*(blocks+1)*n)) * 2^(blocks*n) := by gcongr
    _ < (2^(512*n) * C^(3*(blocks+1)*n)) * 2^(blocks*n) := by
      rw [← pow_add]
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
        (pow_lt_pow_right₀ (by norm_num) (by omega)) (by positivity)) (by positivity)
    _ ≤ (2^(2*(blocks+1)*n) * z^(target*n)) * 2^(blocks*n) :=
      mul_le_mul_of_nonneg_right (scale n) (by positivity)
    _ ≤ _ := by
      rw [mul_comm _ (z^_),mul_assoc,← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by unfold blocks; omega))
        (pow_nonneg z_pos.le _)

variable {l n : ℕ}
abbrev Code (l n : ℕ) := Switch l n → Finset (Name n)

def expensive (w : Wiring l n) (t : Twists l n) : Prop :=
  ∀ x y u g, (∀ j, valid (readings w x y u g j)) → target*n < score t (readings w x y u g)

def fraction (w : Wiring l n) (S : Code l n) :=
  (𝔼 t, ∑ v, Z w (translate S t v)) / z^(target*n)

lemma fraction_nn (w : Wiring l n) (S : Code l n) : 0 ≤ fraction w S :=
  div_nonneg (expect_nonneg fun _ _ => sum_nonneg fun _ _ => Z_nn _ _) (pow_nonneg z_pos.le _)

theorem choose_base (w : Wiring l n) (S : Code l n) (h : fraction w S < 1) :
    ∃ t, ∀ v, expensive w (translate S t v) := by
  rw [fraction,div_lt_iff₀ (pow_pos z_pos _),one_mul] at h
  obtain ⟨t,ht⟩ := have_small h
  refine ⟨t,fun v x y u g hv => ?_⟩
  have hx := (included w (translate S t v) x y u g hv).trans
    (single_le_sum (f := fun a => Z w (translate S t a)) (fun _ _ => Z_nn _ _) (mem_univ v))
  by_contra! hh
  exact ht.not_ge ((pow_le_pow_of_le_one z_pos.le z_lt.le hh).trans hx)

lemma fraction_eq (w : Wiring l n) (S : Code l n) :
    fraction w S = 2^(3*n) * ((∑ t, Z w t) / 2^(3*(l+1)*n)) / z^(target*n) := by
  have he (v) : (𝔼 t, Z w (translate S t v)) = 𝔼 t, Z w t :=
    Fintype.expect_equiv (shiftBy (evaluate S v)) _ _ (fun _ => rfl)
  rw [fraction,expect_sum_comm]
  simp only [he,sum_const,card_univ,nsmul_eq_mul,Fintype.expect_eq_sum_div_card]
  simp only [Twists,Cube,Fintype.card_fun,name_card,switch_card,Fintype.card_bool,Nat.cast_pow,
    Nat.cast_ofNat]

theorem expected_fraction :
    ∀ᶠ n : ℕ in atTop, ∀ S : Code blocks n, (𝔼 w, fraction w S) < 1/8 := by
  filter_upwards [rare] with n hn S
  simp only [fraction_eq,div_eq_mul_inv,← expect_mul,← mul_expect]
  rw [← div_eq_mul_inv,← div_eq_mul_inv,← div_eq_mul_inv,div_lt_div_iff₀ (pow_pos z_pos _) (by norm_num),
    ← mul_div_assoc,div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul]
  rw [mul_comm _ (8:ℝ),← mul_assoc]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (expected_sum _ _) (by positivity)) hn

end Weave
