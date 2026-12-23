module

public import Lemmata.TspBounds.TspKit.PrismWalshRoles

@[expose] public section

namespace Lemmata.TspBounds

/-! Test the central prediction against the two endpoint characters.
The second moment uses both the diagonal and translated Fourier sums. -/
noncomputable section
namespace Prism.Strata.Walsh
open Tensor Finset
open scoped BigOperators
set_option maxHeartbeats 1300000

def test (i : Fin 6) (y : Core ℝ) (B : Rim ℝ) (d : Signs) :=
  ∑ j : Bool, basis i y B (endpoint i j) * character (endpoint i j) d
def vector (i : Fin 6) (y : Core ℝ) (B : Rim ℝ) (d : Signs) :=
  D i y B d * test i y B d
def diag (i y B j s) :=
  basis i y B (endpoint i j)^2 * hat (D i y B) s ^ 2
def off (i y B j s) :=
  (basis i y B (endpoint i j) * basis i y B (endpoint i (!j))) *
    (hat (D i y B) s * hat (D i y B) (partner i s))

lemma vector_sq (i y B d) : vector i y B d ^ 2 =
    ∑ j : Bool, (basis i y B (endpoint i j)^2 * D i y B d ^ 2 +
      (basis i y B (endpoint i j) * basis i y B (endpoint i (!j))) *
        (character (shift (endpoint i false) (endpoint i true)) d * D i y B d * D i y B d)) := by
  have he (j) : character (endpoint i j) d ^ 2 = 1 := by rw [sq,self]
  simp only [vector,test,Fintype.sum_bool,Bool.not_false,Bool.not_true,add,add_sq,mul_pow,he]
  ring

lemma vector_mean (i y B) :
    (𝔼 d, vector i y B d ^ 2) = ∑ j, ∑ s, (diag i y B j s + off i y B j s) := by
  simp only [vector_sq,expect_sum_comm,expect_add_distrib,← mul_expect,parseval,mixed,diag,off,
    partner,sum_add_distrib,← mul_sum]

variable {y : Core ℝ} {B : Rim ℝ} (hy : ∀ j, allowed (y j)) (hb : ∀ j, bounded (B j))
include hy hb

theorem first_estimate (i) :
    ∑ j, low i j * energy i y B (active (endpoint i j)) ≤
      𝔼 d, R i y B d * vector i y B d := by
  have he (d) : R i y B d * vector i y B d =
      ∑ j, basis i y B (endpoint i j) * (character (endpoint i j) d * A i y B d) := by
    rw [vector,← mul_assoc,R_mul hy hb,test,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [he,expect_sum_comm,← mul_expect,← shape_sq]
  exact sum_le_sum fun j _ => A_bound hy i B j

lemma diag_le (i j s) :
    diag i y B j s ≤ high i s ^ 2 * energy i y B (join s (endpoint i j)) := by
  have he := D_bound hy i B s
  have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,mul_pow] at hh
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans ?_
  rw [mul_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (two_bound hy hb _ _ _) (sq_nonneg _)

lemma off_le (i j s) :
    off i y B j s ≤ high i s * high i (partner i s) *
      energy i y B (triple i s (endpoint i j)) := by
  refine (le_abs_self _).trans ?_
  simp only [off,abs_mul]
  have h := mul_le_mul (D_bound hy i B s) (D_bound hy i B (partner i s)) (abs_nonneg _)
    (mul_nonneg (high_nn _ _) (abs_nonneg _))
  refine (mul_le_mul_of_nonneg_left h (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (three_bound hy hb i s j)
    (mul_nonneg (high_nn _ _) (high_nn _ _)))

theorem second_estimate (i) :
    (𝔼 d, vector i y B d ^ 2) ≤ ∑ j, ∑ s,
      (high i s ^ 2 * energy i y B (join s (endpoint i j)) +
      high i s * high i (partner i s) * energy i y B (triple i s (endpoint i j))) := by
  rw [vector_mean]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    add_le_add (diag_le hy hb _ _ _) (off_le hy hb _ _ _)

end Prism.Strata.Walsh
