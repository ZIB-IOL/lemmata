module

public import Lemmata.TspBounds.TspKit.SplitFactor
public import Lemmata.TspBounds.TspKit.RowAverage

@[expose] public section

namespace Lemmata.TspBounds

/-! Independent letters with different weights, followed by a uniform
shuffle, are bounded by the product of their common averaged weight
times one histogram factor. Zero columns require no positivity perturbation. -/
noncomputable section
namespace TspKit.Histogram
open Finset TspCount Real
open scoped BigOperators
set_option maxHeartbeats 1300000
variable {I A : Type} [Fintype I] [Nonempty I] {K : I → A → ℝ}

def column (K : I → A → ℝ) (a : A) := 𝔼 i, K i a
def normalize (K : I → A → ℝ) (i : I) (a : A) := K i a / column K a
def sequence (K : I → A → ℝ) (z : I → A) := ∏ i, K i (z i)
def shuffled (K : I → A → ℝ) (σ : Equiv.Perm I) (z : I → A) := ∏ i, K (σ i) (z i)

omit [Nonempty I] in
lemma unit_product {u : I → ℝ} (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i ≤ Fintype.card I) :
    ∏ i, u i ≤ 1 := by
  have he (i) : u i ≤ exp (u i-1) := by simpa using add_one_le_exp (u i-1)
  refine (prod_le_prod₀ (s := univ) (fun i _ => hu i) (fun i _ => he i)).trans ?_
  rw [← exp_sum,exp_le_one_iff,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
  exact sub_nonpos.mpr hs

variable (hn : ∀ i a, 0 ≤ K i a)
include hn

omit [Nonempty I] in
lemma column_nn (a) : 0 ≤ column K a := expect_nonneg fun _ _ => hn _ _
omit [Nonempty I] in
lemma normalize_nn (i a) : 0 ≤ normalize K i a := div_nonneg (hn i a) (column_nn hn _)
omit [Nonempty I] in
lemma shuffled_nn (σ z) : 0 ≤ shuffled K σ z := prod_nonneg fun _ _ => hn _ _

lemma restore (i a) : normalize K i a * column K a = K i a := by
  rcases (column_nn hn a).eq_or_lt with he|he
  · have hh : K i a ≤ ∑ j, K j a := single_le_sum (f := fun j => K j a)
      (fun j _ => hn j a) (mem_univ i)
    have ht : ∑ j, K j a = 0 := by
      rw [column,Fintype.expect_eq_sum_div_card] at he
      exact (div_eq_zero_iff.mp he.symm).resolve_right (by positivity)
    rw [← he,mul_zero]
    exact le_antisymm (hn i a) (hh.trans_eq ht)
  exact div_mul_cancel₀ _ he.ne'

lemma normalized_sum (a) : ∑ i, normalize K i a ≤ Fintype.card I := by
  rcases (column_nn hn a).eq_or_lt with he|he
  · simp [normalize,← he]
  simp only [normalize,← sum_div]
  rw [div_le_iff₀ he,column,Fintype.expect_eq_sum_div_card,mul_div_cancel₀ _ (by positivity)]

lemma normalized_iid [DecidableEq I] (z : I → A) :
    (𝔼 u : I → I, sequence (normalize K) (z ∘ u)) ≤ 1 := by
  rw [show (𝔼 u : I → I, sequence (normalize K) (z ∘ u)) =
    ∏ i, 𝔼 j, normalize K i (z j) from mean_prod (fun i j => normalize K i (z j))]
  refine unit_product (fun _ => expect_nonneg fun _ _ => normalize_nn hn _ _) ?_
  rw [← expect_sum_comm]
  exact (expect_le_expect (fun j _ => normalized_sum hn (z j))).trans_eq (Fintype.expect_const _)

theorem random_word [DecidableEq I] [DecidableEq A] [Fintype A] (z : I → A) :
    (𝔼 σ : Equiv.Perm I, shuffled K σ z) ≤
      ((Fintype.card I:ℝ)+1)^Fintype.card A * power (column K) z := by
  have he := replacement (I := I) rfl (sequence (normalize K))
    (fun u => prod_nonneg fun _ _ => normalize_nn hn _ _) z
  have hi := he.trans (mul_le_of_le_one_right (by positivity) (normalized_iid hn z))
  have hr (σ : Equiv.Perm I) :
      shuffled K σ z = sequence (normalize K) (z ∘ σ.symm) * power (column K) z := by
    unfold sequence shuffled power
    rw [← Equiv.prod_comp σ (fun i => normalize K i ((z ∘ σ.symm) i)),← prod_mul_distrib]
    simp only [Function.comp_apply,Equiv.symm_apply_apply,restore hn]
  rw [Fintype.expect_equiv (Equiv.symmEquiv I I) _
    (fun σ => sequence (normalize K) (z ∘ σ) * power (column K) z) hr,← expect_mul]
  exact mul_le_mul_of_nonneg_right hi (power_nn (column_nn hn) _)

end TspKit.Histogram
