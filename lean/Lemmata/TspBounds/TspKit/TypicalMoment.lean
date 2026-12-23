module

public import Lemmata.TspBounds.TspKit.TypicalClean

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! On a connected check graph every proper nonempty product of
predicted row signs has zero mean. Expanding the moment therefore
leaves at most two terms. -/
noncomputable section
namespace Typical
open Real Finset TspCount TspKit
open scoped BigOperators
open FixedHost.Rank (Cube chi sign chi_empty UniformTo)
open Weave (Color Name)
variable {k n d t K : ℕ} {w : Wiring k n}

lemma Regular.vanish (r : Regular w d t K) {S : Finset (Row k n)}
    (hs : S ≠ ∅) (hu : S ≠ univ) :
    (𝔼 y, chi S (affine w y)) = 0 := by
  have he : ∑ y, chi S (affine w y) = 0 := by
    by_contra hb
    have hh := TspWeighted.only_constant (affine_shift w) (affine_shift w) ∅ S
      (by simpa only [chi_empty,one_mul] using hb)
    have hz : boundary w S = ∅ := by
      apply distinguish
      intro y
      rw [← on_boundary,← hh,chi_empty,chi_empty]
    exact hu ((r.linked hz).resolve_left hs)
  rw [Fintype.expect_eq_sum_div_card,he,zero_div]

lemma exp_sign (a : Bool) (x : ℝ) :
    exp (spin a*x) = FixedHost.Rank.sign a * sinh x + cosh x := by
  cases a <;> simp only [spin,FixedHost.Rank.sign,cosh_eq,sinh_eq,Bool.false_eq_true,
    ite_true,ite_false,neg_one_mul,one_mul] <;> ring

lemma sinh_limit (x : ℝ) : |sinh x| ≤ cosh x := by
  rw [abs_le,cosh_eq,sinh_eq]
  constructor <;> linarith [exp_pos x,exp_pos (-x)]

def momentTerm (w : Wiring k n) (X : Row k n → ℝ) (S : Finset (Row k n)) :=
  (𝔼 y, chi S (affine w y)) * (∏ i ∈ S, sinh (X i)) * ∏ i ∈ univ \ S, cosh (X i)

lemma moment_expansion (w : Wiring k n) (X : Row k n → ℝ) :
    (𝔼 y, exp (∑ i, spin (affine w y i)*X i)) =
    ∑ S ∈ (univ : Finset (Row k n)).powerset, momentTerm w X S := by
  simp only [Real.exp_sum,exp_sign,prod_add,prod_mul_distrib,expect_sum_comm,
    ← expect_mul,chi,momentTerm]

lemma Regular.moment (r : Regular w d t K) (X : Row k n → ℝ) :
    (𝔼 y, exp (∑ i, spin (affine w y i)*X i)) ≤
    2 * ∏ i, cosh (X i) := by
  let Z := ∏ i, cosh (X i)
  have hz : 0 ≤ Z := prod_nonneg fun _ _ => (cosh_pos _).le
  have he (S : Finset (Row k n)) : momentTerm w X S ≤
      (if S = ∅ then Z else 0) + (if S = univ then Z else 0) := by
    unfold momentTerm
    by_cases h : S = ∅
    · subst S
      simp only [chi_empty,Fintype.expect_const,prod_empty,sdiff_empty,one_mul,ite_true]
      exact le_add_of_nonneg_right (by split; exact hz; exact le_rfl)
    rw [ite_eq_right h,zero_add]
    by_cases hu : S = univ
    · subst S
      simp only [total_affine,Fintype.expect_const,one_mul,Finset.sdiff_self,prod_empty,mul_one,ite_true]
      refine le_trans (le_abs_self _) ?_
      rw [abs_prod]
      exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => sinh_limit _)
    rw [r.vanish h hu,zero_mul,zero_mul,ite_eq_right hu]
  rw [moment_expansion]
  refine le_trans (sum_le_sum (fun S _ => he S)) ?_
  simp [Z,sum_add_distrib,two_mul]

end Typical
