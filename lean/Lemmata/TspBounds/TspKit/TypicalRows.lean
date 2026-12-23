module

public import Lemmata.TspBounds.TspKit.TypicalBoard

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! A nonnegative product over the check rows with the histogram
correction. The constant exponential factor is separated from
the product of the list levies. -/
noncomputable section
namespace Typical
open Real Finset TspCount
open scoped BigOperators
open FixedHost.Rank (Cube)
open Weave (Color Name name_card)
variable {k n : ℕ}

def productRows (v : Slot k n → Glyph k) : ℝ :=
  ∏ j : Row k n, rowPay fun i => v (j,i)
def correction (k n : ℕ) := (12*(k:ℝ)*n+1)^((4*k+1)^2*4)
def quota : ℝ := exp (lam^3)/2
def rate (k n : ℕ) := correction k n * quota^(4*k*n)
def rows (w : Wiring k n) (r : Inputs k n) (p : Longs k n) :=
  productRows (paint r p ∘ w)

lemma quota_pos : 0 < quota := by unfold quota; positivity
lemma correction_pos (k n : ℕ) : 0 < correction k n := by unfold correction; positivity
lemma rate_pos (k n : ℕ) : 0 < rate k n :=
  mul_pos (correction_pos _ _) (pow_pos quota_pos _)
lemma productRows_nn (v : Slot k n → Glyph k) : 0 ≤ productRows v :=
  prod_nonneg fun _ _ => rowPay_nn _

lemma independent (r : Inputs k n) (p : Longs k n) :
    (𝔼 x : Slot k n → Contact k n, productRows (paint r p ∘ x)) = trial r p^(4*k*n) := by
  let f (z : Color → Contact k n) := rowPay (paint r p ∘ z)
  have he := mean_prod (fun (_ : Row k n) => f)
  rw [prod_const,card_univ,Fintype.card_fin] at he
  refine Eq.trans ?_ he
  exact Fintype.expect_equiv (Equiv.curry _ _ _) _ _ fun _ => rfl

lemma tax_power [NeZero n] (r : Inputs k n) (p : Longs k n) :
    (exp (tax r p)/2)^(4*k*n) =
    quota^(4*k*n) * ∏ i, exp (2*(k:ℝ)*levy (r i) (p i)) := by
  rw [quota,div_pow,div_pow,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_sum,
    div_mul_eq_mul_div,← Real.exp_add]
  congr 2
  rw [tax,Fintype.expect_eq_sum_div_card,name_card,← mul_sum]
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  push_cast
  field_simp
  ring

lemma rows_up [NeZero k] [NeZero n] (r : Inputs k n) (p : Longs k n) :
    (𝔼 w, rows w r p) ≤ rate k n * ∏ i, exp (2*(k:ℝ)*levy (r i) (p i)) := by
  have hh := TspKit.Histogram.replacement ((slot_card k n).trans (contact_card k n).symm)
    productRows productRows_nn (paint r p)
  rw [independent,slot_card,glyph_card] at hh
  push_cast at hh
  refine le_trans hh ?_
  rw [rate,mul_assoc (correction k n),← tax_power]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (expect_nonneg fun _ _ => rowPay_nn _)
    (trial_up (Nat.pos_of_ne_zero (NeZero.ne k)) r p) _) (correction_pos _ _).le

end Typical
