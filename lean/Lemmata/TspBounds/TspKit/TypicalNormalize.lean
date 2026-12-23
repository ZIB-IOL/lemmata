module

public import Lemmata.TspBounds.TspKit.TypicalForms
public import Lemmata.TspBounds.TspKit.TypicalCells

@[expose] public section

namespace Lemmata.TspBounds

/-! Normalizing two positive vectors in the two matching pools,
including the reciprocal rescaling that cancels on matching weights. -/
noncomputable section
namespace Typical
open Real
variable {a b d e U V h s c j : ℝ}

def cost (t h U V a b d e c₀ c₁ : ℝ) :=
  fee t * fork (a*c₀) (b*c₀) (d*c₁) (e*c₁) *
  (exp h * duo t U V (a/c₀) (b/c₀) (d/c₁) (e/c₁))^2

lemma normalized (t : ℝ) (p : Pair h U V)
    (hu : 0 ≤ U) (hv : 0 ≤ V)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hab : a^2+b^2=2) (hde : d^2+e^2=2)
    (hs : 0 ≤ s) (hc : 0 < c) (hw : j^2*(1+s^2)=1)
    (hwit : Certified s c t) :
    cost t h U V (j*a) (j*b) (j*s*d) (j*s*e) 1 c ≤ top := by
  have hp := fork_bound hab hde (c*s)
  have hy := div_nonneg hs hc.le
  have hq := duo_bound p hab hde t hy
  have hd' : 0 ≤ exp h * duo t U V a b (d*(s/c)) (e*(s/c)) := by
    unfold duo
    have := low_pos t
    have := high_pos t
    positivity
  have H := (mul_le_mul (mul_le_mul_of_nonneg_left hp (fee_pos t).le)
    (pow_le_pow_left₀ hd' hq 2) (sq_nonneg _) (mul_nonneg (fee_pos t).le (pole_pos _).le)).trans hwit
  refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left H
    (by positivity : 0 ≤ j^8)) (le_of_eq ?_))
  · unfold cost fork duo
    ring
  · have hh := congrArg (fun x : ℝ => x^4) hw
    linear_combination top * hh

lemma ratio {a b d e : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (he : 0 < e)
    (hab : a^2+d^2=1) (hbe : b^2+e^2=1) (hm : d^2+e^2 ≤ a^2+b^2) :
    ∃ j s : ℝ, 0 < j ∧ 0 < s ∧ s ≤ 1 ∧ j^2*(1+s^2)=1 ∧
      (a/j)^2+(b/j)^2=2 ∧ (d/(j*s))^2+(e/(j*s))^2=2 := by
  let j := √((a^2+b^2)/2)
  let r := √((d^2+e^2)/2)
  have hj : 0 < j := by unfold j; positivity
  have hr : 0 < r := by unfold r; positivity
  have hj' : j^2 = (a^2+b^2)/2 := sq_sqrt (by positivity)
  have hr' : r^2 = (d^2+e^2)/2 := sq_sqrt (by positivity)
  refine ⟨j,r/j,hj,div_pos hr hj,(div_le_one hj).mpr (by nlinarith),?_,?_,?_⟩
  · rw [mul_add,mul_one,div_pow,mul_div_cancel₀ _ (by positivity)]
    linarith
  · rw [div_pow,div_pow,← add_div,div_eq_iff (by positivity)]
    linarith
  rw [mul_div_cancel₀ _ hj.ne',div_pow,div_pow,← add_div,div_eq_iff (by positivity)]
  linarith

end Typical
