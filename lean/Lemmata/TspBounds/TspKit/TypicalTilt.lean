module

public import Lemmata.TspBounds.TspKit.TypicalChord
public import Lemmata.TspBounds.TspKit.Quartic

@[expose] public section

namespace Lemmata.TspBounds

/-! A two-dimensional estimate for asymmetric switch prices.
The cost of unequal pool magnetizations is paid from the diagonal
terms. No choice of which pool has more negative spins is needed. -/
noncomputable section
namespace Typical
open Real TspKit
variable {U V h y m n z v : ℝ}

lemma diagonal (t : ℝ) : 1 ≤ low t * high t := by
  rw [← exp_zero,← neg_add_cancel t,exp_add]
  exact mul_le_mul (le_add_of_nonneg_right (exp_pos _).le) (le_add_of_nonneg_right (exp_pos _).le)
    (exp_pos _).le (low_pos _).le

lemma off_square {L D : ℝ} (hL : 0 < L) (x : ℝ) :
    D*x ≤ L*x^2/2 + D^2/(2*L) := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*L by positivity)
  rw [mul_add,mul_div_cancel₀ _ (by positivity : 2*L ≠ 0)]
  linear_combination sq_nonneg (L*x-D)

lemma offset (p : Pair h U V) (hm : m^2+n^2=1) (hz : z^2+v^2=1) (t : ℝ) (hy : 0 ≤ y) :
    low t*(m-n)*(m+n) + high t*y^2*(z+v)*(z-v) +
    y*(U*(m-n)*(z-v)+V*(z+v)*(m+n)) ≤
    low t + high t*y^2 + 2*y*((U+V)/2+(U-V)^2/(4*(U+V))) := by
  have pm := p.pos
  have he : (m*z+n*v)^2+(m*v-n*z)^2=1 := by
    linear_combination (z^2+v^2)*hm+hz
  have hh : (-((U+V)/2*m*z))^2 ≤ low t*high t := by
    refine le_trans ?_ (diagonal t)
    have h₁ : ((U+V)/2)^2 ≤ 1 := by nlinarith [p.small]
    rw [neg_sq,mul_pow,mul_pow]
    simpa using mul_le_mul (mul_le_mul h₁ (by nlinarith : m^2 ≤ 1)
      (sq_nonneg _) zero_le_one) (by nlinarith : z^2 ≤ 1) (sq_nonneg _) (by norm_num)
  have hq := quadratic (low_pos _) hh n (y*v)
  have hc := off_square (D := V-U) pm (m*v+n*z)
  have hu : (V-U)^2/(2*(U+V))=2*((U-V)^2/(4*(U+V))) := by field_simp; ring
  rw [hu] at hc
  have hd := sq_nonneg (1-(m*z+n*v))
  linear_combination low t * hm + (high t*y^2)*hz + 2*hq + y*hc +
    (y*(U+V)/2)*hd + (y*(U+V)/2)*he

lemma diag_lower (t y : ℝ) :
    2*y ≤ low t + high t*y^2 := by
  have h := quadratic (low_pos t) (show (-1:ℝ)^2 ≤ low t * high t by simpa using diagonal t) 1 y
  linarith

lemma effective (p : Pair h U V) (t : ℝ) (hy : 0 ≤ y) :
    exp h*(low t + high t*y^2 + 2*y*((U+V)/2+(U-V)^2/(4*(U+V)))) ≤ arc t y := by
  have he : 0 ≤ 1-exp h := by rw [sub_nonneg]; exact Real.exp_le_one_iff.mpr p.nonpos
  unfold arc
  linear_combination 2*y*p.price + (1-exp h)*(diag_lower t y)

end Typical
