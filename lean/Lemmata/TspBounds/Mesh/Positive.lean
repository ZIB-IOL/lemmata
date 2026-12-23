module

public import Lemmata.TspBounds.Mesh.Numbers

@[expose] public section

namespace Lemmata.TspBounds

/-! Small exact positivity certificates for the weighted 2 by 2 operator.
Complete a square in the quartic part for |x| ≤ 1/20. Farther away the
fourth power alone dominates the terms of lower degree. -/
noncomputable section
namespace Mesh

lemma quad_pos {a b c : ℝ} (ha : 0 < a) (h : b^2 < 4*a*c) (x : ℝ) :
    0 < a*x^2+b*x+c := by
  apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ 4*a by positivity)
  nlinarith only [h, sq_nonneg (2*a*x+b)]

lemma four_pos (a b c d e : ℝ)
    (h : 0 < a ∧ b^2 < 4*a*(c-49/10) ∧ d^2 < 4*(49/10)*e) (x : ℝ) :
    0 < a*x^4+b*x^3+c*x^2+d*x+e := by
  obtain ⟨ha,hb,hd⟩ := h
  have hp := quad_pos ha hb x
  have hq := quad_pos (by norm_num : (0:ℝ) < 49/10) hd x
  linear_combination x^2 * hp + hq

lemma tail_lower (e f g h i t x : ℝ)
    (hc : 32.05 ≤ e ∧ -0.4 ≤ f ∧ f ≤ 0 ∧ -1.2 ≤ g ∧ g ≤ 0 ∧
      -0.42 ≤ h ∧ h ≤ 0 ∧ -0.59 ≤ i ∧ i ≤ 0)
    (ht : 0 ≤ t) (hx : |x| ≤ t) :
    32.05 - 0.4*t - 1.2*t^2 - 0.42*t^3 - 0.59*t^4 ≤
      e+f*x+g*x^2+h*x^3+i*x^4 := by
  obtain ⟨he,hf,hf',hg,hg',hh,hh',hi,hi'⟩ := hc
  have hl (j : ℕ) : x^j ≤ t^j :=
    (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx _)
  have he' {a b y u : ℝ} (ha : a ≤ b) (hb : b ≤ 0) (hy : y ≤ u) (hu : 0 ≤ u) :
      a*u ≤ b*y :=
    (mul_le_mul_of_nonneg_right ha hu).trans (mul_le_mul_of_nonpos_left hy hb)
  linarith only [he,he' hf hf' ((le_abs_self _).trans hx) ht,
    he' hg hg' (hl 2) (pow_nonneg ht 2),he' hh hh' (hl 3) (pow_nonneg ht 3),
    he' hi hi' (hl 4) (pow_nonneg ht 4)]

lemma eight_pos (a b c d e f g h i w : ℝ)
    (hl : 0 < a ∧ |b| ≤ 0.0007 ∧ -0.033 ≤ c ∧ |d| ≤ 0.019)
    (hc : 32.05 ≤ e ∧ -0.4 ≤ f ∧ f ≤ 0 ∧ -1.2 ≤ g ∧ g ≤ 0 ∧
      -0.42 ≤ h ∧ h ≤ 0 ∧ -0.59 ≤ i ∧ i ≤ 0)
    (hs : 0 < c-32*(d/64)^2-64*w ∧
      (b-d*w)^2 < 4*(c-32*(d/64)^2-64*w)*(a-32*w^2))
    (x : ℝ) (hx : |x| ≤ 1) :
    0 < a+b*x+c*x^2+d*x^3+e*x^4+f*x^5+g*x^6+h*x^7+i*x^8 := by
  by_cases hy : |x| ≤ 1/20
  · have ht := tail_lower _ _ _ _ _ _ _ hc (by norm_num) hy
    have hu : 32 ≤ e+f*x+g*x^2+h*x^3+i*x^4 := by linarith only [ht]
    have hq := quad_pos hs.1 hs.2 x
    linear_combination hq + 32 * sq_nonneg (x^2+d/64*x+w) + x^4 * hu
  obtain ⟨ha,hb,hc',hd⟩ := hl
  have ht := tail_lower _ _ _ _ _ _ _ hc (by norm_num) hx
  have hu : 28 ≤ e+f*x+g*x^2+h*x^3+i*x^4 := by linarith only [ht]
  have hb' : -(b*x) ≤ 0.014*x^2 := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right hb (abs_nonneg x)).trans ?_
    have hw := mul_le_mul_of_nonneg_right (le_of_not_ge hy) (abs_nonneg x)
    nlinarith only [hw,sq_abs x]
  have hd' : -(d*x^3) ≤ 0.019*x^2 := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul,abs_pow]
    have hw : |x|^3 ≤ x^2 := by
      rw [pow_succ,sq_abs]; exact mul_le_of_le_one_right (sq_nonneg _) hx
    exact mul_le_mul hd hw (by positivity) (by norm_num)
  have hv : (1/20:ℝ)^2 ≤ x^2 := by
    rw [← sq_abs x]; exact pow_le_pow_left₀ (by norm_num) (le_of_not_ge hy) _
  linear_combination ha + hb' + x^2 * hc' + hd' + x^4 * hu +
    28*x^2 * hv + 0.004 * sq_nonneg x

end Mesh
