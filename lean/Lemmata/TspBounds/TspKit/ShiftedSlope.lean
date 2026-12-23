module

public import Lemmata.TspBounds.TspKit.LogLaw

@[expose] public section

namespace Lemmata.TspBounds

/-! Convexity of log P in the logarithmic coordinate log ((1+4t)/5).
This file bounds the slope by polynomial identities on the unit interval. -/
noncomputable section
namespace TspKit.Shifted
open LogChord Real
set_option maxHeartbeats 1300000
variable {a b c D E F x z : ℝ}

def H (x : ℝ) := (1+4*x)/5
def slope (D E F x : ℝ) := (x+1/4)*(E+2*F*x)/poly D E F x

structure Shape (D E F : ℝ) : Prop where
  d : 0 < D
  e : 0 ≤ E
  f : 0 ≤ F
  l : 0 ≤ D*E+D*F/2-E^2/4
  m : E ≤ 8*D
  n : F ≤ 8*D+E

lemma quad_side (ha : 0 < a) (hb : 0 ≤ b) (hu : b ≤ 8*a)
    (h : a ≤ c) (hk : c ≤ 21*a) :
    b^2 + (a-c)^2 ≤ 32*(a*c)+2*(a+c)*b := by
  rcases le_total (3*a) c with ht|ht
  · have hc := ha.trans_le h
    have hh := mul_le_mul_of_nonneg_right (show b ≤ 2*(a+c) by linarith) hb
    nlinarith only [hh,mul_le_mul_of_nonneg_right hk hc.le,
      mul_nonneg ha.le hc.le,mul_le_mul_of_nonneg_left h ha.le]
  have h₀ := mul_le_mul_of_nonneg_left hu hb
  have h₁ := mul_le_mul_of_nonneg_right hu (show 0 ≤ 6*a-2*c by linarith)
  have h₂ := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 49*a-c by linarith)
  linarith only [h₀,h₁,h₂]

lemma of_pair (ha : 0 < a) (hc : 0 < c) (hb : 0 ≤ b)
    (h₁ : b ≤ 8*a) (h₂ : b ≤ 8*c) (h₃ : c ≤ 21*a) (h₄ : a ≤ 21*c) :
    Shape (a*c) ((a+c)*b/2) ((b^2+(a-c)^2)/4) := by
  refine ⟨by positivity,by positivity,by positivity,?_,?_,?_⟩
  · have p := mul_nonneg (mul_nonneg (sq_nonneg a) hb) (sub_nonneg.mpr h₂)
    have q := mul_nonneg (mul_nonneg (sq_nonneg c) hb) (sub_nonneg.mpr h₁)
    have r := mul_nonneg (mul_nonneg ha.le hc.le) (sq_nonneg (a-c))
    linarith only [p,q,r]
  · linarith only [mul_le_mul_of_nonneg_left h₁ hc.le,mul_le_mul_of_nonneg_left h₂ ha.le]
  rcases le_total a c with h|h
  · linarith only [quad_side ha hb h₁ h h₃]
  linarith only [quad_side hc hb h₂ h h₄]

lemma H_pos (hx : 0 ≤ x) : 0 < H x := by unfold H;positivity
lemma Shape.pos (s : Shape D E F) (hx : 0 ≤ x) : 0 < poly D E F x :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg s.d (mul_nonneg s.e hx))
    (mul_nonneg s.f (sq_nonneg _))
lemma Shape.nn (s : Shape D E F) (hx : 0 ≤ x) : 0 ≤ slope D E F x := by
  have he := s.e
  have hf := s.f
  exact div_nonneg (by positivity) (s.pos hx).le

lemma Shape.compare (s : Shape D E F) (hx : 0 ≤ x) (hz : z ≤ 1) (h : x ≤ z) :
    slope D E F x ≤ slope D E F z := by
  have h₁ := hx.trans h
  have hm : 0 ≤ F*(2*D-E/4) := mul_nonneg s.f (by linarith only [s.m])
  have hn : 0 ≤ 2*(F*(2*D-E/4))+F*(E-F/2) := by
    linarith only [mul_le_mul_of_nonneg_left s.n s.f]
  have hp := mul_nonneg hm (show 0 ≤ x+z-2*x*z by
    nlinarith only [mul_le_mul_of_nonneg_left hz hx,mul_le_mul_of_nonneg_left (h.trans hz) h₁])
  have hq := mul_nonneg hn (mul_nonneg hx h₁)
  have hh := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (add_nonneg s.l hp) hq)
  rw [slope,slope,div_le_div_iff₀ (s.pos hx) (s.pos h₁)]
  unfold poly
  linarith only [hh]

end TspKit.Shifted
