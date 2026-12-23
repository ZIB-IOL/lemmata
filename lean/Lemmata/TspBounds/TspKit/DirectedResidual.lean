module

public import Lemmata.TspBounds.TspKit.DirectedProduct

@[expose] public section

namespace Lemmata.TspBounds

/-! Division and logarithms use the same second order remainder
bound on a positive interval. -/
noncomputable section
namespace TspKit.Directed.Form
open Real
set_option maxHeartbeats 1300000
variable {f g : Form} {z r s : ℝ} {p : Point}

lemma Close.squared (h : f.Close p z) (hl : 0 < f.lo) :
    (f.lo:ℝ)*(z-f.c)^2/z ≤ (f.R:ℝ)*f.R := by
  have hp := (Int.cast_pos (R := ℝ)).mpr hl
  have hh := mul_self_le_mul_self (abs_nonneg _) h.radius
  rw [← sq, sq_abs] at hh
  rw [div_le_iff₀ (h.pos hl),mul_comm]
  exact mul_le_mul hh h.bounds.1 hp.le (mul_self_nonneg _)

lemma Close.linear (h : f.Close p z) (hl : 0 < f.lo) :
    |(z-f.near p)*f.lo| ≤ (f.e:ℝ)*f.lo := by
  have hp := (Int.cast_pos (R := ℝ)).mpr hl
  rw [abs_mul,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_right h hp.le

lemma Close.reciprocal (h : f.Close p z) (hl : 0 < f.lo) :
    f.recNumer.Close p (Q*Q*((f.c:ℝ)*f.c*f.lo)/z) := by
  have hp := (Int.cast_pos (R := ℝ)).mpr hl
  have hz := h.pos hl
  have hh := h.squared hl
  have hn : 0 ≤ (f.lo:ℝ)*(z-f.c)^2/z := by positivity
  have hb := (abs_sub ..).trans (add_le_add (show |(f.lo:ℝ)*(z-f.c)^2/z| ≤ (f.R:ℝ)*f.R by
    rwa [abs_of_nonneg hn]) (h.linear hl))
  have he := mul_le_mul_of_nonneg_left hb (mul_self_nonneg (Q:ℝ))
  rw [← abs_of_nonneg (mul_self_nonneg (Q:ℝ)),← abs_mul] at he
  simp only [Close,recNumer,near,lin,Int.cast_mul,Int.cast_add,Int.cast_neg] at he ⊢
  convert he using 2
  · field_simp
    ring
  · rw [abs_of_nonneg (mul_self_nonneg (Q:ℝ))]
  exact add_comm ..

lemma Fits.inv (h : f.Fits p r) (hl : 0 < f.lo) : f.inv.Fits p r⁻¹ := by
  have ht := Close.center_pos h hl
  have hf := (Int.cast_pos (R := ℝ)).mp ht
  have hu := (Int.cast_pos (R := ℝ)).mpr hl
  have hr := h.pos hl
  have he := (Close.reciprocal h hl).shrink (show 0 < f.c*f.c*f.lo by positivity)
  rw [Int.cast_mul,Int.cast_mul] at he
  have := Qpos
  rw [show (Q:ℝ)*Q*((f.c:ℝ)*f.c*f.lo)/(Q*r)/(f.c*f.c*(f.lo:ℝ)) = Q*r⁻¹ by field_simp] at he
  exact he

lemma Fits.div (h : f.Fits p r) (k : g.Fits p s) (hl : 0 < g.lo) :
    (f/g).Fits p (r/s) := by
  rw [div_eq_mul_inv]
  exact h.mul (k.inv hl)

lemma log_remainder {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |b*(log a - log b) - (a-b)| ≤ (a-b)^2/a := by
  have hu := Real.log_le_sub_one_of_pos (div_pos ha hb)
  have hl := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div ha.ne' hb.ne',le_sub_iff_add_le,le_div_iff₀ hb] at hu
  rw [Real.log_div hb.ne' ha.ne',le_sub_iff_add_le,le_div_iff₀ ha] at hl
  rw [abs_of_nonpos (show b*(log a - log b) - (a-b) ≤ 0 by linarith only [hu]),
    le_div_iff₀ ha]
  linear_combination b * hl

lemma Close.logResidual (h : f.Close p z) (hl : 0 < f.lo) :
    f.logNumer.Close p ((Q:ℝ)*(f.c*f.lo)*(log z - log f.c)) := by
  have hp := (Int.cast_pos (R := ℝ)).mpr hl
  have hh := mul_le_mul_of_nonneg_left (log_remainder (h.pos hl) (h.center_pos hl)) hp.le
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,← mul_div_assoc] at hh
  have hb := (abs_add_le ..).trans (add_le_add (h.linear hl) (hh.trans (h.squared hl)))
  have he := mul_le_mul_of_nonneg_left hb Qpos.le
  rw [← abs_of_pos Qpos,← abs_mul,abs_of_pos Qpos] at he
  simp only [Close,logNumer,near,lin,Int.cast_mul,Int.cast_add,Int.cast_zero] at he ⊢
  convert he using 2
  ring

end TspKit.Directed.Form
