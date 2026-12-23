module

public import Lemmata.TspBounds.TspKit.DirectedForm

@[expose] public section

namespace Lemmata.TspBounds

/-! Rounding a form costs at most four units. Products retain the
linear part of both factors and enclose all quadratic terms. -/
noncomputable section
namespace TspKit.Directed.Form
set_option maxHeartbeats 1000000
variable {f g : Form} {z w r s : ℝ} {p : Point}

lemma shrink_error (f : Form) (p : Point) {d : ℤ} (hd : 0 < d) :
    |f.near p / d - (f.shrink d).near p| ≤ 3 := by
  have hc := floor_error f.c hd
  have hu := mul_le_mul (floor_error f.x hd) p.hu (abs_nonneg _) zero_le_one
  have hv := mul_le_mul (floor_error f.y hd) p.hv (abs_nonneg _) zero_le_one
  rw [← abs_mul,one_mul] at hu hv
  have hh := (abs_add_le ..).trans (add_le_add hc ((abs_add_le ..).trans (add_le_add hu hv)))
  unfold near lin shrink
  convert hh using 2 <;> ring

lemma Close.shrink (h : f.Close p z) {d : ℤ} (hd : 0 < d) :
    (f.shrink d).Close p (z/d) := by
  have hp := Int.cast_pos (R := ℝ) |>.mpr hd
  have hh := div_le_div_of_nonneg_right h hp.le
  rw [← abs_of_pos hp,← abs_div,sub_div,abs_of_pos hp] at hh
  refine (abs_sub_le (z/d) (f.near p/d) _).trans ((add_le_add hh (shrink_error f p hd)).trans ?_)
  simp only [Form.shrink,Int.cast_add,Int.cast_ofNat]
  linarith only [(abs_le.mp (floor_error f.e hd)).2]

lemma Fits.times (h : f.Fits p r) (n b : ℤ) (hb : 0 < b) :
    (f.times n b).Fits p (n*r/b) := by
  rw [Fits,mul_div_assoc',mul_left_comm]
  exact (Close.stretch h n).shrink hb

lemma Close.prod (h : f.Close p z) (k : g.Close p w) : (f.prod g).Close p (z*w) := by
  have hc := mul_le_mul_of_nonneg_left k (abs_nonneg (f.c:ℝ))
  have hd := mul_le_mul_of_nonneg_left h (abs_nonneg (g.c:ℝ))
  have he := mul_le_mul h.radius k.radius (abs_nonneg _) h.radius_nn
  rw [← abs_mul] at hc hd he
  have hh := (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hc hd)) he)
  simp only [Close,Form.prod,near,lin,Int.cast_mul,Int.cast_add,Int.cast_abs] at hh ⊢
  convert hh using 2
  ring

lemma Fits.mul (h : f.Fits p r) (k : g.Fits p s) : (f*g).Fits p (r*s) := by
  have hh := (Close.prod h k).shrink Qpos'
  rw [show (Q:ℝ)*r*(Q*s)/Q = Q*(r*s) by have := Qpos;field_simp] at hh
  exact hh

lemma span_ok (p : Point) (n : ℤ) (hl : 0 ≤ r) (hu : Q*r ≤ n) :
    (span n).Fits p r := by
  have hh := (Int.cast_le (R := ℝ)).mpr (show n ≤ n/2 * 2 + 1 by omega)
  have he := (Int.cast_le (R := ℝ)).mpr (Int.ediv_mul_le n (by decide : (2:ℤ) ≠ 0))
  push_cast only [Int.cast_mul,Int.cast_ofNat,Int.cast_add,Int.cast_one] at hh he
  simp only [Fits,Close,near,lin,span,wide,Int.cast_add,Int.cast_one,Int.cast_zero,zero_mul,add_zero]
  rw [abs_le]
  constructor <;> linarith only [mul_nonneg Qpos.le hl,hu,hh,he]

lemma Fits.positive (h : f.Fits p r) : f.positive.Fits p (max r 0) := by
  obtain ⟨hl,hu⟩ := Close.bounds h
  unfold Form.positive
  split
  next he =>
    rw [max_eq_left (nonneg_of_mul_nonneg_right ((Int.cast_nonneg he).trans hl) Qpos)]
    exact h
  split
  next he =>
    have hh := hu.trans ((Int.cast_nonpos (R := ℝ)).mpr he)
    rw [max_eq_right (nonpos_of_mul_nonpos_right hh Qpos)]
    exact zero_ok p
  next he =>
    apply span_ok p _ (le_max_right _ _)
    rcases le_total r 0 with hz|hz
    · rw [max_eq_right hz,mul_zero]
      exact Int.cast_nonneg (le_of_not_ge he)
    rwa [max_eq_left hz]

lemma Fits.magnitude (h : f.Fits p r) : f.magnitude.Fits p |r| := by
  obtain ⟨hl,hu⟩ := Close.bounds h
  unfold Form.magnitude
  split
  next he =>
    rw [abs_of_nonneg (nonneg_of_mul_nonneg_right ((Int.cast_nonneg he).trans hl) Qpos)]
    exact h
  split
  next he =>
    have hh := hu.trans ((Int.cast_nonpos (R := ℝ)).mpr he)
    rw [abs_of_nonpos (nonpos_of_mul_nonpos_right hh Qpos)]
    exact h.neg
  apply span_ok p _ (abs_nonneg _)
  rw [Int.cast_add,Int.cast_abs,← abs_of_pos Qpos,← abs_mul]
  exact sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans (Close.radius h))

end TspKit.Directed.Form
