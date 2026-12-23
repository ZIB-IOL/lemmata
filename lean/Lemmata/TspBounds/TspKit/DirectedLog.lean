module

public import Lemmata.TspBounds.TspKit.DirectedCubic
public import Lemmata.TspBounds.TspKit.DirectedResidual

@[expose] public section

namespace Lemmata.TspBounds

/-! The level output is an affine upper bound in log coordinates,
including inputs equal to zero. -/
noncomputable section
namespace TspKit.Directed.Form
open Real
set_option maxHeartbeats 1300000
variable {f : Form} {r : ℝ} {p : Point}

lemma logAt_ok (p : Point) {m : ℕ} (hm : 0 < m) :
    (logAt m).Fits p (log ((m:ℝ)/Q)) := by
  simpa only [Fits,Close,near,lin,logAt,wide,Int.cast_zero,zero_mul,add_zero] using log_estimate hm

lemma Fits.lg (h : f.Fits p r) (hl : 0 < f.lo) : f.lg.Fits p (log r) := by
  have hp := Close.center_pos h hl
  have ht := (Int.cast_pos (R := ℝ)).mp hp
  have hu := (Int.cast_pos (R := ℝ)).mpr hl
  have hr := h.pos hl
  have he := (Close.logResidual h hl).shrink (show 0 < f.c*f.lo by positivity)
  have hh := logAt_ok p (show 0 < f.c.toNat by omega)
  have hx : (f.c.toNat:ℝ) = f.c := by
    exact_mod_cast Int.toNat_of_nonneg ht.le
  rw [hx,log_div hp.ne' Qpos.ne'] at hh
  rw [Int.cast_mul,log_mul Qpos.ne' hr.ne'] at he
  have hg := Close.add hh he
  have := Qpos
  rw [show (Q:ℝ)*(log f.c - log Q) + Q*(f.c*f.lo)*(log Q + log r - log f.c)/(f.c*f.lo) =
      Q*log r by field_simp;ring] at hg
  exact hg

lemma up_hi (f : Form) (p : Point) : f.up p ≤ f.hi := by
  simp only [up,near,hi,R,Int.cast_add,Int.cast_abs]
  linarith only [(abs_le.mp (lin_le f p)).2]

lemma up_zero (p : Point) : zero.up p = 0 := by simp [zero,wide,up,near,lin]

lemma level_constant (h : f.Fits p r) (hr : r ≤ 1) :
    let m := (max 1 f.hi).toNat
    r ≤ exp ((wide (min 0 (center m + slack m)) 0).up p / Q) := by
  let m := (max 1 f.hi).toNat
  have hm : 0 < m := by unfold m;omega
  have hl := (abs_le.mp (log_estimate hm)).2
  have hq : (Q:ℝ)*r ≤ m := by
    refine (Close.bounds h).2.trans ?_
    exact_mod_cast (show f.hi ≤ (m:ℤ) by unfold m;omega)
  simp only [wide,up,near,lin,Int.cast_zero,zero_mul,add_zero,Int.cast_min,Int.cast_add]
  change r ≤ exp (min (0:ℝ) (↑(center m)+↑(slack m))/Q)
  rcases le_total 0 ((center m:ℝ)+slack m) with ht|ht
  · simpa only [min_eq_left ht,zero_div,exp_zero] using hr
  rw [min_eq_right ht]
  apply le_trans ((le_div_iff₀ Qpos).mpr (show r*Q ≤ (m:ℝ) by rwa [mul_comm]))
  rw [← log_le_iff_le_exp (by have := Qpos;positivity : 0 < (m:ℝ)/Q),le_div_iff₀ Qpos]
  linarith only [hl]

lemma Fits.level (h : f.Fits p r) (hr : r ≤ 1) :
    r ≤ exp (f.level.up p / Q) := by
  unfold Form.level
  split
  · simpa only [up_zero,zero_div,exp_zero] using hr
  split
  · exact level_constant h hr
  next he =>
    have hn := (Int.cast_nonneg_iff (R := ℝ)).mp (Close.radius_nn h)
    have hl : 0 < f.lo := by unfold lo;omega
    dsimp only
    split
    · simpa only [up_zero,zero_div,exp_zero] using hr
    rw [← log_le_iff_le_exp (h.pos hl),le_div_iff₀ Qpos,mul_comm]
    exact (h.lg hl).below

end TspKit.Directed.Form
