module

public import Lemmata.FWSharpRates.Anisotropic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

namespace Lemmata.FWSharpRates
open Set Lemmata.FWCurvatureLB

/-- The dimensionless two-step difference when r=F(y)/y. -/
noncomputable def neutralRatioDrift (q c r : ℝ) :=
  (r+c)*r^(1-q) - c*r - 1

private theorem ratio_derivative {q c r : ℝ} (hr : 0 < r) :
    HasDerivAt (neutralRatioDrift q c)
      (r^(1-q)+(r+c)*((1-q)*r^(1-q-1))-c) r := by
  have h := ((((hasDerivAt_id r).add_const c).mul
    (Real.hasDerivAt_rpow_const (x := r) (p := 1-q) (Or.inl hr.ne'))).sub
    ((hasDerivAt_id r).const_mul c)).sub_const 1
  convert h using 1
  · rfl
  · simp

/-- Strict Bernoulli gives the sign of the exact drift on each side of
r=1. No Taylor remainder or asymptotic differentiation is used. -/
theorem neutral_ratio_drift_sides {q c r : ℝ} (hq : 1 < q) (hc : 0 < c)
    (hrel : c*q=2-q) (hr : 0 < r) :
    (r < 1 → 0 < neutralRatioDrift q c r) ∧ (1 < r → neutralRatioDrift q c r < 0) := by
  let J := neutralRatioDrift q c
  have hz : J 1 = 0 := by dsimp [J,neutralRatioDrift]; simp
  have neg (x : ℝ) (hx : 0 < x) (hne : x ≠ 1) : deriv J x < 0 := by
    have h1 : x^q*x^(1-q) = x := by rw [← Real.rpow_add hx]; ring_nf; simp
    have h0 : x^q*x^(1-q-1) = 1 := by rw [← Real.rpow_add hx]; ring_nf; simp
    have hb := one_add_mul_self_lt_rpow_one_add (s := x-1) (by linarith)
      (sub_ne_zero.mpr hne) hq
    rw [show 1+(x-1) = x by ring] at hb
    have hcalc : x^q * deriv J x = c*(1+q*(x-1)-x^q) := by
      rw [(ratio_derivative (q := q) (c := c) hx).deriv]
      linear_combination h1 + (x+c)*(1-q)*h0 - x*hrel
    have hneg : c*(1+q*(x-1)-x^q) < 0 := mul_neg_of_pos_of_neg hc (sub_neg.mpr hb)
    by_contra! bad
    linarith only [mul_nonneg (Real.rpow_nonneg hx.le q) bad,hcalc,hneg]
  have decrease (a b : ℝ) (ha : 0 < a) (hab : a < b)
      (hout : ∀ x ∈ Ioo a b, x ≠ 1) : J b < J a := by
    apply strictAntiOn_of_deriv_neg (convex_Icc a b) (fun x hx =>
      (ratio_derivative (q := q) (c := c) (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => ?_) (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
    rw [interior_Icc] at hx
    exact neg x (ha.trans hx.1) (hout _ hx)
  constructor
  · intro h
    simpa only [hz] using decrease r 1 hr h (fun x hx => hx.2.ne)
  · intro h
    simpa only [hz] using decrease 1 r zero_lt_one h (fun x hx => hx.1.ne')

/-- The neutral limiting transverse map strictly moves lower points down
and upper points up after two steps, wherever the first image is positive. -/
theorem neutral_transverse_sides {p β y : ℝ} (hp : 2 ≤ p) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hneutral : 1-2*conj p+β = -1) (hy : 0 < y) (hFy : 0 < transverseMap p β y) :
    (y < transverseFixed p β → transverseMap p β (transverseMap p β y) < y) ∧
    (transverseFixed p β < y → y < transverseMap p β (transverseMap p β y)) := by
  let q := conj p
  let c := 1-β+β/p
  let F := transverseMap p β
  let C := transverseFixed p β
  let r := F y/y
  have hp0 : 0 < p := by linarith
  have hq : 1 < q := conj_gt_one (by linarith)
  have hc : 0 < c := by dsimp [c]; linarith only [hβ1,div_pos hβ hp0]
  have hrel : c*q = 2-q := by
    have hn : β = 2*q-2 := by dsimp only [q]; linarith
    have hqp : q*p = p+q := by
      dsimp [q,conj]
      have hd : p-1 ≠ 0 := by linarith
      field_simp
      ring
    have hcq : q/p = q-1 := (div_eq_iff hp0.ne').mpr (by nlinarith only [hqp])
    dsimp only [c]
    linear_combination β*hcq - hn
  have hr : 0 < r := div_pos hFy hy
  have hrid : r*y = F y := div_mul_cancel₀ _ hy.ne'
  have Fform x : F x = β*x^(1-q)-c*x := rfl
  have hpow : β*y^(1-q) = (r+c)*y := by rw [Fform] at hrid; linarith
  have hcomp : F (F y)-y = y*neutralRatioDrift q c r := by
    rw [Fform, ← hrid, Real.mul_rpow hr.le hy.le]
    dsimp only [neutralRatioDrift]
    linear_combination r^(1-q)*hpow
  obtain ⟨hC,hfixed,_⟩ := transverse_fixed_deriv hp hβ hβ1
  have strict (u v : ℝ) (hu : 0 < u) (hv : u < v) : F v < F u := by
    have h := Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (show 1-q ≤ 0 by linarith)
      hu (hu.trans hv) hv.le
    rw [Fform,Fform]
    linarith only [mul_le_mul_of_nonneg_left h hβ.le,mul_lt_mul_of_pos_left hv hc]
  have hfix : F C = C := hfixed
  obtain ⟨small,big⟩ := neutral_ratio_drift_sides hq hc hrel hr
  constructor
  · intro h
    have h1 := strict y C hy h
    rw [hfix] at h1
    have hrbig : 1 < r := (lt_div_iff₀ hy).mpr (by linarith)
    exact sub_neg.mp (hcomp.trans_lt (mul_neg_of_pos_of_neg hy (big hrbig)))
  · intro h
    have h1 := strict C y hC h
    rw [hfix] at h1
    have hrsmall : r < 1 := (div_lt_one hy).mpr (by linarith)
    exact sub_pos.mp ((mul_pos hy (small hrsmall)).trans_le hcomp.ge)

/-- Absolute outward drift, in the form used by neutral two-step tracking. -/
theorem neutral_transverse_outward {p β y : ℝ} (hp : 2 ≤ p) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hneutral : 1-2*conj p+β = -1) (hy : 0 < y) (hFy : 0 < transverseMap p β y)
    (hne : y ≠ transverseFixed p β) :
    |y-transverseFixed p β| < |transverseMap p β (transverseMap p β y)-transverseFixed p β| := by
  obtain ⟨lo,hi⟩ := neutral_transverse_sides hp hβ hβ1 hneutral hy hFy
  rcases lt_or_gt_of_ne hne with h|h
  · rw [abs_of_neg (sub_neg.mpr h), abs_of_neg (sub_neg.mpr ((lo h).trans h))]
    linarith only [lo h]
  · rw [abs_of_pos (sub_pos.mpr h), abs_of_pos (sub_pos.mpr (h.trans (hi h)))]
    linarith only [hi h]

end Lemmata.FWSharpRates
