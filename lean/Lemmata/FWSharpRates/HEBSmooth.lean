module

public import Lemmata.FWSharpRates.HEBLink
public import Lemmata.FrankWolfe.Proof.Run
public import Mathlib.Analysis.InnerProductSpace.NormPow

@[expose] public section

namespace Lemmata.FWSharpRates
open Set Lemmata.FrankWolfe Lemmata.FWCurvatureLB

/-- The scalar power on [0,2] obeys the quadratic upper model with
curvature 2(a-1)2^(a-2), including at its stationary endpoint. -/
theorem normal_power_smooth {a u v : ℝ} (ha : 2 ≤ a)
    (hu : u ∈ Icc (0:ℝ) 2) (hv : v ∈ Icc (0:ℝ) 2) :
    (2/a)*v^a ≤ (2/a)*u^a + 2*u^(a-1)*(v-u) + (a-1)*(2:ℝ)^(a-2)*(v-u)^2 := by
  let A := (a-1)*(2:ℝ)^(a-2)
  let Q (s : ℝ) := A*s^2 - (2/a)*s^a
  let g (s : ℝ) := 2*A*s - 2*s^(a-1)
  let H (s : ℝ) := 2*A - 2*(a-1)*s^(a-2)
  have ha0 : 0 < a := by linarith
  have dd (s : ℝ) : HasDerivAt Q (g s) s := by
    have h1 := ((hasDerivAt_pow 2 s).const_mul A).sub
      ((Real.hasDerivAt_rpow_const (x := s) (p := a) (Or.inr (by linarith))).const_mul (2/a))
    convert h1 using 1
    dsimp [g]; field_simp
  have d2 (s : ℝ) : HasDerivAt g (H s) s := by
    have h1 := ((hasDerivAt_id s).const_mul (2*A)).sub
      ((Real.hasDerivAt_rpow_const (x := s) (p := a-1) (Or.inr (by linarith))).const_mul 2)
    convert h1 using 1
    · rfl
    · dsimp [H]; rw [show a-1-1 = a-2 by ring]; ring
  have hc : ConvexOn ℝ (Icc 0 2) Q := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc ..)
        (fun s _ => (dd s).continuousAt.continuousWithinAt)
        (fun s _ => (dd s).hasDerivWithinAt) (fun s _ => (d2 s).hasDerivWithinAt)
    intro s hs
    rw [interior_Icc] at hs
    have h := Real.rpow_le_rpow hs.1.le hs.2.le (show 0 ≤ a-2 by linarith)
    dsimp [H,A]
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ a-1 by linarith)]
  have B := convexOn_add_fderiv_le hc hu (dd u).differentiableAt hv
  rw [fderiv_eq_deriv_mul,(dd u).deriv] at B
  dsimp only [Q,g,A] at B
  nlinarith only [B]

/-- The ambient differentiability holds at the minimizer as well as in the
interior. The derivative formula here has its continuous value at u=0. -/
theorem anisotropic_global_derivative {a : ℝ} (ha : 1 < a) (x : Plane) :
    DifferentiableAt ℝ (anisotropic a) x ∧
    ∀ z : Plane, fderiv ℝ (anisotropic a) x z =
      -(2/a)*(a*|1-x 0|^(a-2)*(1-x 0))*z 0 + 2*x 1*z 1 := by
  let P (i : Fin 2) : Plane →L[ℝ] ℝ := EuclideanSpace.proj i
  have h (i : Fin 2) : HasFDerivAt (fun w : Plane => w i) (P i) x := (P i).hasFDerivAt
  have h0 := (hasFDerivAt_const (1:ℝ) x).sub (h 0)
  have ha0 := (hasDerivAt_abs_rpow (1-x 0) ha).comp_hasFDerivAt x h0
  have hf := (ha0.const_mul (2/a)).add ((h 1).mul (h 1))
  have eqf : anisotropic a = fun w : Plane => (2/a)*|1-w 0|^a+w 1*w 1 := by
    funext w
    change (2/a)*|1-w 0|^a+(w 1)^2 = (2/a)*|1-w 0|^a+w 1*w 1
    ring
  rw [eqf]
  constructor
  · exact hf.differentiableAt
  · intro z
    have df := hf.fderiv
    simp only [Pi.add_def,Pi.mul_def,Pi.sub_def,Function.comp_def] at df
    rw [df]
    simp [P,smul_eq_mul]
    ring

private theorem ball_normal_mem {p : ℝ} (hp : 0 < p) {x : Plane} (hx : x ∈ lpBall p 2) :
    1-x 0 ∈ Icc (0:ℝ) 2 := by
  have hsum : |x 0|^p+|x 1|^p ≤ 1 := by
    simpa only [lpBall,mem_ofPred_eq,Fin.sum_univ_two] using hx
  have hb : |x 0| ≤ 1 := (Real.rpow_le_rpow_iff (abs_nonneg _) zero_le_one hp).mp (by
    rw [Real.one_rpow]; linarith only [hsum,Real.rpow_nonneg (abs_nonneg (x 1)) p])
  obtain ⟨h1,h2⟩ := abs_le.mp hb
  constructor <;> linarith

/-- Exact advertised Euclidean curvature bound on the whole closed planar
ball, with no positive-normal-coordinate hypothesis in the result. -/
theorem anisotropic_smooth_on {p a : ℝ} (hp : 0 < p) (ha : 2 ≤ a) :
    IsSmoothOn (lpBall p 2) (anisotropic a) (max 2 (2*(a-1)*(2:ℝ)^(a-2))) := by
  let L := max 2 (2*(a-1)*(2:ℝ)^(a-2))
  intro x hx y hy
  have ux := ball_normal_mem hp hx
  have uy := ball_normal_mem hp hy
  have B := normal_power_smooth ha ux uy
  have hder : fderiv ℝ (anisotropic a) x (y-x) =
      -2*(1-x 0)^(a-1)*(y 0-x 0) + 2*x 1*(y 1-x 1) := by
    rcases eq_or_lt_of_le ux.1 with h0|hpos
    · have h := (anisotropic_global_derivative (by linarith : 1 < a) x).2 (y-x)
      rw [← h0,Real.zero_rpow (by linarith : a-1 ≠ 0),h,← h0]
      simp
    · rw [anisotropic_fderiv (by linarith : 0 < a) hpos]
      simp; ring
  have hn : ‖y-x‖^2 = (y 0-x 0)^2+(y 1-x 1)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    simp
  rw [hder,hn]
  dsimp only [anisotropic]
  rw [abs_of_nonneg ux.1,abs_of_nonneg uy.1]
  have H1 := mul_le_mul_of_nonneg_right (show 2*(a-1)*(2:ℝ)^(a-2) ≤ L from le_max_right ..)
    (sq_nonneg (y 0-x 0))
  have H2 := mul_le_mul_of_nonneg_right (show 2 ≤ L from le_max_left ..) (sq_nonneg (y 1-x 1))
  dsimp only [L] at H1 H2
  nlinarith only [H1,H2,B]

end Lemmata.FWSharpRates
