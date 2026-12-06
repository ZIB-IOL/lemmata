module

public import Lemmata.FWSharpRates.Anisotropic

@[expose] public section

namespace Lemmata.FWSharpRates
open Lemmata.FWCurvatureLB Set Filter Topology

/-- Positive cutoff at which the pure power's scalar curvature equals the transverse one. -/
noncomputable def matchedCutoff (a : ℝ) := (1/(a-1))^(1/(a-2))

theorem cutoff_matches {a : ℝ} (ha : 2 < a) :
    0 < matchedCutoff a ∧ matchedCutoff a ≤ 1 ∧ (a-1)*(matchedCutoff a)^(a-2) = 1 := by
  have h1 : 0 < a-1 := by linarith
  have h2 : 0 < a-2 := by linarith
  have b : 0 < 1/(a-1) := by positivity
  have b1 : 1/(a-1) ≤ 1 := (div_le_one h1).mpr (by linarith)
  unfold matchedCutoff
  refine ⟨Real.rpow_pos_of_pos b _,?_,?_⟩
  · simpa using Real.rpow_le_rpow b.le b1 (show 0 ≤ 1/(a-2) by positivity)
  · rw [← Real.rpow_mul b.le,one_div_mul_cancel h2.ne',Real.rpow_one]
    field_simp

noncomputable def normalContinuation (a h u : ℝ) :=
  if |u| ≤ h then |u|^a else h^a+a*h^(a-1)*(|u|-h)+(a/2)*(|u|-h)^2

noncomputable def matchedObjective (a h : ℝ) (x : Plane) :=
  normalContinuation a h (1-x 0)+(a/2)*(x 1)^2

theorem inner_curvature_bound {a h t : ℝ} (ha : 2 ≤ a) (ht : 0 ≤ t) (hth : t ≤ h)
    (joinEq : (a-1)*h^(a-2) = 1) : a*(a-1)*t^(a-2) ≤ a := by
  have le := Real.rpow_le_rpow ht hth (by linarith : 0 ≤ a-2)
  have := mul_le_mul_of_nonneg_left le (mul_nonneg (by linarith : 0 ≤ a) (by linarith : 0 ≤ a-1))
  calc _ ≤ a*(a-1)*h^(a-2) := this
       _ = a := by rw [mul_assoc,joinEq,mul_one]

/-- Uniform positive lower comparison on the entire feasible normal interval. -/
theorem continuation_lower {a h u : ℝ} (ha : 2 ≤ a) (hh : 0 < h) (hh2 : h ≤ 2)
    (hu : |u| ≤ 2) : (h/2)^a*|u|^a ≤ normalContinuation a h u := by
  have ap : 0 ≤ a := by linarith
  have c : (h/2)^a ≤ 1 := by
    simpa using Real.rpow_le_rpow (by positivity : 0 ≤ h/2)
      (by linarith : h/2 ≤ 1) ap
  unfold normalContinuation
  split_ifs with inside
  · exact mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) c
  · have prod : h/2*|u| ≤ h := by nlinarith [mul_le_mul_of_nonneg_left hu hh.le]
    have pw := Real.rpow_le_rpow (by positivity : 0 ≤ h/2*|u|) prod ap
    rw [Real.mul_rpow (by positivity) (abs_nonneg _)] at pw
    have t1 : 0 ≤ a*h^(a-1)*(|u|-h) :=
      mul_nonneg (mul_nonneg ap (Real.rpow_nonneg hh.le _)) (by linarith)
    have t2 : 0 ≤ a/2*(|u|-h)^2 := by positivity
    linarith

/-- Along every full FW segment with the indicated normal geometry, the modified objective
is exactly the scalar multiple of the original objective. -/
theorem whole_segment_identity {a h u A g w : ℝ} (ha : 0 < a) (hu : 0 < u) (huh : u ≤ h)
    (hA : A ∈ Icc (0:ℝ) 1) (hg : g ∈ Icc (0:ℝ) 1) :
    let x : Plane := (1-u*(1-g*A)) • e1 0 + w • e2 0
    matchedObjective a h x = (a/2)*anisotropic a x := by
  have fac : 0 ≤ 1-g*A := sub_nonneg.mpr ((mul_le_of_le_one_right hg.1 hA.2).trans hg.2)
  have small : |u*(1-g*A)| ≤ h := by
    rw [abs_of_nonneg (mul_nonneg hu.le fac)]
    exact (mul_le_of_le_one_right hu.le (by linarith [mul_nonneg hg.1 hA.1])).trans huh
  dsimp only
  unfold matchedObjective anisotropic
  rw [pt_apply0,pt_apply1,sub_sub_cancel,normalContinuation,ite_eq_left small]
  field_simp

noncomputable def firstThree (y : ℝ) := y/3+y^((5:ℝ)/2)/9

theorem first_three_coefficients {C : ℝ} (hp : 0 < C) (hc : C^((3:ℝ)/2)=3/4) :
    firstThree C = 5*C/12 ∧ HasDerivAt firstThree (13/24) C ∧
      (1/C)*(5*C/24)+(13/24) = 3/4 := by
  have p5 : C^((5:ℝ)/2) = C^((3:ℝ)/2)*C := by
    rw [← Real.rpow_add_one hp.ne']
    norm_num
  refine ⟨?_,?_,?_⟩
  · simp only [firstThree,p5,hc]
    ring
  · have f := ((hasDerivAt_id C).div_const 3).add
      ((Real.hasDerivAt_rpow_const (x := C) (p := (5:ℝ)/2) (Or.inl hp.ne')).div_const 9)
    convert f using 1
    · rfl
    · rw [show (5:ℝ)/2-1=3/2 by norm_num,hc]
      norm_num
  · field_simp
    ring

/-- The one-step inequality that makes the shrinking neutral tube invariant. -/
theorem moving_tube_step {u U b M y center centerNext nextY : ℝ}
    (hu : u ≤ 1) (inside : |y-center| ≤ b*u)
    (contract : |nextY-center| ≤ (1-u/2)*|y-center|)
    (motion : |center-centerNext| ≤ M*(u-U))
    (buffer : (M+b)*(u-U) ≤ b*u^2/2) : |nextY-centerNext| ≤ b*U := by
  have fac : 0 ≤ 1-u/2 := by linarith
  have step := mul_le_mul_of_nonneg_left inside fac
  have tri := abs_sub_le nextY center centerNext
  nlinarith

end Lemmata.FWSharpRates
