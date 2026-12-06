module

public import Lemmata.FWSharpRates.HEBRun

@[expose] public section

namespace Lemmata.FWSharpRates
open Lemmata.FWCurvatureLB Filter Topology Set

private theorem rootResidual_slope {a t y A D x z : ℝ} (ha : 1 ≤ a) (ht : 0 < t)
    (hA : 0 < A) (hz : 0 ≤ 1-t*z*A) (hxz : x ≤ z) :
    D^2*(z-x) ≤ rootResidual a t y A D z-rootResidual a t y A D x := by
  have B := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxz ht.le) hA.le
  have P := Real.rpow_le_rpow hz (sub_le_sub_left B 1) (sub_nonneg.mpr ha)
  dsimp [rootResidual]
  nlinarith [mul_le_mul_of_nonneg_left P hA.le]

/-- Quantitative continuity estimate. The perturbed root is bounded by the residual
at the old root, divided by the perturbed transverse curvature. -/
theorem hebRoot_residual_bound {a t y A D k : ℝ} (ha : 1 ≤ a) (ht : 0 < t)
    (hy : 0 < y) (hA : 0 < A) (hD : 0 < D) (hsmall : t*rootTop y A D*A < 1)
    (hk : 0 < 1-t*k*A) :
    |hebRoot a t y A D-k| ≤ |rootResidual a t y A D k|/D^2 := by
  let r := hebRoot a t y A D
  obtain ⟨hr,he⟩ := hebRoot_spec ha ht hy hA hD hsmall
  change rootResidual a t y A D r = 0 at he
  have hr' : 0 ≤ 1-t*r*A := by
    have le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr.2 ht.le) hA.le
    change t*r*A ≤ _ at le
    linarith
  change |r-k| ≤ _
  apply (le_div_iff₀ (sq_pos_of_pos hD)).mpr
  rcases le_total r k with l|l
  · rw [abs_of_nonpos (sub_nonpos.mpr l)]
    have S := rootResidual_slope (y := y) (D := D) ha ht hA hk.le l
    rw [he] at S
    linarith [le_abs_self (rootResidual a t y A D k)]
  · rw [abs_of_nonneg (sub_nonneg.mpr l)]
    have S := rootResidual_slope (y := y) (D := D) ha ht hA hr' l
    rw [he] at S
    linarith [neg_le_abs (rootResidual a t y A D k)]

/-- Joint continuity at every positive-branch point, expressed compositionally. -/
theorem hebRoot_continuousAt {X : Type*} [TopologicalSpace X] {x : X}
    {t y A D : X → ℝ} {a : ℝ} (ha : 1 ≤ a)
    (ct : ContinuousAt t x) (cy : ContinuousAt y x)
    (cA : ContinuousAt A x) (cD : ContinuousAt D x)
    (ht : 0 < t x) (hy : 0 < y x) (hA : 0 < A x) (hD : 0 < D x)
    (hsmall : t x*rootTop (y x) (A x) (D x)*A x < 1) :
    ContinuousAt (fun z => hebRoot a (t z) (y z) (A z) (D z)) x := by
  let k := hebRoot a (t x) (y x) (A x) (D x)
  have top : ContinuousAt (fun z => rootTop (y z) (A z) (D z)) x :=
    ((cy.mul cD).add cA).div (cD.pow 2) (pow_ne_zero _ hD.ne')
  have small := (((ct.mul top).mul cA).tendsto.eventually (gt_mem_nhds hsmall))
  obtain ⟨hr,he⟩ := hebRoot_spec ha ht hy hA hD hsmall
  have base : 0 < 1-t x*k*A x := by
    have B := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr.2 ht.le) hA.le
    change t x*k*A x ≤ _ at B
    linarith
  have arg : ContinuousAt (fun z => 1-t z*k*A z) x :=
    continuousAt_const.sub ((ct.mul continuousAt_const).mul cA)
  have powc := arg.rpow_const (p := a-1) (Or.inl base.ne')
  have rem : ContinuousAt (fun z => rootResidual a (t z) (y z) (A z) (D z) k) x :=
    ((((cD.pow 2).mul continuousAt_const).sub (cy.mul cD)).sub (cA.mul powc))
  have res : Tendsto (fun z => |rootResidual a (t z) (y z) (A z) (D z) k|/(D z)^2)
      (𝓝 x) (𝓝 0) := by
    have T := (rem.abs.div (cD.pow 2) (pow_ne_zero _ hD.ne')).tendsto
    change Tendsto _ _ (𝓝 (|rootResidual a (t x) (y x) (A x) (D x) k|/(D x)^2)) at T
    rw [show rootResidual a (t x) (y x) (A x) (D x) k = 0 from he, abs_zero, zero_div] at T
    exact T.congr' (Eventually.of_forall fun z => by simp only [Pi.div_apply,Pi.pow_apply])
  have dist : Tendsto (fun z => |hebRoot a (t z) (y z) (A z) (D z)-k|) (𝓝 x) (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ res
    filter_upwards [ct.tendsto.eventually (lt_mem_nhds ht),cy.tendsto.eventually (lt_mem_nhds hy),
      cA.tendsto.eventually (lt_mem_nhds hA),cD.tendsto.eventually (lt_mem_nhds hD),
      small,arg.tendsto.eventually (lt_mem_nhds base)] with z t' y' A' D' s' b'
    exact hebRoot_residual_bound ha t' y' A' D' s' b'
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq] using dist)


/-- Continuity of the true normalized step, longitudinal map and signed transverse
map on the interior strip, for both the exact root and the standard short step. -/
theorem hebStep_continuousAt (short : Bool) {p a L u y : ℝ} (ha : 1 ≤ a)
    (hu : 0 < u) (hy : 0 < y) (hA : 0 < dD p u y)
    (hsmall : u^(a-2/p)*rootTop y (dD p u y) (hebD p (a-2/p) u y)*dD p u y < 1)
    (hrad : hebGamma short p a L u y*dD p u y < 1) :
    ContinuousAt (fun z : ℝ × ℝ => hebGamma short p a L z.1 z.2) (u,y) ∧
    ContinuousAt (fun z : ℝ × ℝ => z.1*(1-hebGamma short p a L z.1 z.2*dD p z.1 z.2)) (u,y) ∧
    ContinuousAt (fun z : ℝ × ℝ => hebPhi short p a (2/L) z.1 z.2) (u,y) := by
  let m := a-2/p
  let z := (u,y)
  have cy (e : ℝ) : ContinuousAt (fun v : ℝ × ℝ => v.2^e) z :=
    continuousAt_snd.rpow_const (Or.inl hy.ne')
  have cu (e : ℝ) : ContinuousAt (fun v : ℝ × ℝ => v.1^e) z :=
    continuousAt_fst.rpow_const (Or.inl hu.ne')
  have ca : ContinuousAt (fun v : ℝ × ℝ => v.2^conj p*v.1) z := (cy _).mul continuousAt_fst
  have pa : 0 < y^conj p*u := by positivity
  have cb : ContinuousAt (fun v : ℝ × ℝ => bB p v.1 v.2) z :=
    (continuousAt_const.add ca).rpow_const (Or.inl (by change (1+y^conj p*u) ≠ 0; positivity))
  have pb : 0 < bB p u y := Real.rpow_pos_of_pos (by positivity) _
  have cg1 : ContinuousAt (fun v : ℝ × ℝ => gOne p (v.2^conj p*v.1)) z :=
    (continuousAt_const.sub cb).div ca pa.ne'
  have cA : ContinuousAt (fun v : ℝ × ℝ => dD p v.1 v.2) z :=
    continuousAt_const.sub ((cy _).mul cg1)
  have cD : ContinuousAt (fun v : ℝ × ℝ => hebD p m v.1 v.2) z :=
    ((cy _).mul cb).add (continuousAt_snd.mul (cu _))
  have hD : 0 < hebD p m u y := by unfold hebD; positivity
  have cM : ContinuousAt (fun v : ℝ × ℝ => hebMultiplier short p a (2/L) v.1 v.2) z := by
    cases short with
    | false =>
      exact hebRoot_continuousAt ha (cu m) continuousAt_snd cA cD
        (Real.rpow_pos_of_pos hu _) hy hA hD hsmall
    | true =>
      have hd : 0 < (hebD p m u y)^2 + u^(2-2/p)*(dD p u y)^2 := by positivity
      exact (continuousAt_const.mul (cA.add (continuousAt_snd.mul cD))).div
        ((cD.pow 2).add ((cu _).mul (cA.pow 2))) hd.ne'
  have cg : ContinuousAt (fun v : ℝ × ℝ => hebGamma short p a L v.1 v.2) z :=
    (cu m).mul cM
  have cr : ContinuousAt (fun v : ℝ × ℝ => 1-hebGamma short p a L v.1 v.2*dD p v.1 v.2) z :=
    continuousAt_const.sub (cg.mul cA)
  have hr : 0 < 1-hebGamma short p a L u y*dD p u y := sub_pos.mpr hrad
  refine ⟨cg,continuousAt_fst.mul cr,?_⟩
  exact ((cM.mul cD).sub continuousAt_snd).div
    (cr.rpow_const (p := a-1/p) (Or.inl hr.ne')) (Real.rpow_pos_of_pos hr _).ne'

end Lemmata.FWSharpRates
