module

public import Lemmata.ThreeSpaceColoring.Latitude
public import Lemmata.ThreeSpaceColoring.Rotations
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # Rotations about the polar axis -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory Set Real Metric

/-- Rotation through longitude $t$, fixing the third coordinate. -/
@[expose] noncomputable def axialMap (t : AngularCircle) (x : Space) : Space :=
  WithLp.toLp 2 ![Angle.cos t * x 0 - Angle.sin t * x 1,
    Angle.sin t * x 0 + Angle.cos t * x 1, x 2]

theorem axial_norm (t : AngularCircle) (x : Space) : ‖axialMap t x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  change (Angle.cos t * x 0 - Angle.sin t * x 1)^2 +
    (Angle.sin t * x 0 + Angle.cos t * x 1)^2 + (x 2)^2 = _
  linear_combination ((x 0)^2 + (x 1)^2) * Angle.cos_sq_add_sin_sq t

/-- The polar rotation as an element of the orthogonal group. -/
@[expose] noncomputable def axialFrame (t : AngularCircle) : FrameGroup :=
  let L : Space →ₗᵢ[ℝ] Space :=
    { toFun := axialMap t
      map_add' x y := by
        ext i
        fin_cases i <;> simp [axialMap, Matrix.cons_val, mul_add] <;> ring
      map_smul' c x := by
        ext i
        fin_cases i <;> simp [axialMap, Matrix.cons_val] <;> ring
      norm_map' := axial_norm t }
  Unitary.linearIsometryEquiv.symm (L.toLinearIsometryEquiv rfl)

theorem rotate_axial_coe (t : AngularCircle) (x : UnitSphere) :
    (rotate (axialFrame t) x : Space) = axialMap t x := rfl

theorem axial_north (t : AngularCircle) : rotate (axialFrame t) northPole = northPole := by
  apply Subtype.ext
  rw [rotate_axial_coe]
  ext i
  fin_cases i <;> simp [northPole, axialMap, Matrix.cons_val]

theorem axial_latitude (z : ℝ) (s t : AngularCircle) :
    axialMap t (latitude z s) = latitude z (s+t) := by
  let a : Angle := s
  let b : Angle := t
  have hc : Angle.cos (s+t) = Angle.cos s * Angle.cos t - Angle.sin s * Angle.sin t :=
    Angle.cos_add a b
  have hs : Angle.sin (s+t) = Angle.sin s * Angle.cos t + Angle.cos s * Angle.sin t :=
    Angle.sin_add a b
  ext i
  fin_cases i <;> simp [axialMap, latitude, Matrix.cons_val, hc, hs] <;> ring

/-- A measurable longitude for every nonpolar point, with an arbitrary choice at the poles. -/
@[expose] noncomputable def longitude (x : UnitSphere) : AngularCircle :=
  ((⟨(x : Space) 0, (x : Space) 1⟩ : ℂ).arg : ℝ)

theorem measurable_longitude : Measurable longitude := by
  unfold longitude
  simp_rw [Complex.mk_eq_add_mul_I]
  fun_prop

theorem latitude_height_longitude (x : UnitSphere) :
    latitude ((x : Space) 2) (longitude x) = x := by
  let w : ℂ := ⟨(x : Space) 0, (x : Space) 1⟩
  have hx : ‖(x : Space)‖^2 = 1 := by simp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hx
  have hw : ‖w‖^2 = ((x : Space) 0)^2 + ((x : Space) 1)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [w,sq]
  have hrad : sqrt (1-((x : Space) 2)^2) = ‖w‖ := by
    rw [show 1-((x : Space) 2)^2 = ‖w‖^2 by linarith, Real.sqrt_sq (norm_nonneg _)]
  ext i
  fin_cases i
  · change sqrt _ * Real.cos w.arg = _
    rw [hrad]; exact Complex.norm_mul_cos_arg w
  · change sqrt _ * Real.sin w.arg = _
    rw [hrad]; exact Complex.norm_mul_sin_arg w
  · rfl

/-- Averaging any starting longitude gives the same uniform latitude. -/
theorem axial_eq_latitude (t : AngularCircle) (x : UnitSphere) :
    (rotate (axialFrame t) x : Space) = latitude ((x : Space) 2) (longitude x+t) := by
  rw [rotate_axial_coe, ← axial_latitude, latitude_height_longitude]

theorem continuous_axialMap : Continuous (Function.uncurry axialMap) := by
  have hc : Continuous (fun p : AngularCircle × Space => Angle.cos p.1) :=
    Angle.continuous_cos.comp continuous_fst
  have hs : Continuous (fun p : AngularCircle × Space => Angle.sin p.1) :=
    Angle.continuous_sin.comp continuous_fst
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp [Matrix.cons_val] <;> fun_prop

end Lemmata.ThreeSpaceColoring
