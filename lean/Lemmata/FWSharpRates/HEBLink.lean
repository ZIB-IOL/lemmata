module

public import Lemmata.FWSharpRates.Anisotropic
public import Lemmata.FWSharpRates.Runs
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

namespace Lemmata.FWSharpRates
open Lemmata.FWCurvatureLB Lemmata.FrankWolfe Set Filter Topology

/-- The coordinate derivative of the true anisotropic objective on the positive normal branch. -/
theorem anisotropic_fderiv {a : ℝ} (ha : 0 < a) {x : Plane} (hu : 0 < 1 - x 0)
    (z : Plane) :
    fderiv ℝ (anisotropic a) x z =
      2 * (-(1-x 0)^(a-1) * z 0 + x 1 * z 1) := by
  let P (i : Fin 2) : Plane →L[ℝ] ℝ := EuclideanSpace.proj i
  have h (i : Fin 2) : HasFDerivAt (fun w : Plane => w i) (P i) x :=
    (P i).hasFDerivAt
  have h₀ := ((hasFDerivAt_const (1 : ℝ) x).sub (h 0))
  have h₁ := (h₀.rpow_const (p := a) (Or.inl hu.ne')).const_mul (2/a)
  have h₂ := (h 1).mul (h 1)
  have eqf : anisotropic a =ᶠ[𝓝 x]
      (fun w : Plane => (2/a)*(1-w 0)^a + (w 1)*(w 1)) := by
    filter_upwards [h₀.continuousAt (lt_mem_nhds hu)] with w hw
    change 0 < 1 - w 0 at hw
    simp [anisotropic,abs_of_pos hw,pow_two]
  have hf := (h₁.add h₂).fderiv
  simp only [Pi.add_def,Pi.mul_def,Pi.sub_def] at hf
  rw [eqf.fderiv_eq,hf]
  simp [P, smul_eq_mul]
  field_simp
  ring

/-- The same gradient certificate also yields differentiability on this branch. -/
theorem anisotropic_differentiableAt {a : ℝ} {x : Plane} (hu : 0 < 1 - x 0) :
    DifferentiableAt ℝ (anisotropic a) x := by
  let P (i : Fin 2) : Plane →L[ℝ] ℝ := EuclideanSpace.proj i
  have h (i : Fin 2) : HasFDerivAt (fun w : Plane => w i) (P i) x :=
    (P i).hasFDerivAt
  have h₀ := ((hasFDerivAt_const (1 : ℝ) x).sub (h 0))
  have h₁ := (h₀.rpow_const (p := a) (Or.inl hu.ne')).const_mul (2/a)
  have eqf : anisotropic a =ᶠ[𝓝 x]
      (fun w : Plane => (2/a)*(1-w 0)^a + (w 1)*(w 1)) := by
    filter_upwards [h₀.continuousAt (lt_mem_nhds hu)] with w hw
    change 0 < 1 - w 0 at hw
    simp [anisotropic,abs_of_pos hw,pow_two]
  exact (h₁.add ((h 1).mul (h 1))).differentiableAt.congr_of_eventuallyEq eqf

noncomputable def hebPoint (u w : ℝ) : Plane := (1-u) • e1 0 + w • e2 0

/-- The quadratic oracle evaluated at the gradient-equivalent point. -/
noncomputable def hebAtom (p a u w : ℝ) : Plane :=
  vOne p u (w/u^(a-2)) • e1 0 + vTwo p u (w/u^(a-2)) • e2 0

/-- Membership, linear minimization, and uniqueness for the actual Fréchet derivative. -/
theorem anisotropic_oracle {p a u : ℝ} (hp : 1 < p) (ha : 0 < a) (hu : 0 < u) (w : ℝ) :
    hebAtom p a u w ∈ lpBall p 2 ∧
    (∀ v ∈ lpBall p 2, fderiv ℝ (anisotropic a) (hebPoint u w) (hebAtom p a u w)
      ≤ fderiv ℝ (anisotropic a) (hebPoint u w) v) ∧
    (∀ v ∈ lpBall p 2, fderiv ℝ (anisotropic a) (hebPoint u w) v
      ≤ fderiv ℝ (anisotropic a) (hebPoint u w) (hebAtom p a u w) → v = hebAtom p a u w) := by
  let k := u^(a-2)
  have hk : 0 < k := Real.rpow_pos_of_pos hu _
  let g : Plane := (2:ℝ) • (hebPoint u (w/k) - e1 0)
  have g0 : g 0 = -2*u := by simp [g,hebPoint,e1_apply,e2_apply]
  have g1 : g 1 = 2*(w/k) := by simp [g,hebPoint,e1_apply,e2_apply]
  have hn : g ≠ 0 := by
    intro h
    rw [h] at g0
    simp at g0
    linarith
  have vertex : lmoVertex p g = hebAtom p a u w :=
    by simpa only [g,hebPoint,k,hebAtom,two_smul] using (one_step 0 p hp u (w/k) hu).1
  have rel (v : Plane) :
      fderiv ℝ (anisotropic a) (hebPoint u w) v = k * inner ℝ g v := by
    have normpos : 0 < 1-(hebPoint u w) 0 := by simpa only [hebPoint,pt_apply0,sub_sub_cancel] using hu
    rw [anisotropic_fderiv ha normpos, inner_eq_sum,Fin.sum_univ_two,g0,g1]
    have ex : u^(a-1) = k*u := by
      dsimp [k]
      rw [← Real.rpow_add_one hu.ne']
      congr 1
      ring
    simp only [hebPoint,pt_apply0,pt_apply1,sub_sub_cancel,ex]
    field_simp
  obtain ⟨hm,-,hl,hU⟩ := lmo_closed_form 2 p hp g hn
  rw [vertex] at hm hl hU
  refine ⟨hm,fun v hv => ?_,fun v hv h => ?_⟩
  · rw [rel,rel]
    exact mul_le_mul_of_nonneg_left (hl v hv) hk.le
  · rw [rel,rel] at h
    exact hU v hv ((mul_le_mul_iff_right₀ hk).mp h)

/-- Coordinates of the normalized oracle, including its true dependence on the anisotropic power. -/
theorem anisotropic_scaled_atom {p a u w y : ℝ} (hp : 1 < p) (hu : 0 < u) (hy : 0 < y)
    (hw : |w| = y*u^(a-1/p)) :
    (hebAtom p a u w) 0 = bB p u y ∧
    |(hebAtom p a u w) 1| = y^(conj p-1)*u^(1/p)*bB p u y := by
  have hpow : 0 < u^(a-2) := Real.rpow_pos_of_pos hu _
  have scale : |w/u^(a-2)| = y*u^(1+(p-1)/p) := by
    rw [abs_div,abs_of_pos hpow,hw,mul_div_assoc,← Real.rpow_sub hu]
    congr 2
    field_simp
    ring
  have part₁ := vOne_scaled hp hu hy scale
  have part₂ := abs_vTwo_scaled hp hu hy scale
  simpa [hebAtom,e1_apply,e2_apply] using And.intro part₁ part₂

/-- An interior stationary root really minimizes the objective on the entire FW segment. -/
theorem anisotropic_stationary_line {a : ℝ} (ha : 2 ≤ a) (x v : Plane) (γ : ℝ)
    (hu : 0 < 1-(x+γ • (v-x)) 0)
    (hroot : -(1-(x+γ • (v-x)) 0)^(a-1)*(v-x) 0 +
      (x+γ • (v-x)) 1*(v-x) 1 = 0) :
    ∀ s : ℝ, anisotropic a (x+γ • (v-x)) ≤ anisotropic a (x+s • (v-x)) := by
  let Y := x+γ • (v-x)
  let Z (s : ℝ) := x+s • (v-x)
  have hd : fderiv ℝ (anisotropic a) Y (v-x) = 0 := by
    rw [anisotropic_fderiv (by linarith) hu,hroot,mul_zero]
  intro s
  let line : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap Y (Z s)
  let f : ℝ → ℝ := fun c => anisotropic a (line c)
  have hconv : ConvexOn ℝ univ f := by
    have H := (anisotropic_convex ha).comp_affineMap line
    rw [Set.preimage_univ] at H
    exact H
  have hlin : HasDerivAt line (Z s-Y) (0:ℝ) := AffineMap.hasDerivAt_lineMap
  have hY : HasFDerivAt (anisotropic a) (fderiv ℝ (anisotropic a) Y) (line 0) := by
    simpa [line] using (anisotropic_differentiableAt (a := a) hu).hasFDerivAt
  have hder := hY.comp_hasDerivAt 0 hlin
  have d : Z s - Y = (s-γ) • (v-x) := by dsimp [Z,Y]; module
  have H := hconv.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) one_pos hder
  rw [d,map_smul,hd,smul_zero] at H
  simpa [slope,f,line, Y, Z] using H

/-- Coordinate certificates for a sequence give a genuine upstream exact-line-search run. -/
theorem anisotropic_els_run {p a : ℝ} (hp : 1 < p) (ha : 2 ≤ a)
    (u w γ : ℕ → ℝ) (hu : ∀ t, 0 < u t) (hinit : hebPoint (u 0) (w 0) ∈ lpBall p 2)
    (hγ : ∀ t, γ t ∈ Icc (0:ℝ) 1)
    (hnext : ∀ t, hebPoint (u (t+1)) (w (t+1)) = hebPoint (u t) (w t) +
      γ t • (hebAtom p a (u t) (w t) - hebPoint (u t) (w t)))
    (hroot : ∀ t, -(u (t+1))^(a-1) *
      (hebAtom p a (u t) (w t) - hebPoint (u t) (w t)) 0 + w (t+1) *
      (hebAtom p a (u t) (w t) - hebPoint (u t) (w t)) 1 = 0) :
    Lemmata.FWCurvatureLB.IsELSRun (lpBall p 2) (anisotropic a)
        (fun t => hebPoint (u t) (w t)) (fun t => hebAtom p a (u t) (w t)) γ := by
  refine ⟨⟨hinit,fun t => ?_⟩,fun t s _ => ?_⟩
  · obtain ⟨hm,hl,-⟩ := anisotropic_oracle hp (by linarith : 0 < a) (hu t) (w t)
    exact ⟨hm,hl,hγ t,hnext t⟩
  · apply anisotropic_stationary_line ha
    · rw [← hnext t]
      simpa only [hebPoint,pt_apply0,sub_sub_cancel] using hu (t+1)
    · rw [← hnext t]
      simpa only [hebPoint,pt_apply0,pt_apply1,sub_sub_cancel] using hroot t

/-- The concrete anisotropic short step is a quotient of coordinate displacements. -/
theorem anisotropic_short_rule {a L u w : ℝ} (ha : 0 < a) (hu : 0 < u) (v : Plane) :
    min 1 (fderiv ℝ (anisotropic a) (hebPoint u w) (hebPoint u w-v) /
      (L*‖hebPoint u w-v‖^2)) =
    min 1 (2*(u^(a-1)*(v 0-(1-u))-w*(v 1-w)) /
      (L*((v 0-(1-u))^2+(v 1-w)^2))) := by
  have hpos : 0 < 1-(hebPoint u w) 0 := by simpa only [hebPoint,pt_apply0,sub_sub_cancel] using hu
  rw [anisotropic_fderiv ha hpos,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  simp only [PiLp.sub_apply,hebPoint,pt_apply0,pt_apply1,sub_sub_cancel]
  congr 2 <;> ring

/-- Coordinate iteration and its scalar step formula suffice for an actual fixed-L run. -/
theorem anisotropic_short_run {p a L : ℝ} (hp : 1 < p) (ha : 0 < a)
    (u w γ : ℕ → ℝ) (hu : ∀ t, 0 < u t) (hinit : hebPoint (u 0) (w 0) ∈ lpBall p 2)
    (hγ : ∀ t, γ t ∈ Icc (0:ℝ) 1)
    (hnext : ∀ t, hebPoint (u (t+1)) (w (t+1)) = hebPoint (u t) (w t) +
      γ t • (hebAtom p a (u t) (w t) - hebPoint (u t) (w t)))
    (hstep : ∀ t, let v := hebAtom p a (u t) (w t)
      γ t = min 1 (2*(u t^(a-1)*(v 0-(1-u t))-w t*(v 1-w t)) /
        (L*((v 0-(1-u t))^2+(v 1-w t)^2)))) :
    FixedShortRun (lpBall p 2) (anisotropic a) L
        (fun t => hebPoint (u t) (w t)) (fun t => hebAtom p a (u t) (w t)) γ := by
  refine ⟨⟨hinit,fun t => ?_⟩,fun t => ?_⟩
  · obtain ⟨hm,hl,-⟩ := anisotropic_oracle hp ha (hu t) (w t)
    exact ⟨hm,hl,hγ t,hnext t⟩
  · exact (hstep t).trans (anisotropic_short_rule ha (hu t) _).symm

end Lemmata.FWSharpRates
