module

public import Lemmata.ThreeSpaceNine.PlanarDensity

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal NNReal Topology

/-- Oriented area in the plane. Its sign distinguishes the two sides of a line. -/
def detPlane (v u : ℂ) : ℝ := v.re*u.im-v.im*u.re

theorem continuous_detPlane_left (u : ℂ) : Continuous (fun w => detPlane w u) := by
  unfold detPlane; fun_prop

theorem continuous_detPlane_right (v : ℂ) : Continuous (detPlane v) := by
  unfold detPlane; fun_prop

private theorem reversible_dilation {A Ω : Set ℂ} {p : ℂ} (hA : MeasurableSet A) (ho : IsOpen Ω)
    (hr : ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ u ∂(volume : Measure ℝ),
      rayAgreement p A Ω s t u) {k : ℝ} (hk : 0 < k) {z : ℂ}
    (hz : z ∈ Ω) (hy : rayDilation p k z ∈ Ω) :
    PlanarDensityOne A z ↔ PlanarDensityOne A (rayDilation p k z) := by
  have he : rayDilation p k⁻¹ (rayDilation p k z) = z := by
    simp [rayDilation,hk.ne']
  refine ⟨densityOne_rayDilation hk ho hz hy (ae_rayDilation hA ho hr hk),fun h => ?_⟩
  have hy' : rayDilation p k⁻¹ (rayDilation p k z) ∈ Ω := he.symm ▸ hz
  simpa only [he] using densityOne_rayDilation (inv_pos.mpr hk) ho hy hy' (ae_rayDilation hA ho hr (inv_pos.mpr hk)) h

private theorem reachable_by_dilations {p q z : ℂ} {Ω : Set ℂ} (ho : IsOpen Ω) (hz : z ∈ Ω)
    (hdet : detPlane (p-q) (z-p) ≠ 0) : ∀ᶠ w in 𝓝 z, ∃ k l : ℝ, 0 < k ∧ 0 < l ∧
      rayDilation p k z ∈ Ω ∧ rayDilation q l (rayDilation p k z) = w := by
  let d := detPlane (p-q) (z-p)
  let l (w : ℂ) := detPlane (w-q) (z-p)/d
  let m (w : ℂ) := detPlane (p-q) (w-q)/d
  let k (w : ℂ) := m w/l w
  have hlz : l z = 1 := by apply (div_eq_one_iff_eq hdet).mpr; unfold detPlane; simp; ring
  have hmz : m z = 1 := by apply (div_eq_one_iff_eq hdet).mpr; unfold detPlane; simp; ring
  have hkz : k z = 1 := by simp [k,hlz,hmz]
  have hl : Continuous l := ((continuous_detPlane_left _).comp (continuous_id.sub continuous_const)).div_const _
  have hm : Continuous m := ((continuous_detPlane_right _).comp (continuous_id.sub continuous_const)).div_const _
  have hk : ContinuousAt k z := hm.continuousAt.div hl.continuousAt (by simp [hlz])
  have hy : ContinuousAt (fun w => rayDilation p (k w) z) z := (hk.smul continuousAt_const).add continuousAt_const
  have hz' : rayDilation p (k z) z ∈ Ω := by simpa [hkz,rayDilation] using hz
  filter_upwards [hk.eventually (Ioi_mem_nhds (show 0 < k z by simp [hkz])),
    hl.continuousAt.eventually (Ioi_mem_nhds (show 0 < l z by simp [hlz])),hy (ho.mem_nhds hz')] with w hkw hlw hyw
  refine ⟨k w,l w,hkw,hlw,hyw,?_⟩
  have hl' : l w*d = detPlane (w-q) (z-p) := div_mul_cancel₀ _ hdet
  have hm' : m w*d = detPlane (p-q) (w-q) := div_mul_cancel₀ _ hdet
  have hk' : l w*k w = m w := by dsimp [k]; field_simp [ne_of_gt hlw]
  have coord (a b c d' x y : ℝ) (hh : a*d'-b*c ≠ 0)
      (h₁ : l w*(a*d'-b*c) = x*d'-y*c) (h₂ : m w*(a*d'-b*c) = a*y-b*x) :
      l w*a+m w*c=x ∧ l w*b+m w*d'=y := by
    constructor
    · apply mul_right_cancel₀ hh
      linear_combination a*h₁ + c*h₂
    · apply mul_right_cancel₀ hh
      linear_combination b*h₁ + d'*h₂
  have H := coord _ _ _ _ _ _ hdet hl' hm'
  apply Complex.ext
  · simp only [rayDilation,Complex.add_re,Complex.sub_re,Complex.real_smul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at *
    linear_combination H.1 + (z.re-p.re)*hk'
  · simp only [rayDilation,Complex.add_im,Complex.sub_im,Complex.real_smul,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at *
    linear_combination H.2 + (z.im-p.im)*hk'

/-- Off the line joining the centers, two radial invariances make density-one
membership locally constant. The change of coordinates uses two successive
positive dilations about the two centers. -/
theorem density_locally_constant_two_pencils {p q : ℂ} {A Ω : Set ℂ} (hA : MeasurableSet A)
    (ho : IsOpen Ω) (hr : ∀ b ∈ ({p,q} : Set ℂ), ∀ᵐ s ∂(volume : Measure ℝ),
      ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ u ∂(volume : Measure ℝ), rayAgreement b A Ω s t u)
    {z : ℂ} (hz : z ∈ Ω) (hd : detPlane (p-q) (z-p) ≠ 0) :
    ∀ᶠ w in 𝓝 z, PlanarDensityOne A w ↔ PlanarDensityOne A z := by
  filter_upwards [reachable_by_dilations ho hz hd,ho.mem_nhds hz] with w hw hwΩ
  obtain ⟨k,l,hk,hl,hy,he⟩ := hw
  have H := (reversible_dilation hA ho (hr p (by simp)) hk hz hy).trans
    (reversible_dilation hA ho (hr q (by simp)) hl hy (he ▸ hwΩ))
  exact he ▸ H.symm

/-- Each connected region of the window disjoint from the joining line has
a single density-one membership value. -/
theorem density_constant_two_pencils {p q : ℂ} {A Ω S : Set ℂ} (hA : MeasurableSet A)
    (ho : IsOpen Ω) (hr : ∀ b ∈ ({p,q} : Set ℂ), ∀ᵐ s ∂(volume : Measure ℝ),
      ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ u ∂(volume : Measure ℝ), rayAgreement b A Ω s t u)
    (hS : IsPreconnected S) (hsub : S ⊆ Ω) (hreg : ∀ z ∈ S, detPlane (p-q) (z-p) ≠ 0)
    {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) : PlanarDensityOne A x ↔ PlanarDensityOne A y := by
  classical
  let f (z : ℂ) := decide (PlanarDensityOne A z)
  have hc : ContinuousOn f S := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := f z)).congr_of_eventuallyEq
    exact (density_locally_constant_two_pencils hA ho hr (hsub hz) (hreg z hz)).mono
      fun _ h => decide_eq_decide.mpr h
  simpa only [f,decide_eq_decide] using hS.constant hc hx hy

end Lemmata.ThreeSpaceNine
