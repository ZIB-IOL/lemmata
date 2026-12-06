module

public import Lemmata.FWSharpRates.HEBAll
public import Lemmata.FWSharpRates.HEBSmooth
public import Lemmata.FWSharpRates.HEBSharp

@[expose] public section

namespace Lemmata.FWSharpRates
open Lemmata.FWCurvatureLB Set Filter Topology
open Lemmata.FrankWolfe (IsUniformlyConvexSet IsSmoothOn IsHolderErrorBound minimizers)

/-- Complete fixed-instance HEB sharpness theorem in the original theta
parameterization. The short-step denominator is any valid upper smoothness constant
at least the displayed value. Every seed selected here works for the infinite run. -/
theorem sharp_heb_frank_wolfe {p θ L : ℝ} (hp : 2≤p) (hθ : 0<θ) (hθh : θ≤1/2)
    (hL : max 2 (2*(1/θ-1)*(2:ℝ)^(1/θ-2)) ≤ L) (short : Bool) :
    let a := 1/θ
    let f := anisotropic a
    let D := lpBall p 2
    let B := if short then 2/L else 1
    let C := transverseFixed p B
    let K := 2*C^(2-conj p)*(1-C^conj p/p)
    let m := a-2/p
    (∃ α>0, IsUniformlyConvexSet D α p) ∧ ConvexOn ℝ univ f ∧
    Differentiable ℝ f ∧ IsSmoothOn D f L ∧ minimizers D f = {e1 0} ∧
    IsHolderErrorBound D f ((a/2)^θ+1) θ ∧
    (∀ θ'>θ, ∀ μ, ¬ IsHolderErrorBound D f μ θ') ∧
    0<K ∧ ∃ cap>0, ∀ u₀∈Ioc (0:ℝ) cap, ∃ y₀∈Ioo (0:ℝ) 1, ∃ X V γ,
      X 0 = hebPoint u₀ (y₀*u₀^(a-1/p)) ∧
      (if short then FixedShortRun D f L X V γ else Lemmata.FWCurvatureLB.IsELSRun D f X V γ) ∧
      Tendsto (fun n : ℕ => (f (X n)-f (e1 0))*(n:ℝ)^(p/(p-2*θ)))
        atTop (𝓝 ((2/a)*(m*K)^(-(p/(p-2*θ))))) := by
  let a := 1/θ
  have ha : 2≤a := (le_div_iff₀ hθ).mpr (by linarith)
  have pa : 0<a := by linarith
  have hp0 : 0<p := by linarith
  have θa : 1/a=θ := by dsimp [a]; field_simp
  have hL2 := (le_max_left (2:ℝ) (2*(a-1)*2^(a-2))).trans hL
  have smooth : IsSmoothOn (lpBall p 2) (anisotropic a) L := by
    intro x hx y hy
    have old := anisotropic_smooth_on hp0 ha x hx y hy
    have hL' : max 2 (2*(a-1)*(2:ℝ)^(a-2))/2≤L/2 := by linarith only [hL]
    linarith only [old,mul_le_mul_of_nonneg_right hL' (sq_nonneg ‖y-x‖)]
  have H := anisotropic_heb hp ha
  rw [θa] at H
  let B := if short then 2/L else 1
  have hB : 0<B := by dsimp [B]; split <;> positivity
  have hB1 : B≤1 := by
    dsimp [B]; split
    · exact (div_le_one (by linarith)).mpr hL2
    · exact le_rfl
  obtain ⟨co,_,hA,_⟩ := heb_center_interior hp hB hB1
  have kpos : 0<2*(transverseFixed p B)^(2-conj p)*(1-(transverseFixed p B)^conj p/p) :=
    mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos co _)) hA
  refine ⟨lp_ball_uniformly_convex 2 p hp,anisotropic_convex ha,
    fun x => (anisotropic_global_derivative (by linarith : 1<a) x).1, smooth,H.1,H.2,
    fun θ' h μ => anisotropic_heb_sharp (a := a) (θ := θ') (μ := μ) hp ha (by rw [θa]; exact h),kpos,?_⟩
  have exponent : a/(a-2/p) = p/(p-2*θ) := by
    have dn : p-2*θ ≠ 0 := by linarith
    have ap : a-2/p ≠ 0 := by
      have := (div_lt_iff₀ hp0).mpr (by linarith : 2<2*p)
      linarith
    dsimp [a] at ap ⊢
    field_simp
  have run := anisotropic_all_lower hp ha hL2 short
  dsimp only at run
  rw [exponent] at run
  exact run

end Lemmata.FWSharpRates
