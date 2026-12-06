module

public import Lemmata.FWSharpRates.HEBLink

@[expose] public section

namespace Lemmata.FWSharpRates
open Lemmata.FWCurvatureLB Lemmata.FrankWolfe Set Filter Topology

/-- On the normal axis the distance is linear in u and the objective is exactly
(2/a)u^a, so no finite HEB constant can support a larger exponent. -/
theorem anisotropic_heb_sharp {p a θ μ : ℝ} (hp : 2 ≤ p) (ha : 2 ≤ a) (hθ : 1/a < θ) :
    ¬ IsHolderErrorBound (lpBall p 2) (anisotropic a) μ θ := by
  intro heb
  have ap : 0 < a := by linarith
  have pp : 0 < p := by linarith
  have cp : 0 < 2/a := by positivity
  have hs := (anisotropic_heb hp ha).1
  have star : e1 0 ∈ minimizers (lpBall p 2) (anisotropic a) := by rw [hs]; exact mem_singleton _
  have fstar : anisotropic a (e1 0) = 0 := by
    simp [anisotropic,e1_apply,Real.zero_rpow ap.ne']
  have gap (u : ℝ) (up : 0 < u) (u1 : u ≤ 1) : u ≤ μ*((2/a)*u^a)^θ := by
    let x := (1-u) • e1 0
    have non : 0 ≤ 1-u := by linarith
    have valx : anisotropic a x = (2/a)*u^a := by
      simp [anisotropic,x,e1_apply,abs_of_pos up]
    have hx : x ∈ lpBall p 2 := by
      change ∑ i, |x i|^p ≤ 1
      simpa [x,Fin.sum_univ_two,e1_apply,abs_of_nonneg non,Real.zero_rpow pp.ne']
        using Real.rpow_le_one non (by linarith : 1-u ≤ 1) pp.le
    have hd : x-e1 0 = (-u) • e1 0 := by dsimp [x]; module
    have dn : dist x (e1 0) = u := by
      rw [dist_eq_norm,hd,norm_smul]
      simp [e1,abs_of_pos up]
    have atx := heb x hx _ star
    simpa [hs,Metric.infDist_singleton,dn,valx,fstar] using atx
  have he : 0 < a*θ-1 := by
    have := (div_lt_iff₀ ap).mp hθ
    nlinarith
  have bad (u : ℝ) (up : 0 < u) (u1 : u ≤ 1) :
      1 ≤ μ*(2/a)^θ*u^(a*θ-1) := by
    have gu := gap u up u1
    rw [Real.mul_rpow cp.le (Real.rpow_nonneg up.le _),← Real.rpow_mul up.le] at gu
    rw [Real.rpow_sub up, Real.rpow_one,←mul_div_assoc]
    exact (one_le_div up).mpr (by simpa only [mul_assoc] using gu)
  have lim : Tendsto (fun u : ℝ => μ*(2/a)^θ*u^(a*θ-1)) (𝓝[>] 0) (𝓝 0) := by
    have pow : ContinuousAt (fun u : ℝ => u^(a*θ-1)) 0 :=
      continuousAt_id.rpow_const (Or.inr he.le)
    have V : Tendsto (fun u : ℝ => u^(a*θ-1)) (𝓝[>] 0) (𝓝 (0^(a*θ-1))) :=
      pow.tendsto.mono_left nhdsWithin_le_nhds
    rw [Real.zero_rpow he.ne'] at V
    simpa using V.const_mul (μ*(2/a)^θ)
  have pos : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := self_mem_nhdsWithin
  have small : ∀ᶠ u in 𝓝[>] (0:ℝ), u < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨u,lo,hi,neg⟩ := (pos.and (small.and (lim.eventually (gt_mem_nhds zero_lt_one)))).exists
  exact (not_lt_of_ge (bad u lo hi.le)) neg

end Lemmata.FWSharpRates
