module

public import Lemmata.RiemannianMinMax.ProjectedStatement

public section

namespace Lemmata.RiemannianMinMax

open Lemmata.Riemannian
open scoped RealInnerProductSpace

section

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
  {X : Set M} {g : ∀ x, T x} {η : ℝ}

theorem IsPRGDRun.mem {N k : ℕ} {x z : ℕ → M} (h : IsPRGDRun X g η N x z) (hk : k ≤ N) : x k ∈ X :=
  match k with
  | 0 => h.1
  | k + 1 => (h.2 k (Nat.lt_of_succ_le hk)).2.1

theorem IsPRGDStep.trial_dist {x z y : M} (hs : IsPRGDStep X g η x z y) (hη : 0 ≤ η) :
    dist x z = η * ‖g x‖ := by
  rw [← norm_logMap, hs.1, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη]

end

theorem prgdFraction_mem {κ R η μ : ℝ} (hη : 0 ≤ η) (hμ : 0 ≤ μ) (hR : 0 ≤ R) :
    prgdFraction κ R η μ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (div_nonneg (mul_nonneg hη hμ) (zeta_pos κ hR).le), min_le_left _ _⟩

namespace Proof

theorem projected_step_model : PRGDStepModel := by
  intro M _ T _ _ _ κmin κmax hU hL hκ X f g η L μ R hX hη hs hc x z y p hx hp hstep hR
  have hy := hstep.2.1
  have hl := hL.of_nonpos hκ x y z
  have hu := hU.le_of_le x p z hR
  rw [hstep.1, inner_neg_right, real_inner_smul_right, real_inner_comm] at hl hu
  have hproj := hL.sq_dist_add_sq_dist_le hκ (hU.inner_le_zero_of_isProjection hX hstep.2 hp)
  rw [dist_comm z p] at hproj
  have hm := mul_le_mul_of_nonneg_left (hs x hx y hy) (mul_nonneg (by norm_num) hη : 0 ≤ 2 * η)
  have hp' := mul_le_mul_of_nonneg_left (hc x hx p hp) (mul_nonneg (by norm_num) hη : 0 ≤ 2 * η)
  linarith only [hm, hp', hl, hu, hproj]

theorem projected_step_gap : PRGDWarmStart := by
  intro M _ T _ _ _ κmin κmax hU hL hκ X f g η L μ R hX hη hηL hμ hs hc x z y p hx hp hstep hR
  have h := projected_step_model hU hL hκ hX hη.le hs hc hx hp hstep hR
  have h₁ := mul_nonneg (sub_nonneg.mpr hηL) (sq_nonneg (dist x y))
  have h₂ := mul_nonneg (mul_nonneg hη.le hμ) (sq_nonneg (dist x p))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [h, h₁, h₂, sq_nonneg (dist y p)]

theorem projected_step_contract : PRGDStepContract := by
  intro M _ T _ _ _ κmin κmax hU hL hκ X f g η L μ R hX hη hηL hμ hs hc x z y p hx hp hstep hR
  let α := prgdFraction κmin R η μ
  change f y - f p ≤ (1 - α) * (f x - f p)
  have hR₀ : 0 ≤ R := dist_nonneg.trans hR
  have hα := prgdFraction_mem (κ := κmin) hη.le hμ hR₀
  let w := geodesic x p α
  have hw : w ∈ X := hX x hx p hp α hα
  have hzeta : 0 < zeta κmin R := zeta_pos _ hR₀
  have hαz : α * zeta κmin R ≤ η * μ := (le_div_iff₀ hzeta).mp (min_le_right _ _)
  have hmodel := projected_step_model hU hL hκ hX hη.le hs hc hx hw hstep hR
  have hconv := hc.stronglyGeodesicallyConvexOn hX x hx p hp α hα
  have hconv' := mul_le_mul_of_nonneg_left hconv (by positivity : 0 ≤ 2 * η)
  have hd : dist x w = α * dist x p := dist_left_geodesic x p hα
  rw [hd] at hmodel
  have h₁ := mul_nonneg (sub_nonneg.mpr hηL) (sq_nonneg (dist x y))
  have h₂ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hαz) hα.1) (sq_nonneg (dist x p))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * η)
  nlinarith only [hmodel, hconv', h₁, h₂, sq_nonneg (dist y w)]

theorem prgd_trial_radius_of_lipGrad : PRGDTrialRadius := by
  intro M _ T _ _ _ X g η G D hη hG hg x z N hrun hD k hk
  have hx := hrun.mem hk.le
  have h := (hg _ hx _ hrun.1).trans (mul_le_mul_of_nonneg_left (hD _ hx) hG)
  rw [(hrun.2 k hk).trial_dist hη]
  apply mul_le_mul_of_nonneg_left _ hη
  calc
    ‖g (x k)‖ ≤ ‖g (x k) - transport (x 0) (x k) (g (x 0))‖ + ‖transport (x 0) (x k) (g (x 0))‖ := by
      simpa only [sub_add_cancel] using norm_add_le (g (x k) - transport (x 0) (x k) (g (x 0)))
        (transport (x 0) (x k) (g (x 0)))
    _ ≤ ‖g (x 0)‖ + G * D := by
      rw [norm_transport, add_comm]
      exact add_le_add_right h _

theorem prgd_run_exists : PRGDExists := by
  intro M _ T _ _ _ _ X g η hX x₀ hx₀ N
  classical
  have hex (p : M) : ∃ q, IsProjection X p q := by
    obtain ⟨q, hq, hqmin⟩ := hX.exists_isMinOn ⟨x₀, hx₀⟩
      (continuous_id.dist (continuous_const (y := p))).continuousOn
    exact ⟨q, hq, fun _ hy => hqmin hy⟩
  let proj (p : M) : M := Classical.choose (hex p)
  let x : ℕ → M := Nat.rec x₀ (fun _ y => proj (expMap y (-(η • g y))))
  let z (n : ℕ) : M := expMap (x n) (-(η • g (x n)))
  refine ⟨x, z, rfl, hx₀, fun k _ => ⟨HasExpMap.logMap_expMap _ _, ?_⟩⟩
  exact Classical.choose_spec (hex (z k))

end Proof
end Lemmata.RiemannianMinMax
