module

public import Lemmata.FrankWolfe.Proof.Scaling
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Lemmata.FWNonstationary

open Lemmata.FrankWolfe Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The quadratic cost of a Frank–Wolfe step can be measured from a comparator
to the atom if the extrapolated point lies in the smooth convex domain. -/
theorem anchored_descent {U : Set E} {f : E → ℝ} {L γ : ℝ} {x a s : E}
    (hconv : ConvexOn ℝ U f) (hsm : IsSmoothOn U f L)
    (hx : x ∈ U) (ha : a ∈ U) (hγ : 0 ≤ γ) (hγ1 : γ < 1)
    (hz : x + (γ / (1 - γ)) • (s - a) ∈ U) :
    f (x + γ • (s - x)) - f a ≤ (1 - γ) * (f x - f a)
      - γ * fderiv ℝ f x (a - s) + L * γ ^ 2 / (2 * (1 - γ)) * ‖s - a‖ ^ 2 := by
  have hpos : 0 < 1 - γ := sub_pos.mpr hγ1
  have hratio : 0 ≤ γ / (1 - γ) := div_nonneg hγ hpos.le
  have hmul : (1 - γ) * (γ / (1 - γ)) = γ := by field_simp
  have hpoint : (1 - γ) • (x + (γ / (1 - γ)) • (s - a)) + γ • a =
      x + γ • (s - x) := by
    rw [smul_add, smul_smul, hmul, sub_smul, one_smul, smul_sub, smul_sub]
    abel
  have hj := hconv.2 hz ha hpos.le hγ (show 1 - γ + γ = 1 by ring)
  rw [hpoint] at hj
  have hu := hsm x hx _ hz
  rw [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg hratio] at hu
  calc
    f (x + γ • (s - x)) - f a ≤
        (1 - γ) * (f x + (γ / (1 - γ)) * fderiv ℝ f x (s - a) +
          L / 2 * ((γ / (1 - γ)) * ‖s - a‖) ^ 2) + γ * f a - f a := by
      simp only [smul_eq_mul] at hj
      linarith [mul_le_mul_of_nonneg_left hu hpos.le]
    _ = _ := by
      rw [map_sub, map_sub]
      field_simp [hpos.ne']
      ring

/-- An additive linear-oracle error costs at most twice that error in the
comparison of an atom with an endpoint of an inscribed midpoint ball. -/
theorem midpoint_slack {C : Set E} {g : StrongDual ℝ E} {s a v : E} {r δ : ℝ}
    (hr : 0 ≤ r) (hb : Metric.closedBall ((1 / 2 : ℝ) • (a + s)) r ⊆ C)
    (hv : ∀ y ∈ C, g v ≤ g y) (hs : g s ≤ g v + δ) :
    2 * r * ‖g‖ - 2 * δ ≤ g (a - s) := by
  have h := ball_scaling hr hb hv
  simp only [map_sub, map_smul, map_add, smul_eq_mul] at h ⊢
  linarith



/-- All derivatives are taken in the ambient normed space, chosen as the affine hull. -/
structure Problem (C U : Set E) (f : E → ℝ) (a : E) (L : NNReal) (κ p : ℝ) : Prop where
  compact : IsCompact C
  convex : Convex ℝ C
  domain : IsOpen U
  subset : C ⊆ U
  objective : ConvexOn ℝ U f
  diff : ∀ w ∈ U, DifferentiableAt ℝ f w
  lipschitz : LipschitzOnWith L (fderiv ℝ f) U
  optimum : a ∈ minimizers C f
  nonzero : fderiv ℝ f a ≠ 0
  modulus : 0 < κ
  midpoint : ∀ v ∈ C, Metric.closedBall ((1/2 : ℝ) • (a+v)) (κ*‖v-a‖^p) ⊆ C

variable {C U : Set E} {f : E → ℝ} {a : E} {L : NNReal} {κ p : ℝ}

private theorem Problem.model (P : Problem C U f a L κ p) : IsSmoothOn U f (2*(L:ℝ)) := by
  intro x hx y hy
  have ht := convexOn_add_fderiv_le P.objective hy (P.diff y hy) hx
  rw [show x-y = -(y-x) by abel, map_neg] at ht
  have hl := P.lipschitz.dist_le_mul y hy x hx
  simp only [dist_eq_norm] at hl
  have he := (fderiv ℝ f y - fderiv ℝ f x).le_opNorm (y-x)
  rw [Real.norm_eq_abs] at he
  have hb := (le_abs_self _).trans (he.trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _)))
  simp only [sub_apply] at hb
  nlinarith only [ht,hb]

/-- First-order optimality, anchored thickness and compactness give one gradient margin. -/
theorem Problem.margin (P : Problem C U f a L κ p) :
    ∃ m > 0, ∀ w ∈ C, m ≤ ‖fderiv ℝ f w‖ := by
  have ha := P.optimum.1
  have da := P.diff a (P.subset ha)
  have opt (v) (hv : v ∈ C) : fderiv ℝ f a a ≤ fderiv ℝ f a v := by
    have hm : IsLocalMinOn f C a := (isMinOn_iff.mpr P.optimum.2).isLocalMinOn
    have h := hm.hasFDerivWithinAt_nonneg da.hasFDerivAt.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset (P.convex.segment_subset ha hv))
    simpa [map_sub] using h
  obtain ⟨w,hw,hmin⟩ := P.compact.exists_isMinOn ⟨a,ha⟩
    (P.lipschitz.continuousOn.mono P.subset).norm
  refine ⟨_,norm_pos_iff.mpr ?_,fun v hv => hmin hv⟩
  intro zero
  have lo := convexOn_add_fderiv_le P.objective (P.subset hw) (P.diff w (P.subset hw)) (P.subset ha)
  rw [zero,zero_apply,add_zero] at lo
  by_cases eq : w=a
  · exact P.nonzero (eq ▸ zero)
  have rad : 0 < κ * ‖w-a‖^p :=
    mul_pos P.modulus (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr eq)) _)
  have ball := P.midpoint w hw
  rw [add_comm a w] at ball
  have scale := midpoint_slack (s:=a) (a:=w) (δ:=0) rad.le ball opt (by simp)
  have tan := convexOn_add_fderiv_le P.objective (P.subset ha) da (P.subset hw)
  linarith only [lo,scale,tan,mul_pos (show 0 < 2*(κ * ‖w-a‖^p) by positivity)
    (norm_pos_iff.mpr P.nonzero)]

/-- The comparison has its full contraction coefficient on an eventual tail of any vanishing
step schedule, including schedules whose initial step is one. -/
theorem Problem.descent (P : Problem C U f a L κ p)
    {x v : ℕ → E} {g : ℕ → ℝ} (run : IsFWRun C (fderiv ℝ f) x v g)
    (hg : Tendsto g atTop (𝓝 0)) :
    ∃ c > 0, ∀ᶠ t in atTop, let d := ‖v t-a‖
      f (x (t+1))-f a ≤ (1-g t)*(f (x t)-f a) +
        g t*((2*(L:ℝ))*g t*d^2-c*d^p) := by
  obtain ⟨m,hm,margin⟩ := P.margin
  obtain ⟨δ,hδ,hood⟩ := P.compact.exists_cthickening_subset_open P.domain P.subset
  have small : Tendsto (fun t => g t/(1-g t)*Metric.diam C) atTop (𝓝 0) := by
    simpa using ((hg.div (tendsto_const_nhds.sub hg) (show (1:ℝ)-0 ≠ 0 by norm_num)).mul_const (Metric.diam C))
  refine ⟨2*κ*m,by have := P.modulus; positivity,?_⟩
  filter_upwards [hg.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)),
    small.eventually (gt_mem_nhds hδ)] with t half size
  obtain ⟨hv,oracle,hgI,update⟩ := run.2 t
  have hx := run.mem P.convex t
  have ha := P.optimum.1
  have hpos : 0 < 1-g t := by linarith
  have hratio : 0 ≤ g t/(1-g t) := div_nonneg hgI.1 hpos.le
  have hz : x t + (g t/(1-g t)) • (v t-a) ∈ U := by
    apply hood (Metric.mem_cthickening_of_dist_le _ (x t) δ C hx ?_)
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hratio]
    exact (mul_le_mul_of_nonneg_left (norm_sub_le_diam P.compact.isBounded hv ha) hratio).trans size.le
  have h := anchored_descent P.objective P.model (P.subset hx) (P.subset ha)
    hgI.1 (by linarith) hz
  have rad : 0 ≤ κ*‖v t-a‖^p := mul_nonneg P.modulus.le (Real.rpow_nonneg (norm_nonneg _) _)
  have sc := midpoint_slack (s:=v t) (v:=v t) (δ:=0) rad (P.midpoint _ hv) oracle (by simp)
  have mg := mul_le_mul_of_nonneg_left (margin _ hx) (show 0 ≤ 2*(κ*‖v t-a‖^p) by positivity)
  have gap : (2*κ*m)*‖v t-a‖^p ≤ fderiv ℝ f (x t) (a-v t) := by linarith only [mg,sc]
  have num : 0 ≤ 2*(L:ℝ)*g t^2 := by positivity
  have coef : 2*(L:ℝ)*g t^2/(2*(1-g t)) ≤ 2*(L:ℝ)*g t^2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_nonneg num (show 0 ≤ 1-2*g t by linarith)]
  dsimp only
  rw [update]
  nlinarith only [h, mul_le_mul_of_nonneg_left gap hgI.1,
    mul_le_mul_of_nonneg_right coef (sq_nonneg ‖v t-a‖)]

end Lemmata.FWNonstationary
