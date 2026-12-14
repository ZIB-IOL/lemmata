module

public import Lemmata.LinearOracleStronglyConvex.Statement
public import Lemmata.LinearOracleStronglyConvex.Proof.UCComplexity
public import Lemmata.FrankWolfe.Proof.Hilbert

@[expose] public section

/-!
# From the vocabulary of the core to the hypotheses of the proofs

`Statement.lean` states the results with the notions of the shared entry Frank–Wolfe: the core;
the proofs in `Proof/` use first-order formulations: a gradient map `g` with
`HasGradientAt f (g x) x`, the Lipschitz bound `‖g x - g z‖ ≤ L ‖x - z‖`, the inequality
`f x + ⟪g x, z - x⟫ + (μ/2) ‖z - x‖² ≤ f z` (`model f g μ x z ≤ f z`), the ball formulation
`Curved` of strong convexity of a set, and oracles that return support points. The two sets of
hypotheses are equivalent, and this file proves the equivalences. Consequently the instance
classes of `Statement.lean` and of `Proof/ComplexityDefs.lean` contain the same instances with a
true gradient, and the complexities agree up to that restriction, which the optimal methods and
the hard instances satisfy.
-/

namespace Lemmata.LinearOracleStronglyConvex

open Lemmata.FrankWolfe Lemmata.DistributionalLowerBounds.Proof Proof MeasureTheory
open scoped InnerProductSpace Gradient

section Sets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A set that is strongly convex in the ball formulation, with a nonnegative constant, is
convex. -/
theorem convex_of_curved' {S : Set E} {β : ℝ} (hβ : 0 ≤ β) (h : Curved S β) : Convex ℝ S := by
  intro x hx z hz a b ha hb hab
  have hθ : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have := h x hx z hz b hθ
  rw [show a = 1 - b by linarith]
  exact this (Metric.mem_closedBall_self (by
    have : 0 ≤ 1 - b := by linarith
    positivity))

/-- The two formulations of `α`-strong convexity of a set agree. -/
theorem isStronglyConvexSet_iff_curved {S : Set E} {α : ℝ} (hα : 0 ≤ α) :
    IsStronglyConvexSet S α ↔ Curved S α :=
  ⟨fun h => (uc_two_iff_curved hα h.1).1 h.2,
    fun h => ⟨convex_of_curved' hα h, (uc_two_iff_curved hα (convex_of_curved' hα h)).2 h⟩⟩

/-- A linear minimization oracle, queried at `-p`, returns support points in direction `p`. -/
theorem supportOracle_of_lmo {S : Set E} {lmo : E → E}
    (h : Hilbert.IsLinearMinimizationOracle S lmo) : SupportOracle S (fun p => lmo (-p)) := by
  intro p
  refine ⟨(h (-p)).1, fun z hz => ?_⟩
  have := (h (-p)).2 z hz
  simp only [inner_neg_left] at this
  linarith

/-- The first-order inequality for all pairs of points gives strong convexity in Mathlib's
sense. -/
theorem strongConvexOn_of_model {f : E → ℝ} {g : E → E} {μ : ℝ}
    (hlow : ∀ x z, model f g μ x z ≤ f z) : StrongConvexOn Set.univ μ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hb' : b = 1 - a := by linarith
  subst hb'
  have h1 := hlow (a • x + (1 - a) • y) x
  have h2 := hlow (a • x + (1 - a) • y) y
  unfold model at h1 h2
  have e1 : x - (a • x + (1 - a) • y) = (1 - a) • (x - y) := by module
  have e2 : y - (a • x + (1 - a) • y) = -(a • (x - y)) := by module
  rw [e1, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb, mul_pow] at h1
  rw [e2, inner_neg_right, inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg ha, mul_pow] at h2
  simp only [smul_eq_mul]
  have k1 := mul_le_mul_of_nonneg_left h1 ha
  have k2 := mul_le_mul_of_nonneg_left h2 hb
  nlinarith [k1, k2]

end Sets

section Objectives

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Strong convexity in Mathlib's sense gives the first-order inequality with the gradient. -/
theorem model_le_of_strongConvexOn {f : E → ℝ} {μ : ℝ} (hf : Differentiable ℝ f)
    (hsc : StrongConvexOn Set.univ μ f) (x z : E) : model f (∇ f) μ x z ≤ f z := by
  have h := strongConvexOn_add_fderiv_le hsc (Set.mem_univ x) (hf x) (Set.mem_univ z)
  unfold model
  have e : ⟪∇ f x, z - x⟫_ℝ = fderiv ℝ f x (z - x) := by
    rw [gradient_eq_symm]; exact InnerProductSpace.toDual_symm_apply
  rw [e]; exact h

/-- The objectives of `Statement.lean` are exactly the functions that satisfy the first-order
hypotheses of the proofs with their gradient. -/
theorem isObjective_iff {f : E → ℝ} {L μ : ℝ} (hL : 0 ≤ L) :
    IsObjective f L μ ↔ (∀ x, HasGradientAt f (∇ f x) x) ∧
      (∀ x z, ‖∇ f x - ∇ f z‖ ≤ L * ‖x - z‖) ∧ (∀ x z, model f (∇ f) μ x z ≤ f z) := by
  constructor
  · rintro ⟨hf, hLip, hsc⟩
    refine ⟨fun x => (hf x).hasGradientAt, fun x z => ?_, model_le_of_strongConvexOn hf hsc⟩
    have := hLip.dist_le_mul x z
    rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL] at this
  · rintro ⟨hg, hLip, hlow⟩
    refine ⟨fun x => (hg x).differentiableAt, ?_, strongConvexOn_of_model hlow⟩
    refine LipschitzWith.of_dist_le_mul fun x z => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL]
    exact hLip x z

/-- A gradient map in the sense of `HasGradientAt` is the gradient. -/
theorem eq_gradient {f : E → ℝ} {g : E → E} (hg : ∀ x, HasGradientAt f (g x) x) : g = ∇ f :=
  funext fun x => (hg x).gradient.symm

end Objectives

section Classes

variable {L μ α q D : ℝ}

/-- The instances of `Statement.lean` are the admissible instances of the proofs. -/
theorem isInstance_iff_admissible (hL : 0 ≤ L) (hα : 0 ≤ α) {n : ℕ} (I : Inst n) :
    IsInstance L μ α D I ↔ Admissible L μ α D I := by
  constructor
  · rintro ⟨hf, hg, hK, hS, hdiam, hlmo, hx⟩
    obtain ⟨h1, h2, h3⟩ := (isObjective_iff hL).1 hf
    exact ⟨by rw [hg]; exact h1, by rw [hg]; exact h2, by rw [hg]; exact h3, hK, hS.1,
      (isStronglyConvexSet_iff_curved hα).1 hS, hdiam, hlmo, hx⟩
  · rintro ⟨hg, hLip, hlow, hK, _, hs, hdiam, hlmo, hx⟩
    have e := eq_gradient hg
    refine ⟨(isObjective_iff hL).2 ⟨by rw [← e]; exact hg, by rw [← e]; exact hLip,
      by rw [← e]; exact hlow⟩, e, hK, (isStronglyConvexSet_iff_curved hα).2 hs, hdiam, hlmo, hx⟩

/-- The exact instances of `Statement.lean` are the exact instances of the proofs. -/
theorem isExactInstance_iff_exactInst (hL : 0 ≤ L) (hα : 0 ≤ α) {n : ℕ} (I : Inst n) :
    IsExactInstance L μ α D I ↔ ExactInst L μ α D I := by
  constructor
  · rintro ⟨hI, hnL, hnμ, hnα⟩
    have hA := (isInstance_iff_admissible hL hα I).1 hI
    refine ⟨hA, hnL, fun μ' hμ' h => hnμ μ' hμ' (strongConvexOn_of_model h), fun β hβ h =>
      hnα β hβ ((isStronglyConvexSet_iff_curved (hα.trans hβ.le)).2 h)⟩
  · rintro ⟨hA, hnL, hnμ, hnα⟩
    have hI := (isInstance_iff_admissible hL hα I).2 hA
    obtain ⟨hf, hg, -⟩ := hI
    refine ⟨(isInstance_iff_admissible hL hα I).2 hA, hnL, fun μ' hμ' h => hnμ μ' hμ' ?_,
      fun β hβ h => hnα β hβ ((isStronglyConvexSet_iff_curved (hα.trans hβ.le)).1 h)⟩
    intro x z
    rw [hg]
    exact model_le_of_strongConvexOn hf.1 h x z

/-- The instances with uniformly convex sets, likewise. -/
theorem isUCInstance_iff_admissible (hL : 0 ≤ L) {n : ℕ} (I : Inst n) :
    IsUCInstance L μ α q D I ↔ UCAdmissible L μ α q D I := by
  constructor
  · rintro ⟨hf, hg, hK, hc, hS, hdiam, hlmo, hx⟩
    obtain ⟨h1, h2, h3⟩ := (isObjective_iff hL).1 hf
    exact ⟨by rw [hg]; exact h1, by rw [hg]; exact h2, by rw [hg]; exact h3, hK, hc, hS, hdiam,
      hlmo, hx⟩
  · rintro ⟨hg, hLip, hlow, hK, hc, hs, hdiam, hlmo, hx⟩
    have e := eq_gradient hg
    exact ⟨(isObjective_iff hL).2 ⟨by rw [← e]; exact hg, by rw [← e]; exact hLip,
      by rw [← e]; exact hlow⟩, e, hK, hc, hs, hdiam, hlmo, hx⟩

/-- The complexity depends only on which instances a class contains. -/
theorem VTrand_congr {C C' : ∀ {n : ℕ}, Inst n → Prop} (h : ∀ {n : ℕ} (I : Inst n), C I ↔ C' I)
    (T : ℕ) : VTrand C T = VTrand C' T := by
  have e : (fun {n : ℕ} (I : Inst n) => C I) = fun {n : ℕ} (I : Inst n) => C' I := by
    funext n I; exact propext (h I)
  unfold VTrand
  simp only [e]

/-- The complexity depends only on which instances a class contains. -/
theorem VTdet_congr {C C' : ∀ {n : ℕ}, Inst n → Prop} (h : ∀ {n : ℕ} (I : Inst n), C I ↔ C' I)
    (T : ℕ) : VTdet C T = VTdet C' T := by
  have e : (fun {n : ℕ} (I : Inst n) => C I) = fun {n : ℕ} (I : Inst n) => C' I := by
    funext n I; exact propext (h I)
  unfold VTdet
  simp only [e]

end Classes

end Lemmata.LinearOracleStronglyConvex
