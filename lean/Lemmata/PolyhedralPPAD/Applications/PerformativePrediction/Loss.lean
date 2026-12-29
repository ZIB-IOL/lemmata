module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.Frozen

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Performative prediction: from the loss-level assumptions to `eq:frozen`

Manuscript: Section 10, the assumptions (`[acpsy2026, Assumptions 2.3 and B.1]`) and the
sentence after `eq:frozen`: "The first follows by integrating the Lipschitz bound in the datum
over any coupling of `𝒟(x)` and `𝒟(y)` and taking the infimum; the second by adding two strong
convexity inequalities."

A loss model (`LossModel`) is a domain `X ⊆ E`, distributions `𝒟(x)` on a normed data space
`Ξ`, a loss `ℓ(u;ξ)` and its gradient `∇ℓ(u;ξ) ∈ E^*` in `u`. The frozen risk and gradient are
the expectations `R_x(u) = ∫ ℓ(u;ξ) d𝒟(x)` and `A_x(u) = ∫ ∇ℓ(u;ξ) d𝒟(x)` (`toModel`).

The hypotheses (`LossAssm`):

* `𝒟(x)` is a probability measure and the integrands are integrable;
* `ℓ(·;ξ)` is `α`-strongly convex on `X` (first-order form, with gradient `∇ℓ(·;ξ)`);
* `∇ℓ` is `β`-Lipschitz in `u` and `β`-Lipschitz in `ξ`, into the dual norm;
* `𝒟` is `L`-Lipschitz into `W₁`: for every `ε > 0` there is a coupling `γ` of `𝒟(x)` and
  `𝒟(y)` with `∫‖ξ − ξ'‖ dγ ≤ L‖x − y‖ + ε` (the infimum over couplings is at most `L‖x−y‖`);
* `A_x(u)` is the gradient of `R_x` at `u` within `X` (the manuscript's `A_x = ∇R_x`).

`assm_ofLoss` proves the frozen-level hypotheses `Model.Assm α β L` used by `thm:perfupper` and
`cor:erm`, in particular the first inequality of `eq:frozen` (`flip_ofLoss`).
-/

namespace Lemmata.PolyhedralPPAD.Performative

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Ξ : Type*} [NormedAddCommGroup Ξ] [MeasurableSpace Ξ]

/-- Loss-level data of a performative prediction instance. -/
structure LossModel (E Ξ : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ξ]
    where
  /-- The domain `𝒳`. -/
  X : Set E
  /-- The distribution map `x ↦ 𝒟(x)`. -/
  D : E → Measure Ξ
  /-- The loss `ℓ(u;ξ)`. -/
  ℓ : E → Ξ → ℝ
  /-- Its gradient in `u`, `∇ℓ(u;ξ)`. -/
  gℓ : E → Ξ → E →L[ℝ] ℝ

namespace LossModel

variable (lm : LossModel E Ξ)

/-- Frozen risk and frozen gradient as expectations. -/
noncomputable def toModel : Model E where
  X := lm.X
  R x u := ∫ ξ, lm.ℓ u ξ ∂lm.D x
  A x u := ∫ ξ, lm.gℓ u ξ ∂lm.D x

/-- Loss-level assumptions. -/
structure LossAssm (α β L : ℝ) : Prop where
  alpha_pos : 0 < α
  beta_nonneg : 0 ≤ β
  L_nonneg : 0 ≤ L
  convex : Convex ℝ lm.X
  prob : ∀ x ∈ lm.X, IsProbabilityMeasure (lm.D x)
  int_ℓ : ∀ x ∈ lm.X, ∀ u ∈ lm.X, Integrable (lm.ℓ u) (lm.D x)
  int_g : ∀ x ∈ lm.X, ∀ u ∈ lm.X, Integrable (lm.gℓ u) (lm.D x)
  scvx : ∀ u ∈ lm.X, ∀ v ∈ lm.X, ∀ ξ,
    lm.ℓ u ξ + lm.gℓ u ξ (v - u) + α / 2 * ‖v - u‖ ^ 2 ≤ lm.ℓ v ξ
  glip_u : ∀ u ∈ lm.X, ∀ v ∈ lm.X, ∀ ξ, ‖lm.gℓ u ξ - lm.gℓ v ξ‖ ≤ β * ‖u - v‖
  glip_ξ : ∀ u ∈ lm.X, ∀ ξ ξ', ‖lm.gℓ u ξ - lm.gℓ u ξ'‖ ≤ β * ‖ξ - ξ'‖
  wass : ∀ x ∈ lm.X, ∀ y ∈ lm.X, ∀ ε > 0, ∃ γ : Measure (Ξ × Ξ),
    γ.map Prod.fst = lm.D x ∧ γ.map Prod.snd = lm.D y ∧
      Integrable (fun p : Ξ × Ξ => ‖p.1 - p.2‖) γ ∧
      ∫ p, ‖p.1 - p.2‖ ∂γ ≤ L * ‖x - y‖ + ε
  grad : ∀ x ∈ lm.X, ∀ u ∈ lm.X,
    HasFDerivWithinAt (lm.toModel.R x) (lm.toModel.A x u) lm.X u

variable {lm} {α β L : ℝ}

/-- First inequality of `eq:frozen`: `‖A_x(u) − A_y(u)‖_* ≤ βL‖x − y‖`, by integrating the
Lipschitz bound in the datum over couplings. -/
theorem flip_ofLoss (h : lm.LossAssm α β L) {x y u : E} (hx : x ∈ lm.X) (hy : y ∈ lm.X)
    (hu : u ∈ lm.X) : ‖lm.toModel.A x u - lm.toModel.A y u‖ ≤ β * L * ‖x - y‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hβε : 0 < ε / (β + 1) := div_pos hε (by linarith [h.beta_nonneg])
  obtain ⟨γ, h1, h2, hint, hle⟩ := h.wass x hx y hy _ hβε
  have hg1 := h.int_g x hx u hu
  have hg2 := h.int_g y hy u hu
  rw [← h1] at hg1
  rw [← h2] at hg2
  have hγ1 : Integrable (fun p : Ξ × Ξ => lm.gℓ u p.1) γ :=
    (integrable_map_measure hg1.aestronglyMeasurable measurable_fst.aemeasurable).1 hg1
  have hγ2 : Integrable (fun p : Ξ × Ξ => lm.gℓ u p.2) γ :=
    (integrable_map_measure hg2.aestronglyMeasurable measurable_snd.aemeasurable).1 hg2
  have e : lm.toModel.A x u - lm.toModel.A y u = ∫ p, (lm.gℓ u p.1 - lm.gℓ u p.2) ∂γ := by
    simp only [toModel]
    rw [← h1, ← h2, integral_map measurable_fst.aemeasurable hg1.aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable hg2.aestronglyMeasurable,
      integral_sub hγ1 hγ2]
  rw [e]
  have hb : ‖∫ p, (lm.gℓ u p.1 - lm.gℓ u p.2) ∂γ‖ ≤ ∫ p, β * ‖p.1 - p.2‖ ∂γ :=
    norm_integral_le_of_norm_le (hint.const_mul β)
      (Filter.Eventually.of_forall fun p => h.glip_ξ u hu p.1 p.2)
  rw [integral_const_mul] at hb
  have := mul_le_mul_of_nonneg_left hle h.beta_nonneg
  have hβ : β * (ε / (β + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith [h.beta_nonneg])]; nlinarith
  nlinarith

/-- `‖A_x(u) − A_x(v)‖_* ≤ β‖u − v‖`. -/
theorem glip_ofLoss (h : lm.LossAssm α β L) {x u v : E} (hx : x ∈ lm.X) (hu : u ∈ lm.X)
    (hv : v ∈ lm.X) : ‖lm.toModel.A x u - lm.toModel.A x v‖ ≤ β * ‖u - v‖ := by
  have := h.prob x hx
  simp only [toModel]
  rw [← integral_sub (h.int_g x hx u hu) (h.int_g x hx v hv)]
  have hb := norm_integral_le_of_norm_le (integrable_const (β * ‖u - v‖) (μ := lm.D x))
    (Filter.Eventually.of_forall fun ξ => h.glip_u u hu v hv ξ)
  simpa using hb

/-- The frozen risk is `α`-strongly convex in first-order form. -/
theorem scvx_ofLoss (h : lm.LossAssm α β L) {x u v : E} (hx : x ∈ lm.X) (hu : u ∈ lm.X)
    (hv : v ∈ lm.X) :
    lm.toModel.R x u + lm.toModel.A x u (v - u) + α / 2 * ‖v - u‖ ^ 2 ≤ lm.toModel.R x v := by
  have := h.prob x hx
  simp only [toModel]
  have hgi := h.int_g x hx u hu
  rw [ContinuousLinearMap.integral_apply hgi]
  have hi1 := h.int_ℓ x hx u hu
  have hi2 : Integrable (fun ξ => lm.gℓ u ξ (v - u)) (lm.D x) :=
    (ContinuousLinearMap.apply ℝ ℝ (v - u)).integrable_comp hgi
  rw [← integral_add hi1 hi2]
  have e : α / 2 * ‖v - u‖ ^ 2 = ∫ _ξ, α / 2 * ‖v - u‖ ^ 2 ∂lm.D x := by simp
  have hi3 : Integrable (fun ξ => lm.ℓ u ξ + lm.gℓ u ξ (v - u)) (lm.D x) := hi1.add hi2
  rw [e, ← integral_add hi3 (integrable_const _)]
  exact integral_mono (hi3.add (integrable_const _)) (h.int_ℓ x hx v hv)
    fun ξ => h.scvx u hu v hv ξ

/-- **The loss-level assumptions give the frozen-level ones** (`eq:frozen` and its context). -/
theorem assm_ofLoss (h : lm.LossAssm α β L) : lm.toModel.Assm α β L where
  alpha_pos := h.alpha_pos
  beta_nonneg := h.beta_nonneg
  L_nonneg := h.L_nonneg
  convex := h.convex
  grad := h.grad
  scvx _ hx _ hu _ hv := scvx_ofLoss h hx hu hv
  glip _ hx _ hu _ hv := glip_ofLoss h hx hu hv
  flip _ hx _ hy _ hu := flip_ofLoss h hx hy hu

end LossModel

end Lemmata.PolyhedralPPAD.Performative
