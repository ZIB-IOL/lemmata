module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.OracleLoss

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Explicit instance layout and attained performance bounds

The payload contains the evaluator's instance data. In a general chart it
also carries the two norm bounds. The projected answer is the sole vector the
algorithm must return. The extremizers below witness the definitions of the
three error measures, with no computational access to an argmin required.
-/

namespace Lemmata.PolyhedralPPAD.Performative.Oracle

open Superstring.BitCode Superstring.BitCode.Poly Complexity PDDec Module
open scoped RealInnerProductSpace
noncomputable section

open Set

section Layout
variable {β : Type} [Coded β]

/-- Payload, rational half-spaces, center, α, β, L and R, in that order. -/
abbrev Instance (β : Type) := β × List QRow × Vec × Frac × Frac × Frac × Frac

def fields (β : Type) : Readers (Instance β) where
  rows i := i.2.1
  center i := i.2.2.1
  alpha i := i.2.2.2.1
  beta i := i.2.2.2.2.1
  sensitivity i := i.2.2.2.2.2.1
  radius i := i.2.2.2.2.2.2

theorem readable_fields : Readable (fields β) := by
  constructor <;> simp only [fields] <;> fun_prop

abbrev ChartInstance (β : Type) := Instance (β × Frac × Frac)

def lowerNorm (i : ChartInstance β) := i.1.2.1
def upperNorm (i : ChartInstance β) := i.1.2.2

theorem poly_lowerNorm : Poly (lowerNorm (β := β)) := by unfold lowerNorm; fun_prop
theorem poly_upperNorm : Poly (upperNorm (β := β)) := by unfold upperNorm; fun_prop

end Layout

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {m : Model E} {x : E} {α B L s R η bias : ℝ}

/-- The retraining map is well-defined on the entire feasible domain. -/
theorem unique_retraining (h : m.Assm α B L) (hcpt : IsCompact m.X) (hx : x ∈ m.X) :
    ∃! p, m.IsRetrain x p := by
  have hc : ContinuousOn (m.R x) m.X := fun u hu => (h.grad x hx u hu).continuousWithinAt
  obtain ⟨p, hp, hmin⟩ := hcpt.exists_isMinOn ⟨x, hx⟩ hc
  refine ⟨p, ⟨hp, hmin⟩, fun q hq => ?_⟩
  have hl := Model.retrain_lip h hx hx hq (show m.IsRetrain x p from ⟨hp, hmin⟩)
  rw [sub_self, norm_zero, mul_zero] at hl
  have hn : ‖q - p‖ ≤ 0 := nonpos_of_mul_nonpos_right hl h.alpha_pos
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))

/-- Bounds at the actual maximum and the unique retraining point. -/
def Performance (m : Model E) (x : E) (α s R η bias : ℝ) : Prop :=
  x ∈ m.X ∧
    (∃ u ∈ m.X, IsMaxOn (fun v => m.A x x (x - v)) m.X u ∧ m.A x x (x - u) ≤ η + bias) ∧
    ∃ p, m.IsRetrain x p ∧ (∀ q, m.IsRetrain x q → q = p) ∧
      ‖x - p‖ ≤ s * R + √(η / α) ∧ m.reg x p ≤ η + α / 2 * (s * R) ^ 2

theorem Guarantees.attained (hg : Guarantees m x α s R η bias)
    (h : m.Assm α B L) (hcpt : IsCompact m.X) : Performance m x α s R η bias := by
  have hc : ContinuousOn (fun v => m.A x x (x - v)) m.X :=
    ((m.A x x).continuous.comp (continuous_const.sub continuous_id)).continuousOn
  obtain ⟨u, hu, hmax⟩ := hcpt.exists_isMaxOn ⟨x, hg.1⟩ hc
  obtain ⟨p, hp, huniq⟩ := unique_retraining h hcpt hg.1
  exact ⟨hg.1, ⟨u, hu, hmax, hg.2.1 u hu⟩, p, hp, huniq, hg.2.2 p hp⟩

section Output

variable {β : Type} [Coded β]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
variable {d : ℕ} {b : OrthonormalBasis (Fin d) ℝ W} {D : ℝ}
variable {Ξ : Type*} [NormedAddCommGroup Ξ] [MeasurableSpace Ξ]

set_option maxHeartbeats 1000000 in
/-- The only supplied polynomial program is expected-gradient evaluation. -/
theorem chart_instance {lm : LossModel E Ξ} {e : E ≃L[ℝ] W} {a₀ b₀ : ℝ} {c : E}
    {I : ChartInstance β} {Ac : ChartInstance β × ℕ × Vec × Vec → Vec}
    (ha : 0 < a₀) (hab : a₀ ≤ b₀) (he : ∀ v, ‖v‖ ≤ b₀ * ‖e v‖)
    (he' : ∀ v, a₀ * ‖e v‖ ≤ ‖v‖) (h : lm.LossAssm α B L)
    (hcpt : IsCompact lm.X) (hx : c ∈ lm.X) (hR : ∀ x ∈ lm.X, ‖x - c‖ ≤ R)
    (hD : ∀ u ∈ lm.X, ∀ v ∈ lm.X, ‖u - v‖ ≤ D)
    (hv : Valid b (fields (β × Frac × Frac)) I (e '' lm.X) (e c) α B L R)
    (hl : Scalar (lowerNorm I) a₀) (hu : Scalar (upperNorm I) b₀)
    (hp : Poly Ac) (hg : DualExpected b Ac I e lm.toModel) (hη : 0 < η) :
    (let program := generalBits (fields (β × Frac × Frac)) Ac lowerNorm upperNorm
     Poly program ∧ ∃ n : ℕ, (n : ℝ) ≤ Real.log (2 + 1 / η) / Real.log 2 + 1 ∧
      ∃ x, Represents b (program (I, n)) (e x) ∧
        Performance lm.toModel x α (excess α B L) R η (α * excess α B L * R * D)) := by
  obtain ⟨hpoly, n, hn, x, hr, hg'⟩ := perfupper_encoded ha hab he he' h hcpt hx hR hD
    readable_fields hp poly_lowerNorm poly_upperNorm hv hg hl hu hη
  exact ⟨hpoly, n, hn, x, hr, hg'.attained (LossModel.assm_ofLoss h) hcpt⟩

set_option maxHeartbeats 1000000 in
/-- The Euclidean improvement on the explicit layout. -/
theorem euclidean_instance {lm : LossModel W Ξ} {z : W}
    {I : Instance β} {Ac : Instance β × ℕ × Vec × Vec → Vec}
    (h : lm.LossAssm α B L) (hcpt : IsCompact lm.X) (hx : z ∈ lm.X)
    (hR : ∀ x ∈ lm.X, ‖x - z‖ ≤ R) (hv : Valid b (fields β) I lm.X z α B L R)
    (hp : Poly Ac) (hg : DualExpected b Ac I (ContinuousLinearEquiv.refl ℝ W) lm.toModel)
    (hη : 0 < η) :
    (let program := euclideanBits (fields β) Ac
     Poly program ∧ ∃ n : ℕ, (n : ℝ) ≤ Real.log (2 + 1 / η) / Real.log 2 + 1 ∧
      ∃ x, Represents b (program (I, n)) x ∧
        Performance lm.toModel x α (excess α B L) R η (α * excess α B L * R ^ 2 / 4)) := by
  obtain ⟨hpoly, n, hn, x, hr, hg'⟩ :=
    perfupper_euclidean_encoded h hcpt hx hR readable_fields hp hv hg hη
  exact ⟨hpoly, n, hn, x, hr, hg'.attained (LossModel.assm_ofLoss h) hcpt⟩

end Output
end
end Lemmata.PolyhedralPPAD.Performative.Oracle
