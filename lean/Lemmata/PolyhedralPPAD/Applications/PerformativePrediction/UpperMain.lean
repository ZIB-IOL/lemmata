module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.Upper
public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.Retraining
public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.Loss

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Performative prediction: `thm:perfupper` and `cor:erm` from the loss-level model

Manuscript: Section 10, Theorem `thm:perfupper` and Corollary `cor:erm`, under the assumptions
stated at the start of the section (`LossModel.LossAssm`).

* `perfupper_ofLoss`, `perfupper_eucl_ofLoss`: the guaranteed point of `thm:perfupper` exists
  (general norm, Euclidean improvement), with `s = (ρ_perf − 1)₊`;
* `cor_erm_ofLoss`: the retraining statement of `cor:erm` with `ρ_perf ≤ 1 + ε/D`.

For complexity bounds see `OracleInstance.lean` and `OracleQueries.lean`.
-/

namespace Lemmata.PolyhedralPPAD.Performative

namespace LossModel

variable {Ξ : Type*} [NormedAddCommGroup Ξ] [MeasurableSpace Ξ] {α β L : ℝ}

/-- **`thm:perfupper`** (general norm, existence) from the loss-level assumptions. -/
theorem perfupper_ofLoss {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {lm : LossModel E Ξ} (h : lm.LossAssm α β L) (hcpt : IsCompact lm.X)
    {R D η : ℝ} {c : E} (hc : c ∈ lm.X) (hR : ∀ x ∈ lm.X, ‖x - c‖ ≤ R)
    (hD : ∀ u ∈ lm.X, ∀ v ∈ lm.X, ‖u - v‖ ≤ D) (hη : 0 < η) :
    ∃ x ∈ lm.X, lm.toModel.FOLE x (η + α * excess α β L * R * D) ∧
      ∀ p, lm.toModel.IsRetrain x p →
        ‖x - p‖ ≤ excess α β L * R + √(η / α) ∧
          lm.toModel.reg x p ≤ η + α / 2 * (excess α β L * R) ^ 2 :=
  Model.perfupper (assm_ofLoss h) hcpt hc hR hD hη

/-- **`thm:perfupper`** (Euclidean improvement, existence) from the loss-level assumptions. -/
theorem perfupper_eucl_ofLoss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {lm : LossModel E Ξ} (h : lm.LossAssm α β L) (hcpt : IsCompact lm.X)
    {R η : ℝ} {c : E} (hc : c ∈ lm.X) (hR : ∀ x ∈ lm.X, ‖x - c‖ ≤ R) (hη : 0 < η) :
    ∃ x ∈ lm.X, lm.toModel.FOLE x (η + α * excess α β L * R ^ 2 / 4) ∧
      ∀ p, lm.toModel.IsRetrain x p →
        ‖x - p‖ ≤ excess α β L * R + √(η / α) ∧
          lm.toModel.reg x p ≤ η + α / 2 * (excess α β L * R) ^ 2 :=
  Model.perfupper_eucl (assm_ofLoss h) hcpt hc hR hη

/-- **`cor:erm`** (existence, `ρ_perf ≤ 1 + ε/D`) from the loss-level assumptions. -/
theorem cor_erm_ofLoss {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lm : LossModel E Ξ} (h : lm.LossAssm α β L) (hcpt : IsCompact lm.X) {T : E → E}
    (hT : ∀ w ∈ lm.X, lm.toModel.IsRetrain w (T w)) {R D ε : ℝ} {c : E} (hε : 0 < ε)
    (hD0 : 0 < D) (hρ : rperf α β L ≤ 1 + ε / D) (hc : c ∈ lm.X)
    (hR : ∀ x ∈ lm.X, ‖x - c‖ ≤ R) (hRD : R ≤ D) (hD : ∀ u ∈ lm.X, ∀ v ∈ lm.X, ‖u - v‖ ≤ D) :
    ∃ w ∈ lm.X, ‖w - T w‖ ≤ ε ∧
      lm.toModel.FOLE (T w) (α * rperf α β L * D * ‖w - T w‖) ∧
      ‖T w - T (T w)‖ ≤ rperf α β L * ‖w - T w‖ ∧
      lm.toModel.reg (T w) (T (T w)) ≤ α / 2 * rperf α β L ^ 2 * ‖w - T w‖ ^ 2 :=
  Model.cor_erm_eps (assm_ofLoss h) hcpt hT hε hD0 hρ hc hR hRD hD

end LossModel

end Lemmata.PolyhedralPPAD.Performative
