module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.OracleErm
public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.Loss

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Exact retraining queries under the manuscript assumptions

The real-arithmetic count does not require rational minimizers or a runtime
bound for evaluating T. A prefix can be stopped by testing the observed residual.
-/

namespace Lemmata.PolyhedralPPAD.Performative.Oracle

open Superstring.BitCode Superstring.BitCode.Poly Complexity PDDec Module
open scoped RealInnerProductSpace
noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
variable {Ξ : Type*} [NormedAddCommGroup Ξ] [MeasurableSpace Ξ]
variable {lm : LossModel W Ξ} {T : W → W} {c : W} {α B L R D ν ε : ℝ}

/-- Up to N evaluations, one at the projected center of each step. The successful
step supplies both w and T(w). -/
def QueryResult (p : Model W) (T : W → W) (c : W) (α B L R D ν target : ℝ) (N : ℕ) : Prop :=
  ∃ P : W → W, (∀ a, P a ∈ p.X ∧ ∀ w ∈ p.X, ⟪a - P a, w - P a⟫ ≤ 0) ∧
    ∃ k < N, let w := P (ellRun (Model.ermOracle P T (excess α B L) c) c (R + ν) k).1
             w ∈ p.X ∧ ‖w - T w‖ ≤ target ∧ Retrained p T w α B L D

theorem erm_queries (h : lm.LossAssm α B L) (hcpt : IsCompact lm.X) (hc : c ∈ lm.X)
    (hR : ∀ x ∈ lm.X, ‖x - c‖ ≤ R) (hD : ∀ u ∈ lm.X, ∀ v ∈ lm.X, ‖u - v‖ ≤ D)
    (hT : ∀ x ∈ lm.X, lm.toModel.IsRetrain x (T x)) (hν : 0 < ν) :
    ∃ N : ℕ, (N : ℝ) ≤ 6 * (finrank ℝ W : ℝ) * (finrank ℝ W + 1) * Real.log (2 + R / ν) + 2 ∧
      QueryResult lm.toModel T c α B L R D ν (ν + excess α B L * R / (1 + excess α B L)) N := by
  obtain ⟨P, hp⟩ := exists_proj (show lm.X.Nonempty from ⟨c, hc⟩) hcpt.isComplete h.convex
  have hm := LossModel.assm_ofLoss h
  obtain ⟨hs, hk⟩ := excess_spec (β := B) (L := L) h.alpha_pos
  by_cases hd : finrank ℝ W = 0
  · have : Subsingleton W := Module.finrank_zero_iff.mp hd
    refine ⟨1, by simp [hd], P, hp, 0, Nat.zero_lt_one, ?_⟩
    have hR0 := (norm_nonneg _).trans (hR c hc)
    have he : ∀ w : W, w ∈ lm.X ∧ ‖w - T w‖ ≤ ν + excess α B L * R / (1 + excess α B L) ∧
        Retrained lm.toModel T w α B L D := by
      intro w
      have hw : w ∈ lm.X := Subsingleton.elim c w ▸ hc
      refine ⟨hw, ?_, (hT w hw).1, Model.erm_after hm hT hD hw⟩
      rw [Subsingleton.elim (T w) w, sub_self, norm_zero]; positivity
    exact he _
  obtain ⟨hn, k, hk', hw, hr, ht⟩ := Model.cor_erm_count (Nat.pos_of_ne_zero hd)
    hm hcpt hp hT hs hk hc hR hD hν
  exact ⟨_, hn, P, hp, k, hk', hw, hr, (hT _ hw).1, ht⟩

lemma slack_log (hR : 0 ≤ R) (hRD : R ≤ D) (hε : 0 < ε) :
    Real.log (2 + R / (ε ^ 2 / (D + ε))) ≤ 2 * Real.log (2 + D / ε) := by
  have hD := hR.trans hRD
  have h1 : 2 + R / (ε ^ 2 / (D + ε)) ≤ (2 + D / ε) ^ 2 := by
    calc
      _ ≤ 2 + D / (ε ^ 2 / (D + ε)) := by gcongr
      _ = 2 + (D / ε) ^ 2 + D / ε := by field_simp; ring
      _ ≤ _ := by nlinarith [div_nonneg hD hε.le]
  have hh := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at hh
  norm_num at hh
  exact hh

theorem erm_eps_queries (h : lm.LossAssm α B L) (hcpt : IsCompact lm.X) (hc : c ∈ lm.X)
    (hR : ∀ x ∈ lm.X, ‖x - c‖ ≤ R) (hD : ∀ u ∈ lm.X, ∀ v ∈ lm.X, ‖u - v‖ ≤ D)
    (hT : ∀ x ∈ lm.X, lm.toModel.IsRetrain x (T x))
    (hε : 0 < ε) (hD0 : 0 < D) (hRD : R ≤ D) (hρ : rperf α B L ≤ 1 + ε / D) :
    ∃ N : ℕ, (N : ℝ) ≤ 12 * (finrank ℝ W : ℝ) * (finrank ℝ W + 1) * Real.log (2 + D / ε) + 2 ∧
      QueryResult lm.toModel T c α B L R D (ε ^ 2 / (D + ε)) ε N := by
  obtain ⟨N, hn, P, hp, k, hk, hw, hr, ht⟩ := erm_queries h hcpt hc hR hD hT
    (ν := ε ^ 2 / (D + ε)) (by positivity)
  refine ⟨N, hn.trans ?_, P, hp, k, hk, hw, hr.trans ?_, ht⟩
  · have hh := slack_log ((norm_nonneg _).trans (hR c hc)) hRD hε
    calc
      _ ≤ 6 * (finrank ℝ W : ℝ) * (finrank ℝ W + 1) * (2 * Real.log (2 + D / ε)) + 2 := by gcongr
      _ = _ := by ring
  · have hs := (excess_spec (β := B) (L := L) h.alpha_pos).1
    have hs' : excess α B L ≤ ε / D := max_le (by linarith) (by positivity)
    have he := erm_slack hε hD0 hs hs'
    have : excess α B L * R / (1 + excess α B L) ≤ excess α B L * D / (1 + excess α B L) :=
      by gcongr
    linarith

end
end Lemmata.PolyhedralPPAD.Performative.Oracle
