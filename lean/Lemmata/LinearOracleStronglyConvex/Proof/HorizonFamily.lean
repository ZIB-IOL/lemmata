module

public import Lemmata.LinearOracleStronglyConvex.Proof.HorizonFamilyDefs
public import Lemmata.LinearOracleStronglyConvex.Proof.LowerBound
public import Lemmata.LinearOracleStronglyConvex.Proof.Horizon
public import Mathlib.Tactic

@[expose] public section

/-! **`prop:horizon`, unconditional.** The per-horizon bound of `thm:lower` (`lower_bound`) is
now a theorem, so the mixing step of `horizon_lower_bound` applies to the actual lifted family:
one distribution `P = ∑ p_j 𝒟_{2^j}` over the instances of all horizons, fixed before `T`, on
which every method with call budget `T ≥ 1` has expected error at least
`3c₀/(8π²(2+log₂T)²) · L min{D²/(T+1)², (1-αD/2)³/(α²(T+1)⁴)}`. -/

namespace Lemmata.LinearOracleStronglyConvex.Proof
open MeasureTheory Lemmata.DistributionalLowerBounds.Proof
open scoped InnerProductSpace

instance : DiscreteMeasurableSpace HInst := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

section Padding
variable {Q A O Ω : Type}

lemma transcript_take (S : DeterministicAdaptiveStrategy Q A O) (orc : Ω → Q → A) (ω : Ω)
    {k T : ℕ} (h : k ≤ T) : (S.transcript orc ω T).take k = S.transcript orc ω k := by
  induction T with
  | zero =>
    have : k = 0 := by omega
    subst this; simp
  | succ T ih =>
    rcases Nat.lt_or_ge k (T + 1) with hk | hk
    · rw [DeterministicAdaptiveStrategy.transcript_succ,
        List.take_append_of_le_length (by simp; omega), ih (by omega)]
    · have : k = T + 1 := by omega
      subst this
      exact List.take_of_length_le (by simp)

/-- Padding: the same queries, output computed from the first `k` answers only. -/
def padStrategy (S : DeterministicAdaptiveStrategy Q A O) (k : ℕ) :
    DeterministicAdaptiveStrategy Q A O where
  nextQuery := S.nextQuery
  output h := S.output (h.take k)

lemma pad_transcript (S : DeterministicAdaptiveStrategy Q A O) (k : ℕ) (orc : Ω → Q → A) (ω : Ω)
    (t : ℕ) : (padStrategy S k).transcript orc ω t = S.transcript orc ω t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [DeterministicAdaptiveStrategy.transcript_succ, DeterministicAdaptiveStrategy.transcript_succ, ih]
    rfl

lemma pad_run (S : DeterministicAdaptiveStrategy Q A O) {k T : ℕ} (h : k ≤ T) (orc : Ω → Q → A)
    (ω : Ω) : (padStrategy S k).run orc ω T = S.run orc ω k := by
  simp only [DeterministicAdaptiveStrategy.run]
  rw [pad_transcript]
  exact congrArg S.output (transcript_take S orc ω h)

end Padding

variable {L μ α D : ℝ}

lemma shapeRoot_spec (hD : 0 < α * D) (hD2 : α * D < 2) (T : ℕ) :
    shapeRoot α D T ∈ Set.Ioo (0:ℝ) 1 ∧
    min (1 - α * D / 2) (α * D / 2 / (Real.sqrt 2 * hardC (linearProofDimension T))) / 2
        * (Real.sqrt 2 * hardC (linearProofDimension T)) * Real.sqrt (1 - shapeRoot α D T ^ 2)
      + (1 - min (1 - α * D / 2) (α * D / 2 / (Real.sqrt 2 * hardC (linearProofDimension T))) / 2)
        * shapeRoot α D T = α * D / 2 := by
  have hc : 0 < Real.sqrt 2 * hardC (linearProofDimension T) := by
    have := hardC_pos (linearProofDimension T); positivity
  have hex : ∃ b ∈ Set.Ioo (0:ℝ) 1,
      min (1 - α * D / 2) (α * D / 2 / (Real.sqrt 2 * hardC (linearProofDimension T))) / 2
        * (Real.sqrt 2 * hardC (linearProofDimension T)) * Real.sqrt (1 - b ^ 2)
      + (1 - min (1 - α * D / 2) (α * D / 2 / (Real.sqrt 2 * hardC (linearProofDimension T))) / 2)
        * b = α * D / 2 :=
    shape_exists (by linarith) (by linarith) hc
  have e : shapeRoot α D T = hex.choose := by simp only [shapeRoot]; exact dite_eq_left hex
  rw [e]; exact hex.choose_spec

lemma hEta_mem (hD : 0 < α * D) (hD2 : α * D < 2) (T : ℕ) : hEta α D T ∈ Set.Icc (0:ℝ) 1 := by
  have hc : 0 < Real.sqrt 2 * hardC (linearProofDimension T) := by
    have := hardC_pos (linearProofDimension T); positivity
  have h1 : 0 < min (1 - α * D / 2) (α * D / 2 / (Real.sqrt 2 * hardC (linearProofDimension T))) :=
    lt_min (by linarith) (div_pos (by linarith) hc)
  have h2 : min (1 - α * D / 2) (α * D / 2 / (Real.sqrt 2 * hardC (linearProofDimension T)))
      ≤ 1 - α * D / 2 := min_le_left _ _
  unfold hEta; constructor <;> linarith

/-- The canonical oracle is an exact linear minimization oracle with the zero rule. -/
lemma hLMO_exact (hα : 0 < α) (hD : 0 < α * D) (hD2 : α * D < 2) (T : ℕ)
    (π : Equiv.Perm (Fin (linearProofDimension T))) :
    (∀ P, hLMO α D T π P ∈ hBody α D T π ∧ ∀ y ∈ hBody α D T π,
      ⟪P, hLMO α D T π P⟫_ℝ ≤ ⟪P, y⟫_ℝ) ∧ hLMO α D T π 0 = 0 := by
  obtain ⟨hb, -⟩ := shapeRoot_spec hD hD2 T
  have h1b : 0 < 1 - shapeRoot α D T ^ 2 := by nlinarith [hb.1, hb.2]
  have ha : 0 < hA α D T := Real.sqrt_pos.2 h1b
  have hab : hA α D T ^ 2 + shapeRoot α D T ^ 2 = 1 := by
    unfold hA; rw [Real.sq_sqrt h1b.le]; ring
  have hη := hEta_mem hD hD2 T
  have hR : 0 ≤ 1 / α := by positivity
  have h0 : hLMO α D T π 0 = 0 := by simp [hLMO, liftAnswer]
  refine ⟨fun P => ?_, h0⟩
  by_cases hP : P = 0
  · subst hP
    rw [h0]
    refine ⟨?_, fun y _ => by simp⟩
    -- `0 = R(η·0 + (1-η)·0)` with `0 ∈ H_π` and `0 ∈ P_a`
    have hH : (0 : Lifted (linearProofDimension T)) ∈ hiddenSummand
        (permutedHardWeight (linearProofDimension T) π) (hA α D T) (shapeRoot α D T)
        (hardC (linearProofDimension T)) := by
      simp only [hiddenSummand, Set.mem_ofPred_eq, norm_zero]
      simp [hor, tco]; positivity
    have hPa : (0 : Lifted (linearProofDimension T)) ∈ publicSummand (linearProofDimension T) (hA α D T) := by
      simp only [publicSummand, Set.mem_ofPred_eq]
      have e1 : ∑ i, hor (0 : Lifted (linearProofDimension T)) i ^ 2 = 0 := by simp [hor]
      have e2 : tco (0 : Lifted (linearProofDimension T)) = 0 := by simp [tco]
      have e3 : zco (0 : Lifted (linearProofDimension T)) = 0 := by simp [zco]
      rw [e1, Real.sqrt_zero, zero_add, e2, e3]
      nlinarith [sq_nonneg (shapeRoot α D T)]
    exact ⟨0, ⟨0, hH, 0, hPa, by simp⟩, by simp⟩
  · exact liftAnswer_min π ha hb.1 hab hη hR P hP

lemma lintegral_hDist (T : ℕ) (g : HInst → ENNReal) :
    ∫⁻ x, g x ∂hDist T = ∑ π : Equiv.Perm (Fin (linearProofDimension T)),
      ENNReal.ofReal (1 / (Fintype.card (Equiv.Perm (Fin (linearProofDimension T))) : ℝ)) * g ⟨T, π⟩ := by
  unfold hDist
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

instance hDist_prob (T : ℕ) : IsProbabilityMeasure (hDist T) := by
  constructor
  simp only [hDist, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (0:ℝ) < Fintype.card (Equiv.Perm (Fin (linearProofDimension T))) := by
    exact_mod_cast Fintype.card_pos
  rw [ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_one, ENNReal.ofReal_natCast, one_div]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

set_option maxHeartbeats 4000000 in
/-- **`prop:horizon`, unconditional.** The mixture `P = ∑ p_j 𝒟_{2^j}` is a probability measure,
fixed before `T` and the method; every instance of every horizon has diameter exactly `D` and
largest strong convexity constant exactly `α` (the objective constants are
`lift_objective_constants`); and every method with call budget at most `T ≥ 1` satisfies
`eq:horizon`. -/
theorem horizon_family (hL : 0 < L) (hμ : 0 < μ) (hα : 0 < α) (hD : 0 < α * D) (hD2 : α * D < 2)
    {U : Type} [MeasurableSpace U] (ν : Measure U) [IsProbabilityMeasure ν]
    (m : LiftMethod L μ α D U) {T : ℕ} (hT : 1 ≤ T) (hm : m.budget ≤ T) :
    IsProbabilityMeasure (horizonMixture hDist) ∧
    (∀ x : HInst, Metric.diam (hBody α D x.1 x.2) = D ∧ Curved (hBody α D x.1 x.2) α ∧
      ∀ β, α < β → ¬ Curved (hBody α D x.1 x.2) β) ∧
    ENNReal.ofReal (3 * lowerConst / (8 * Real.pi ^ 2 * (2 + Real.logb 2 T) ^ 2) * L *
        min (D ^ 2 / ((T : ℝ) + 1) ^ 2) ((1 - α * D / 2) ^ 3 / (α ^ 2 * ((T : ℝ) + 1) ^ 4)))
      ≤ ∫⁻ x, liftErr ν m x ∂horizonMixture hDist := by
  refine ⟨horizon_mixture_prob hDist, fun x => ?_, ?_⟩
  · obtain ⟨hb, hshape⟩ := shapeRoot_spec hD hD2 x.1
    exact (hard_geometry x.1 x.2 hL.le hμ hα hD hD2 hb hshape).2
  refine horizon_lower_bound hDist (fun T m => m.budget ≤ T) (fun h1 h2 => le_trans h2 h1)
    (liftErr ν) (by unfold lowerConst; positivity) hL.le hD2 ?_ hT hm
  intro T' m' hm'
  -- the padded method makes exactly `T'` calls
  let S : U → DeterministicAdaptiveStrategy (LQuery (linearProofDimension T'))
      (LAnswer (linearProofDimension T')) (Lifted (linearProofDimension T')) :=
    fun u => padStrategy (m'.strat T' u) m'.budget
  have hrun : ∀ u π, (S u).run (liftedOracle L μ (hSM α D T') (hTc L μ α D T') (hLMO α D T')) π T'
      = (m'.strat T' u).run (liftedOracle L μ (hSM α D T') (hTc L μ α D T') (hLMO α D T')) π
        m'.budget := fun u π => pad_run _ hm' _ _
  obtain ⟨hb, hshape⟩ := shapeRoot_spec hD hD2 T'
  have hlb := lower_bound T' hL hμ hα hD hD2 hb hshape (hLMO α D T')
    (fun π => (hLMO_exact hα hD hD2 T' π).1) (fun π => (hLMO_exact hα hD hD2 T' π).2) ν S
    (fun u π => by
      have h := m'.feasible T' u π
      rw [← hrun u π] at h
      exact h)
    (fun π => by
      have h := m'.measurable T' π
      rw [show (fun u => (m'.strat T' u).run (liftedOracle L μ (hSM α D T') (hTc L μ α D T')
          (hLMO α D T')) π m'.budget) = (fun u => (S u).run (liftedOracle L μ (hSM α D T')
          (hTc L μ α D T') (hLMO α D T')) π T') from funext fun u => (hrun u π).symm] at h
      exact h)
  -- the per-instance error is nonnegative
  have hX0 : ∀ π, 0 ≤ ∫ u, (liftObjective L μ (hSM α D T') (hTc L μ α D T')
      ((m'.strat T' u).run (liftedOracle L μ (hSM α D T') (hTc L μ α D T') (hLMO α D T')) π
        m'.budget) - liftObjective L μ (hSM α D T') (hTc L μ α D T') (hStar α D T' π)) ∂ν := by
    intro π
    apply integral_nonneg
    intro u
    have hg := (hard_geometry T' π hL.le hμ hα hD hD2 hb hshape).1.2 _ (m'.feasible T' u π)
    exact le_trans (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)) hg
  rw [lintegral_hDist]
  simp only [liftErr]
  have hcard : (0:ℝ) < Fintype.card (Equiv.Perm (Fin (linearProofDimension T'))) := by
    exact_mod_cast Fintype.card_pos
  rw [show (∑ π : Equiv.Perm (Fin (linearProofDimension T')), ENNReal.ofReal (1 /
      (Fintype.card (Equiv.Perm (Fin (linearProofDimension T'))) : ℝ)) * ENNReal.ofReal (∫ u,
        (liftObjective L μ (hSM α D T') (hTc L μ α D T') ((m'.strat T' u).run (liftedOracle L μ
          (hSM α D T') (hTc L μ α D T') (hLMO α D T')) π m'.budget) - liftObjective L μ (hSM α D T')
          (hTc L μ α D T') (hStar α D T' π)) ∂ν))
      = ENNReal.ofReal ((FinitePMF.uniform _).expect (fun π => ∫ u,
        (liftObjective L μ (hSM α D T') (hTc L μ α D T') ((m'.strat T' u).run (liftedOracle L μ
          (hSM α D T') (hTc L μ α D T') (hLMO α D T')) π m'.budget) - liftObjective L μ (hSM α D T')
          (hTc L μ α D T') (hStar α D T' π)) ∂ν)) by
    rw [FinitePMF.expect, ENNReal.ofReal_sum_of_nonneg (fun π _ => mul_nonneg
      ((FinitePMF.uniform _).nonneg π) (hX0 π))]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [ENNReal.ofReal_mul ((FinitePMF.uniform _).nonneg π)]; rfl]
  apply ENNReal.ofReal_le_ofReal
  refine hlb.1.trans (le_of_eq ?_)
  congr 1; funext π; congr 1; funext u
  show liftObjective L μ (hSM α D T') (hTc L μ α D T') ((S u).run (liftedOracle L μ (hSM α D T')
      (hTc L μ α D T') (hLMO α D T')) π T') - liftObjective L μ (hSM α D T') (hTc L μ α D T')
      (hStar α D T' π) = _
  rw [hrun]

end Lemmata.LinearOracleStronglyConvex.Proof
