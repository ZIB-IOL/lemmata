module

public import Lemmata.LinearOracleStronglyConvex.Proof.EstimatorDefs

@[expose] public section

/-! The estimator in the new reduction need not belong to the original set.
Use posterior *mean* squared distance, not the old pointwise feasible-output
objective bound. Every history and every deficit below is from the actual run. -/
namespace Lemmata.LinearOracleStronglyConvex.Proof
open Lemmata.DistributionalLowerBounds.Proof

private theorem posterior_estimate {d : ℕ} (S : RankConstraint d) (hs : Nonempty S.Realizations)
    (hd : 0 < d) (y : Fin d → ℝ) (rho : ℝ) :
    rho^2 * hardC d^2 * (S.deficit hs)^2 / (48*(d:ℝ)^2) ≤
      uniformAverage (fun σ : FerrersPerm (S.reducedData hs) =>
        halfMSE rho ((S.ferrersEquiv hs).symm σ).val y) := by
  classical
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  let D := S.reducedData hs
  let X := fun σ : FerrersPerm D => halfMSE rho ((S.ferrersEquiv hs).symm σ).val y
  by_cases hm : 0 < S.remaining
  · have hp (σ : FerrersPerm D) :
        (1/2:ℝ)*∑ i, (y (S.rowEnum i) - rho*hardC d*Real.sqrt 2*
          (Real.sqrt (d:ℝ) - Real.sqrt (S.rank hs (σ.val i):ℝ)))^2 ≤ X σ := by
      simp_rw [← S.reduced_optimizerCoordinate hs rho σ]
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/2)
      rw [S.sum_free (fun i => (y i - optimizerPoint rho (hardTopWeight d)
        (permutedHardWeight d ((S.ferrersEquiv hs).symm σ).val) i)^2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    have hv := ferrers_conditional_error D hm (fun i => (S.rank hs i:ℝ)) hd'
      (fun _ => by positivity) (fun i => by exact_mod_cast S.rank_le hs i) (S.rank_gap hs)
      (fun i => y (S.rowEnum i)) X hp
    rw [← S.deficit_eq_sum hs] at hv
    have hmr : (0:ℝ) < S.remaining := by exact_mod_cast hm
    have hmd : (S.remaining:ℝ) ≤ d := by exact_mod_cast S.remaining_le
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (show 48*(S.remaining:ℝ)*d ≤ 48*(d:ℝ)^2 by nlinarith)).trans hv
  · rw [S.deficit_zero_of_remaining_zero hs (by omega)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div]
    unfold uniformAverage halfMSE
    positivity

/-- Lemma `lem:variance`, conditional on any fixed seed: expected half squared
error for the actual base oracle after T adaptive queries. The output is an
arbitrary function of the final transcript. No feasibility premise. -/
theorem estimator_half_error (T : ℕ)
    (s : DeterministicAdaptiveStrategy (PairedQuery (linearProofDimension T))
      (PairedAnswer (linearProofDimension T)) (Fin (linearProofDimension T) → ℝ)) :
    hardC (linearProofDimension T)^2 / (768*(linearProofDimension T : ℝ)^2) ≤
      (FinitePMF.uniform _).expect (fun π => halfMSE (hardRho T) π
        (s.run (concreteOracle (linearProofDimension T) (hardRho T)) π T)) := by
  classical
  let d := linearProofDimension T
  let ρ := hardRho T
  let O := concreteOracle d ρ
  let P := FinitePMF.uniform (Equiv.Perm (Fin d))
  let H := reachableHistoryOf s O T
  let loss := fun π => halfMSE ρ π (s.run O π T)
  let cond := fun h : ReachableHistory s O T =>
    let S := numericalTranscriptConstraint s h.val
    let hs := numericalPosterior_nonempty s ρ T h
    uniformAverage (fun σ : FerrersPerm (S.reducedData hs) =>
      halfMSE ρ ((S.ferrersEquiv hs).symm σ).val (s.output h.val))
  have hfiber (h : ReachableHistory s O T) : P.fiberContribution H loss h =
      (P.map H).weight h * cond h := by
    rw [numerical_uniform_reduced_posterior s ρ T h loss]
    apply congrArg (_ * ·)
    apply congrArg uniformAverage
    funext σ
    let π := ((numericalTranscriptConstraint s h.val).ferrersEquiv
        (numericalPosterior_nonempty s ρ T h)).symm σ
    have he := (reachable_numerical_constraint_iff s ρ T h π.val).mp π.property
    exact congrArg (halfMSE ρ π.val) (congrArg s.output (congrArg Subtype.val he))
  have hmean : P.expect (fun π => cond (H π)) = P.expect loss := by
    rw [← P.map_expect H cond, ← P.sum_fiberContribution H loss]
    exact Finset.sum_congr rfl (fun h _ => (hfiber h).symm)
  change _ ≤ P.expect loss
  rw [← hmean]
  let proc := (actualCertifiedStrategy s ρ T).toAdaptiveProcess
  apply adaptive_distributional_lower_bound_linear P (numericalDeficit s ρ T) _ T proc
    (hardRho_spec T).1 (hardRho_spec T).2
  · change P.expect (numericalDeficit s ρ 0) = _
    rw [show numericalDeficit s ρ 0 = (fun _ => initialDeficit d) by
      funext π; exact numericalDeficit_initial s ρ π]
    exact P.expect_const _
  · rfl
  · intro π
    apply posterior_estimate
    have := linearProofDimension_ge_three T; omega

/-- The estimation bound for an arbitrary target scale: after `T` adaptive queries to the original
oracle (with any objective parameter `ρo`), every transcript-measurable estimate `V` of the point
`ρt (w_d 𝟙 - w^π)` has expected half squared error at least `ρt² C² d²/3072`, `d = 64(T+1)`.
(`estimator_half_error` is the case `ρt = ρo = hardRho T` combined with `hardRho T ≥ 2/d²`.) -/
theorem estimator_half_error_gen (T : ℕ) (ρo ρt : ℝ)
    (s : DeterministicAdaptiveStrategy (PairedQuery (linearProofDimension T))
      (PairedAnswer (linearProofDimension T)) (Fin (linearProofDimension T) → ℝ)) :
    ρt^2 * hardC (linearProofDimension T)^2 * (linearProofDimension T : ℝ)^2 / 3072 ≤
      (FinitePMF.uniform _).expect (fun π => halfMSE ρt π
        (s.run (concreteOracle (linearProofDimension T) ρo) π T)) := by
  classical
  let d := linearProofDimension T
  let O := concreteOracle d ρo
  let P := FinitePMF.uniform (Equiv.Perm (Fin d))
  let H := reachableHistoryOf s O T
  let loss := fun π => halfMSE ρt π (s.run O π T)
  let cond := fun h : ReachableHistory s O T =>
    let S := numericalTranscriptConstraint s h.val
    let hs := numericalPosterior_nonempty s ρo T h
    uniformAverage (fun σ : FerrersPerm (S.reducedData hs) =>
      halfMSE ρt ((S.ferrersEquiv hs).symm σ).val (s.output h.val))
  have hfiber (h : ReachableHistory s O T) : P.fiberContribution H loss h =
      (P.map H).weight h * cond h := by
    rw [numerical_uniform_reduced_posterior s ρo T h loss]
    apply congrArg (_ * ·)
    apply congrArg uniformAverage
    funext σ
    let π := ((numericalTranscriptConstraint s h.val).ferrersEquiv
        (numericalPosterior_nonempty s ρo T h)).symm σ
    have he := (reachable_numerical_constraint_iff s ρo T h π.val).mp π.property
    exact congrArg (halfMSE ρt π.val) (congrArg s.output (congrArg Subtype.val he))
  have hmean : P.expect (fun π => cond (H π)) = P.expect loss := by
    rw [← P.map_expect H cond, ← P.sum_fiberContribution H loss]
    exact Finset.sum_congr rfl (fun h _ => (hfiber h).symm)
  change _ ≤ P.expect loss
  rw [← hmean]
  let proc := (actualCertifiedStrategy s ρo T).toAdaptiveProcess
  have hd3 : 3 ≤ d := linearProofDimension_ge_three T
  have hd : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have ht := proc.meanDeficit_telescope_linear
  have hzero : proc.meanDeficit 0 = initialDeficit d := by
    change P.expect (numericalDeficit s ρo 0) = _
    rw [show numericalDeficit s ρo 0 = (fun _ => initialDeficit d) by
      funext π; exact numericalDeficit_initial s ρo π]
    exact P.expect_const _
  have hfinal : proc.meanDeficit T = P.expect (numericalDeficit s ρo T) := rfl
  rw [hzero, hfinal] at ht
  have hDelta : (d:ℝ)^2 / 8 ≤ P.expect (numericalDeficit s ρo T) := by
    dsimp [initialDeficit] at ht
    have hdc : (d:ℝ) = 64 * ((T:ℝ) + 1) := linearProofDimension_cast T
    rw [hdc] at ht ⊢
    have hT : (0:ℝ) ≤ T := by positivity
    nlinarith [sq_nonneg (T:ℝ)]
  refine P.expected_loss_from_pointwise_deficit (numericalDeficit s ρo T) _ hd hDelta ?_
  intro π
  apply posterior_estimate
  omega

/-- `estimator_half_error_gen` for a seed-indexed method with integrable error. -/
theorem estimator_randomized_gen {U : Type} [MeasurableSpace U] (ν : MeasureTheory.Measure U)
    [MeasureTheory.IsProbabilityMeasure ν] (T : ℕ) (ρo ρt : ℝ)
    (s : U → DeterministicAdaptiveStrategy (PairedQuery (linearProofDimension T))
      (PairedAnswer (linearProofDimension T)) (Fin (linearProofDimension T) → ℝ))
    (hi : ∀ π, MeasureTheory.Integrable (fun u => halfMSE ρt π
      ((s u).run (concreteOracle (linearProofDimension T) ρo) π T)) ν) :
    ρt^2 * hardC (linearProofDimension T)^2 * (linearProofDimension T : ℝ)^2 / 3072 ≤
      (FinitePMF.uniform _).expect (fun π => ∫ u, halfMSE ρt π
        ((s u).run (concreteOracle (linearProofDimension T) ρo) π T) ∂ν) := by
  apply FinitePMF.integrate_seedwise_lower_bound _ ν _ hi
  exact fun u => estimator_half_error_gen T ρo ρt (s u)

/-- Integrable arbitrary-seed version, using the independent product law. In
the lifted application feasibility bounds the horizontal output and hence the
squared error. For unbounded estimators this real-integral statement requires
integrability; it does not silently assign a finite loss to divergent errors. -/
theorem estimator_randomized {U : Type} [MeasurableSpace U] (ν : MeasureTheory.Measure U)
    [MeasureTheory.IsProbabilityMeasure ν] (T : ℕ)
    (s : U → DeterministicAdaptiveStrategy (PairedQuery (linearProofDimension T))
      (PairedAnswer (linearProofDimension T)) (Fin (linearProofDimension T) → ℝ))
    (hi : ∀ π, MeasureTheory.Integrable (fun u => halfMSE (hardRho T) π
      ((s u).run (concreteOracle (linearProofDimension T) (hardRho T)) π T)) ν) :
    hardC (linearProofDimension T)^2 / (768*(linearProofDimension T:ℝ)^2) ≤
      (FinitePMF.uniform _).expect (fun π => ∫ u, halfMSE (hardRho T) π
        ((s u).run (concreteOracle (linearProofDimension T) (hardRho T)) π T) ∂ν) := by
  apply FinitePMF.integrate_seedwise_lower_bound _ ν _ hi
  exact fun u => estimator_half_error T (s u)
open MeasureTheory in
/-- The second inequality of `eq:variance`: `C²/(384 d²) ≥ 1/(768 d⁴)` for `d ≥ 2`. -/
theorem hardC_sq_bound {d : ℕ} (hd : 2 ≤ d) :
    1 / (768 * (d:ℝ) ^ 4) ≤ hardC d ^ 2 / (384 * (d:ℝ) ^ 2) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hpos : (0:ℝ) < (d:ℝ) ^ 2 + d + 2 := by positivity
  have hC : hardC d ^ 2 = 1 / ((d:ℝ) ^ 2 + d + 2) := by
    unfold hardC
    rw [inv_pow, Real.sq_sqrt hpos.le, one_div]
  rw [hC, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ ((d:ℝ) - 2) * ((d:ℝ) + 1) := mul_nonneg (by linarith) (by positivity)
  have h2 : 0 ≤ (d:ℝ) ^ 2 * (((d:ℝ) - 2) * ((d:ℝ) + 1)) := mul_nonneg (sq_nonneg _) h1
  nlinarith

open MeasureTheory in
/-- **`lem:variance` with the extended expectation.** For every seed-indexed method whose output
is (almost everywhere) measurable in the seed, the expected half squared error, taken in
`[0,∞]` so that no integrability is assumed, is at least `C²/(768 d²)`. -/
theorem estimator_randomized_ennreal {U : Type} [MeasurableSpace U] (ν : Measure U)
    [IsProbabilityMeasure ν] (T : ℕ)
    (s : U → DeterministicAdaptiveStrategy (PairedQuery (linearProofDimension T))
      (PairedAnswer (linearProofDimension T)) (Fin (linearProofDimension T) → ℝ))
    (hm : ∀ π, AEMeasurable (fun u =>
      (s u).run (concreteOracle (linearProofDimension T) (hardRho T)) π T) ν) :
    ENNReal.ofReal (hardC (linearProofDimension T) ^ 2 / (768 * (linearProofDimension T:ℝ) ^ 2)) ≤
      ∑ π, ENNReal.ofReal ((FinitePMF.uniform _).weight π) *
        ∫⁻ u, ENNReal.ofReal (halfMSE (hardRho T) π
          ((s u).run (concreteOracle (linearProofDimension T) (hardRho T)) π T)) ∂ν := by
  classical
  let F : Equiv.Perm (Fin (linearProofDimension T)) → U → ℝ := fun π u =>
    halfMSE (hardRho T) π ((s u).run (concreteOracle (linearProofDimension T) (hardRho T)) π T)
  have hF0 : ∀ π u, 0 ≤ F π u := fun π u => by
    simp only [F, halfMSE]; positivity
  have hcont : ∀ π : Equiv.Perm (Fin (linearProofDimension T)),
      Continuous (fun y : Fin (linearProofDimension T) → ℝ => halfMSE (hardRho T) π y) :=
    fun π => by unfold halfMSE; fun_prop
  have hmeas : ∀ π, AEStronglyMeasurable (F π) ν := fun π =>
    ((hcont π).measurable.comp_aemeasurable (hm π)).aestronglyMeasurable
  have hw : ∀ π, 0 < (FinitePMF.uniform (Equiv.Perm (Fin (linearProofDimension T)))).weight π :=
    fun π => by
    simp only [FinitePMF.uniform]; positivity
  by_cases hi : ∀ π, Integrable (F π) ν
  · have h := estimator_randomized ν T s hi
    calc ENNReal.ofReal (hardC (linearProofDimension T) ^ 2 / (768 * (linearProofDimension T:ℝ) ^ 2))
        ≤ ENNReal.ofReal ((FinitePMF.uniform _).expect (fun π => ∫ u, F π u ∂ν)) :=
          ENNReal.ofReal_le_ofReal h
      _ = ∑ π, ENNReal.ofReal ((FinitePMF.uniform _).weight π) * ENNReal.ofReal (∫ u, F π u ∂ν) := by
          unfold FinitePMF.expect
          rw [ENNReal.ofReal_sum_of_nonneg (fun π _ => mul_nonneg ((FinitePMF.uniform _).nonneg π)
            (integral_nonneg (hF0 π)))]
          exact Finset.sum_congr rfl fun π _ => ENNReal.ofReal_mul ((FinitePMF.uniform _).nonneg π)
      _ = ∑ π, ENNReal.ofReal ((FinitePMF.uniform _).weight π) * ∫⁻ u, ENNReal.ofReal (F π u) ∂ν := by
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [ofReal_integral_eq_lintegral_ofReal (hi π) (Filter.Eventually.of_forall (hF0 π))]
  · push Not at hi
    obtain ⟨π₀, hπ₀⟩ := hi
    have hinf : ∫⁻ u, ENNReal.ofReal (F π₀ u) ∂ν = ⊤ := by
      by_contra hfin
      apply hπ₀
      refine ⟨hmeas π₀, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (hF0 π₀))]
      exact lt_top_iff_ne_top.2 hfin
    have hterm : ENNReal.ofReal ((FinitePMF.uniform _).weight π₀) *
        ∫⁻ u, ENNReal.ofReal (F π₀ u) ∂ν = ⊤ := by
      rw [hinf, ENNReal.mul_top (by simpa using hw π₀)]
    have hle : ENNReal.ofReal ((FinitePMF.uniform _).weight π₀) * ∫⁻ u, ENNReal.ofReal (F π₀ u) ∂ν ≤
        ∑ π, ENNReal.ofReal ((FinitePMF.uniform _).weight π) * ∫⁻ u, ENNReal.ofReal (F π u) ∂ν :=
      Finset.single_le_sum (f := fun π => ENNReal.ofReal ((FinitePMF.uniform _).weight π) *
        ∫⁻ u, ENNReal.ofReal (F π u) ∂ν) (fun _ _ => zero_le) (Finset.mem_univ π₀)
    rw [hterm, top_le_iff] at hle
    exact le_top.trans_eq hle.symm

open MeasureTheory in
/-- **`lem:uc-variance` with the extended expectation.** For an arbitrary target scale `ρt` (and
any objective parameter `ρo` of the original oracle) and every seed-indexed method whose output is
(almost everywhere) measurable in the seed, the expected half squared error of estimating
`ρt (w_d 𝟙 - w^π)`, taken in `[0,∞]` so that no integrability is assumed, is at least
`ρt² C² d²/3072`. -/
theorem estimator_randomized_gen_ennreal {U : Type} [MeasurableSpace U] (ν : Measure U)
    [IsProbabilityMeasure ν] (T : ℕ) (ρo ρt : ℝ)
    (s : U → DeterministicAdaptiveStrategy (PairedQuery (linearProofDimension T))
      (PairedAnswer (linearProofDimension T)) (Fin (linearProofDimension T) → ℝ))
    (hm : ∀ π, AEMeasurable (fun u =>
      (s u).run (concreteOracle (linearProofDimension T) ρo) π T) ν) :
    ENNReal.ofReal (ρt ^ 2 * hardC (linearProofDimension T) ^ 2 * (linearProofDimension T:ℝ) ^ 2 / 3072) ≤
      ∑ π, ENNReal.ofReal ((FinitePMF.uniform _).weight π) *
        ∫⁻ u, ENNReal.ofReal (halfMSE ρt π
          ((s u).run (concreteOracle (linearProofDimension T) ρo) π T)) ∂ν := by
  classical
  let F : Equiv.Perm (Fin (linearProofDimension T)) → U → ℝ := fun π u =>
    halfMSE ρt π ((s u).run (concreteOracle (linearProofDimension T) ρo) π T)
  have hF0 : ∀ π u, 0 ≤ F π u := fun π u => by
    simp only [F, halfMSE]; positivity
  have hcont : ∀ π : Equiv.Perm (Fin (linearProofDimension T)),
      Continuous (fun y : Fin (linearProofDimension T) → ℝ => halfMSE ρt π y) :=
    fun π => by unfold halfMSE; fun_prop
  have hmeas : ∀ π, AEStronglyMeasurable (F π) ν := fun π =>
    ((hcont π).measurable.comp_aemeasurable (hm π)).aestronglyMeasurable
  have hw : ∀ π, 0 < (FinitePMF.uniform (Equiv.Perm (Fin (linearProofDimension T)))).weight π :=
    fun π => by
    simp only [FinitePMF.uniform]; positivity
  by_cases hi : ∀ π, Integrable (F π) ν
  · have h := estimator_randomized_gen ν T ρo ρt s hi
    calc ENNReal.ofReal (ρt ^ 2 * hardC (linearProofDimension T) ^ 2 * (linearProofDimension T:ℝ) ^ 2 / 3072)
        ≤ ENNReal.ofReal ((FinitePMF.uniform _).expect (fun π => ∫ u, F π u ∂ν)) :=
          ENNReal.ofReal_le_ofReal h
      _ = ∑ π, ENNReal.ofReal ((FinitePMF.uniform _).weight π) * ENNReal.ofReal (∫ u, F π u ∂ν) := by
          unfold FinitePMF.expect
          rw [ENNReal.ofReal_sum_of_nonneg (fun π _ => mul_nonneg ((FinitePMF.uniform _).nonneg π)
            (integral_nonneg (hF0 π)))]
          exact Finset.sum_congr rfl fun π _ => ENNReal.ofReal_mul ((FinitePMF.uniform _).nonneg π)
      _ = ∑ π, ENNReal.ofReal ((FinitePMF.uniform _).weight π) * ∫⁻ u, ENNReal.ofReal (F π u) ∂ν := by
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [ofReal_integral_eq_lintegral_ofReal (hi π) (Filter.Eventually.of_forall (hF0 π))]
  · push Not at hi
    obtain ⟨π₀, hπ₀⟩ := hi
    have hinf : ∫⁻ u, ENNReal.ofReal (F π₀ u) ∂ν = ⊤ := by
      by_contra hfin
      apply hπ₀
      refine ⟨hmeas π₀, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (hF0 π₀))]
      exact lt_top_iff_ne_top.2 hfin
    have hterm : ENNReal.ofReal ((FinitePMF.uniform _).weight π₀) *
        ∫⁻ u, ENNReal.ofReal (F π₀ u) ∂ν = ⊤ := by
      rw [hinf, ENNReal.mul_top (by simpa using hw π₀)]
    have hle : ENNReal.ofReal ((FinitePMF.uniform _).weight π₀) * ∫⁻ u, ENNReal.ofReal (F π₀ u) ∂ν ≤
        ∑ π, ENNReal.ofReal ((FinitePMF.uniform _).weight π) * ∫⁻ u, ENNReal.ofReal (F π u) ∂ν :=
      Finset.single_le_sum (f := fun π => ENNReal.ofReal ((FinitePMF.uniform _).weight π) *
        ∫⁻ u, ENNReal.ofReal (F π u) ∂ν) (fun _ _ => zero_le) (Finset.mem_univ π₀)
    rw [hterm, top_le_iff] at hle
    exact le_top.trans_eq hle.symm


end Lemmata.LinearOracleStronglyConvex.Proof
