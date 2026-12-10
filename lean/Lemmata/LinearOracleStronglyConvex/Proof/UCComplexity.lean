module

public import Lemmata.LinearOracleStronglyConvex.Proof.UCComplexityDefs
public import Lemmata.LinearOracleStronglyConvex.Proof.UCSolverTree
public import Lemmata.LinearOracleStronglyConvex.Proof.Complexity
public import Lemmata.LinearOracleStronglyConvex.Proof.UCUpper
public import Lemmata.LinearOracleStronglyConvex.Proof.TightLower
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Tactic

@[expose] public section

/-! **`cor:uc`: the oracle complexity on `(α, q)`-uniformly convex sets.**

Upper half: `ucSlidingSolve` as a deterministic method of the transcript model (`ucSolverMethod`,
via `UCSolverTree`), with the accuracy chosen from `T` so that the call bound of `uc_upper_bound`
is at most `T`; the logarithm is absorbed by `log x ≤ x^γ/γ`. Lower half: any valid randomized
method, restricted to the family of `uc_tight_lower_bound` transported to `ℝ^{128(T+1)+2}`
(`tInst`, admissible by `tInst_admissible`), is transferred to the lifted coordinates, and
`uc_tight_lower_bound` supplies a fixed member with large expected error. The two-sided rate is
then inverted for the minimum number of calls (`uc_matching_complexity`). -/

namespace Lemmata.LinearOracleStronglyConvex.Proof
open QTree MeasureTheory Lemmata.DistributionalLowerBounds.Proof
open Lemmata.FrankWolfe (IsUniformlyConvexSet)
open scoped InnerProductSpace Pointwise

/-! ### The upper half -/

/-- The deterministic method of `thm:uc` (i) with accuracy `ε`, as a strategy in every dimension:
it follows the query tree of `ucSlidingSolve` and returns the final point. -/
noncomputable def ucSolverMethod (L μ α q D ε : ℝ) : DetMethod where
  strat _ xin :=
    toStrategy ((ucSlidingSolveT xin L μ α q D ε).bind fun st => .done st.point) (0, 0) xin

lemma ucSolverMethod_out (L μ α q D ε : ℝ) {n : ℕ} (I : Inst n) {T : ℕ}
    (hT : (ucSlidingSolve (atomOf (I.oracle ())) (gradOf (I.oracle ())) I.xin L μ α q D ε).atoms +
      (ucSlidingSolve (atomOf (I.oracle ())) (gradOf (I.oracle ())) I.xin L μ α q D ε).grads ≤ T) :
    (ucSolverMethod L μ α q D ε).out T I =
      (ucSlidingSolve (atomOf (I.oracle ())) (gradOf (I.oracle ())) I.xin L μ α q D ε).point := by
  have hs := ucSlidingSolveT_spec (I.oracle ()) I.xin L μ α q D ε
  unfold DetMethod.out ucSolverMethod
  rw [toStrategy_run _ _ _ _ _ (by rw [calls_bind, hs.2, calls_done, add_zero]; exact hT),
    eval_bind, hs.1, eval_done]

lemma ucUpperK_nonneg {q α D : ℝ} (hα : 0 < α) (hq : 2 ≤ q) (hD : 0 < D) :
    0 ≤ ucUpperK q α D := by
  have hχm : 0 ≤ ucChiMax q α D := by unfold ucChiMax; positivity
  unfold ucUpperK
  exact mul_nonneg (ucInnerK_nonneg hq hD hχm)
    (div_nonneg (by norm_num) (div_nonneg (by linarith) (by linarith)))

/-- **Upper half of `cor:uc`.** With `γ = (q-1)/(q+2)` and `p = 1/γ`, for every
`T ≥ 15 + 16κ/γ` the deterministic method `ucSolverMethod` with accuracy
`ε_T = (2κ(4/γ + Cκ^γ))^p · LD²/(T+1)^p`, `C = ucUpperK q α D`, makes at most `T` calls and has
error at most `ε_T` on every admissible instance in every dimension. -/
theorem VTdet_uc_upper {L μ α q D : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hα : 0 < α) (hq : 2 ≤ q)
    (hD : 0 < D) {T : ℕ} (hT : 15 + 16 * (L / μ) / ((q - 1) / (q + 2)) ≤ (T:ℝ)) :
    VTdet (UCAdmissible L μ α q D) T ≤ ENNReal.ofReal
      ((2 * (L / μ) * (4 / ((q - 1) / (q + 2)) + ucUpperK q α D * (L / μ) ^ ((q - 1) / (q + 2))))
          ^ ((q + 2) / (q - 1)) * (L * D ^ 2) / ((T:ℝ) + 1) ^ ((q + 2) / (q - 1))) := by
  have hL : 0 < L := hμ.trans_le hμL
  have hq1 : 0 < q - 1 := by linarith
  have hq2 : 0 < q + 2 := by linarith
  set κ := L / μ with hκ
  set γ := (q - 1) / (q + 2) with hγ
  set p := (q + 2) / (q - 1) with hp
  set C := ucUpperK q α D with hC
  have hκ0 : 0 < κ := div_pos hL hμ
  have hγ0 : 0 < γ := div_pos hq1 hq2
  have hγ1 : γ ≤ 1 := by rw [hγ, div_le_one hq2]; linarith
  have hp0 : 0 < p := div_pos hq2 hq1
  have hpγ : p * γ = 1 := by rw [hp, hγ]; field_simp
  have hC0 : 0 ≤ C := ucUpperK_nonneg hα hq hD
  have hκγ : 0 < κ ^ γ := Real.rpow_pos_of_pos hκ0 _
  set A := κ * (4 / γ + C * κ ^ γ) with hA
  have hA0 : 0 < A :=
    mul_pos hκ0 (add_pos_of_pos_of_nonneg (div_pos (by norm_num) hγ0) (mul_nonneg hC0 hκγ.le))
  have h2A : 2 * κ * (4 / γ + C * κ ^ γ) = 2 * A := by rw [hA]; ring
  rw [h2A]
  have hT1 : (0:ℝ) < (T:ℝ) + 1 := by positivity
  set ε := (2 * A) ^ p * (L * D ^ 2) / ((T:ℝ) + 1) ^ p with hεdef
  have h2Ap : 0 < (2 * A) ^ p := Real.rpow_pos_of_pos (by positivity) _
  have hT1p : 0 < ((T:ℝ) + 1) ^ p := Real.rpow_pos_of_pos hT1 _
  have hε : 0 < ε := by rw [hεdef]; positivity
  set W := ((T:ℝ) + 1) / (2 * A) with hW
  have hW0 : 0 < W := by rw [hW]; positivity
  -- the ratio `LD²/ε` and its `γ`-th power
  have hX : L * D ^ 2 / ε = W ^ p := by
    rw [hW, Real.div_rpow hT1.le (by positivity), hεdef]; field_simp
  have hXγ : (L * D ^ 2 / ε) ^ γ = W := by
    rw [hX, ← Real.rpow_mul hW0.le, hpγ, Real.rpow_one]
  have hX0 : 0 < L * D ^ 2 / ε := by positivity
  -- the logarithm is at most `(2 + W)/γ`
  have hlog : Real.log (2 + L * D ^ 2 / ε) ≤ (2 + W) / γ := by
    have h1 := Real.log_le_rpow_div (show (0:ℝ) ≤ 2 + L * D ^ 2 / ε by positivity) hγ0
    have h2 := Real.rpow_add_le_add_rpow (show (0:ℝ) ≤ 2 by norm_num) hX0.le hγ0.le hγ1
    have h3 : (2:ℝ) ^ γ ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) hγ1
      rwa [Real.rpow_one] at this
    rw [hXγ] at h2
    exact h1.trans (div_le_div_of_nonneg_right (by linarith) hγ0.le)
  -- the call bound of the method is at most `T`
  have hbudget : 7 + 4 * κ * Real.log (2 + L * D ^ 2 / ε) +
      C * κ * (κ * (L * D ^ 2 / ε)) ^ γ ≤ T := by
    rw [Real.mul_rpow hκ0.le hX0.le, hXγ]
    have hAW : A * W = ((T:ℝ) + 1) / 2 := by rw [hW]; field_simp
    have h1 : 4 * κ * Real.log (2 + L * D ^ 2 / ε) ≤ 4 * κ * ((2 + W) / γ) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    have h2 : 7 + 4 * κ * ((2 + W) / γ) + C * κ * (κ ^ γ * W) = 7 + 8 * κ / γ + A * W := by
      rw [hA]; field_simp; ring
    have h3 : 16 * κ / γ = 2 * (8 * κ / γ) := by ring
    linarith
  have key : ∀ (n : ℕ) (I : Inst n), UCAdmissible L μ α q D I →
      (ucSolverMethod L μ α q D ε).out T I ∈ I.S ∧
        I.err ((ucSolverMethod L μ α q D ε).out T I) ≤ ENNReal.ofReal ε := by
    intro n I hI
    obtain ⟨hg, hLip, hlow, hK, hc, hs, hdiam, hlmo, hx⟩ := hI
    have ho : SupportOracle I.S (atomOf (I.oracle ())) := by
      intro P
      refine ⟨(hlmo (-P)).1, fun z hz => ?_⟩
      have := (hlmo (-P)).2 z hz
      simp only [inner_neg_left] at this
      show ⟪P, z⟫_ℝ ≤ ⟪P, I.lmo (-P)⟫_ℝ
      linarith
    obtain ⟨hmem, hopt, hcount, -⟩ := uc_upper_bound I.f (gradOf (I.oracle ()))
      (atomOf (I.oracle ())) hμ hμL hα hq hD hε hg hLip hlow hK hc hs hdiam ho I.xin hx
    have hcalls :
        (ucSlidingSolve (atomOf (I.oracle ())) (gradOf (I.oracle ())) I.xin L μ α q D ε).atoms +
        (ucSlidingSolve (atomOf (I.oracle ())) (gradOf (I.oracle ())) I.xin L μ α q D ε).grads
          ≤ T := by
      have : ((ucSlidingSolve (atomOf (I.oracle ())) (gradOf (I.oracle ())) I.xin L μ α q D
            ε).atoms : ℝ) +
          (ucSlidingSolve (atomOf (I.oracle ())) (gradOf (I.oracle ())) I.xin L μ α q D ε).grads
            ≤ T := hcount.trans hbudget
      exact_mod_cast this
    rw [ucSolverMethod_out L μ α q D ε I hcalls]
    refine ⟨hmem, iSup₂_le fun z hz => ENNReal.ofReal_le_ofReal ?_⟩
    linarith [hopt z hz]
  refine iInf_le_of_le (ucSolverMethod L μ α q D ε)
    (iInf_le_of_le (fun n I hI => (key n I hI).1) ?_)
  exact iSup_le fun n => iSup_le fun I => iSup_le fun hI => (key n I hI).2

/-- With at least two calls, one gradient and the atom in its direction leave error at most
`LD²/2` on every instance of the class. -/
theorem VTdet_uc_upper_two {L μ α q D : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) {T : ℕ} (hT : 2 ≤ T) :
    VTdet (UCAdmissible L μ α q D) T ≤ ENNReal.ofReal (L * D ^ 2 / 2) := by
  have key : ∀ (n : ℕ) (I : Inst n), UCAdmissible L μ α q D I →
      twoCallMethod.out T I ∈ I.S ∧
        I.err (twoCallMethod.out T I) ≤ ENNReal.ofReal (L * D ^ 2 / 2) := by
    intro n I hI
    obtain ⟨hg, hLip, hlow, hK, hc, hs, hdiam, hlmo, hx⟩ := hI
    rw [twoCallMethod_out I hT]
    refine ⟨(hlmo _).1, iSup₂_le fun z hz => ENNReal.ofReal_le_ofReal ?_⟩
    have hup := smooth_model I.f I.g hg hLip I.xin (I.lmo (I.g I.xin))
    have hlo := hlow I.xin z
    have hmin := (hlmo (I.g I.xin)).2 z hz
    have hd : ‖I.lmo (I.g I.xin) - I.xin‖ ≤ D := by
      have := Metric.dist_le_diam_of_mem hK.isBounded (hlmo (I.g I.xin)).1 hx
      rwa [dist_eq_norm, hdiam] at this
    unfold model at hup hlo
    have h1 : ⟪I.g I.xin, I.lmo (I.g I.xin) - I.xin⟫_ℝ ≤ ⟪I.g I.xin, z - I.xin⟫_ℝ := by
      rw [inner_sub_right, inner_sub_right]; linarith
    have h2 : 0 ≤ μ / 2 * ‖z - I.xin‖ ^ 2 := by positivity
    have hL : 0 ≤ L := hμ.le.trans hμL
    have h3 : L / 2 * ‖I.lmo (I.g I.xin) - I.xin‖ ^ 2 ≤ L / 2 * D ^ 2 := by
      have : ‖I.lmo (I.g I.xin) - I.xin‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
      exact mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  refine iInf_le_of_le twoCallMethod (iInf_le_of_le (fun n I hI => (key n I hI).1) ?_)
  exact iSup_le fun n => iSup_le fun I => iSup_le fun hI => (key n I hI).2

/-! ### The family of the lower bound as instances in `ℝ^{128(T+1)+2}`

The sets, scales, optimizer and canonical oracle of the family (`tightBody`, `tightStar`,
`tightLMO`, …) are defined in `TightDefs`. -/

section TightFamily
variable (L μ α q D : ℝ) (T : ℕ)

/-- The instance in `ℝ^{128(T+1)+2}` with the canonical oracle and the common feasible start
`(0, t₀, 0)`. -/
noncomputable def tightInst (π : Equiv.Perm (Fin (tightDim T))) : Inst (tightDim T + 2) where
  f x := liftObjective L μ (tightSM α q D T) (tightTc L μ α q D T) ((liftEquiv _).symm x)
  g x := liftEquiv _ (liftGrad L μ (tightSM α q D T) (tightTc L μ α q D T) ((liftEquiv _).symm x))
  S := liftEquiv _ '' tightBody α q D T π
  lmo p := liftEquiv _ (tightLMO α q D T π ((liftEquiv _).symm p))
  xin := liftEquiv _ (mkL 0 (tightT0 α q D T) 0)

end TightFamily

section TightFacts
variable {L μ α q D : ℝ}

lemma tight_params (hα : 0 < α) (hD : 0 < D) (T : ℕ) :
    0 < tightR α q D T ∧ tightEta α q D T ∈ Set.Icc (0:ℝ) 1 := by
  have hm0 : 0 < T + 2 := by omega
  set ζ := tightZeta (tightDim T) (T + 2) with hζdef
  have hζ : 0 < ζ := tightZeta_pos _ hm0
  have h6 : (0:ℝ) < Real.sqrt 6 := by positivity
  have hC' : 0 < 2*ζ/Real.sqrt 6 := by positivity
  have h6C' : Real.sqrt 6 * (2*ζ/Real.sqrt 6) = 2*ζ := by field_simp
  have hRH : 0 < tightRH α q D T := ucRH_pos (q := q) (by positivity) hD hC'
  have hRHle : tightRH α q D T ≤ D/(2*Real.sqrt 6*(2*ζ/Real.sqrt 6)) := min_le_right _ _
  have hζRH : 2*ζ*tightRH α q D T ≤ D/2 := by
    have e : D/(2*Real.sqrt 6*(2*ζ/Real.sqrt 6)) = D/(4*ζ) := by
      rw [mul_assoc, h6C']; ring_nf
    rw [e] at hRHle
    calc 2*ζ*tightRH α q D T ≤ 2*ζ*(D/(4*ζ)) := mul_le_mul_of_nonneg_left hRHle (by positivity)
      _ = D/2 := by field_simp; ring
  have hRP : D/2 ≤ tightRP α q D T := by unfold tightRP; linarith
  have hR : 0 < tightR α q D T := by unfold tightR; linarith
  refine ⟨hR, ?_, ?_⟩
  · unfold tightEta; exact (div_pos hRH hR).le
  · unfold tightEta; rw [div_le_one hR]; unfold tightR; linarith

lemma sqrt3_facts : (0:ℝ) < Real.sqrt 3/2 ∧ (Real.sqrt 3/2)^2 + ((1:ℝ)/2)^2 = 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma isCompact_hiddenSummandZ {d : ℕ} {w : Fin d → ℝ} {a b c C : ℝ} (hw : ∀ i, 0 ≤ w i)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : IsCompact (hiddenSummandZ w a b c C) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · apply isClosed_le _ continuous_const
    have := fun i : Fin d => continuous_hor (d := d) i
    have ht := continuous_tco (d := d)
    have hz := continuous_zco (d := d)
    fun_prop
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨Real.sqrt (2 * a ^ 2 * C ^ 2), fun y hy => ?_⟩
    have h1 : 0 ≤ 2 * a * ∑ i, w i * |hor y i| :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (abs_nonneg _))
    have h2 : 0 ≤ 2 * b * |tco y| := by positivity
    have h3 : 0 ≤ 2 * c * |zco y| := by positivity
    have hy' : ‖y‖ ^ 2 ≤ 2 * a ^ 2 * C ^ 2 := by
      simp only [hiddenSummandZ, Set.mem_ofPred_eq] at hy; linarith
    exact Real.le_sqrt_of_sq_le hy'

lemma isCompact_liftedBodyZ {d : ℕ} {w : Fin d → ℝ} {a b c C η R : ℝ} (hw : ∀ i, 0 ≤ w i)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : IsCompact (liftedBodyZ w a b c C η R) := by
  unfold liftedBodyZ
  rw [mixSet_eq_image, ← Set.image_smul]
  exact (((isCompact_hiddenSummandZ hw ha hb hc).prod (isCompact_publicSummand ha)).image
    (by fun_prop)).image (continuous_const_smul R)

lemma zero_mem_hiddenSummandZ {d : ℕ} (w : Fin d → ℝ) (a b c C : ℝ) :
    (0 : Lifted d) ∈ hiddenSummandZ w a b c C := by
  simp only [hiddenSummandZ, Set.mem_ofPred_eq, norm_zero]
  simp [hor, tco, zco]; positivity

lemma start_mem_liftedBodyZ {d : ℕ} {w : Fin d → ℝ} {a b c C η R : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    mkL 0 (R * (1 - η) * b) 0 ∈ liftedBodyZ w a b c C η R := by
  have hP : mkL 0 b 0 ∈ publicSummand d a := by
    simp only [publicSummand, Set.mem_ofPred_eq, hor_mkL, tco_mkL, zco_mkL]
    simp; nlinarith
  refine ⟨η • (0 : Lifted d) + (1 - η) • mkL 0 b 0,
    ⟨0, zero_mem_hiddenSummandZ w a b c C, mkL 0 b 0, hP, rfl⟩, ?_⟩
  apply lifted_ext
  · intro i; simp [hor, mkL]
  · simp [tco, mkL]; ring
  · simp [zco, mkL]

lemma uc_image {F G : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (e : F ≃ₗᵢ[ℝ] G) {S : Set F} {α q : ℝ}
    (h : IsUniformlyConvexSet S α q) : IsUniformlyConvexSet (e '' S) α q := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ θ hθ z hz
  refine ⟨θ • x + (1 - θ) • y + (θ * (1 - θ) * α * ‖x - y‖ ^ q) • e.symm z,
    h x hx y hy θ hθ (e.symm z) (by rw [LinearIsometryEquiv.norm_map]; exact hz), ?_⟩
  have hn : ‖e x - e y‖ = ‖x - y‖ := by rw [← map_sub, e.norm_map]
  rw [hn]; simp

lemma mem_tightFound (T : ℕ) (π : Equiv.Perm (Fin (tightDim T))) (i : Fin (tightDim T)) :
    i ∈ tightFound T π ↔ (π i).val + 1 < T + 2 := by
  simp [tightFound]

/-- The canonical oracle is an exact linear minimization oracle with the zero rule. -/
lemma tightLMO_exact (hα : 0 < α) (hD : 0 < D) (T : ℕ) (π : Equiv.Perm (Fin (tightDim T))) :
    (∀ P, tightLMO α q D T π P ∈ tightBody α q D T π ∧ ∀ y ∈ tightBody α q D T π,
      ⟪P, tightLMO α q D T π P⟫_ℝ ≤ ⟪P, y⟫_ℝ) ∧ tightLMO α q D T π 0 = 0 := by
  obtain ⟨hR, hη⟩ := tight_params (q := q) hα hD T
  obtain ⟨ha, hab⟩ := sqrt3_facts
  have hc : 0 ≤ tightCz (tightDim T) (T + 2) := (tightCz_pos _ (by omega)).le
  have h0 : tightLMO α q D T π 0 = 0 := by simp [tightLMO, liftAnswerZ]
  refine ⟨fun P => ?_, h0⟩
  by_cases hP : P = 0
  · subst hP
    rw [h0]
    refine ⟨?_, fun y _ => by simp⟩
    have hPa : (0 : Lifted (tightDim T)) ∈ publicSummand (tightDim T) (Real.sqrt 3/2) := by
      simp only [publicSummand, Set.mem_ofPred_eq]
      have e1 : ∑ i, hor (0 : Lifted (tightDim T)) i ^ 2 = 0 := by simp [hor]
      have e2 : tco (0 : Lifted (tightDim T)) = 0 := by simp [tco]
      have e3 : zco (0 : Lifted (tightDim T)) = 0 := by simp [zco]
      rw [e1, Real.sqrt_zero, zero_add, e2, e3]
      nlinarith
    exact ⟨0, ⟨0, zero_mem_hiddenSummandZ _ _ _ _ _, 0, hPa, by simp⟩, by simp⟩
  · exact liftAnswerZ_min π ha (by norm_num) hc hab hη hR.le (tightFound T π)
      (mem_tightFound T π) P hP

lemma tightInst_admissible (hμ : 0 < μ) (hμL : μ ≤ L) (hα : 0 < α) (hq : 2 ≤ q) (hD : 0 < D)
    (hsmall : 2 ^ q * α * D ^ (q - 1) ≤ 1) (T : ℕ) (π : Equiv.Perm (Fin (tightDim T))) :
    UCAdmissible L μ α q D (tightInst L μ α q D T π) := by
  set e := liftEquiv (tightDim T) with he_def
  have hd : 0 < tightDim T := by rw [tightDim_eq]; omega
  have hL : 0 < L := hμ.trans_le hμL
  obtain ⟨hR, hη⟩ := tight_params (q := q) hα hD T
  obtain ⟨ha, hab⟩ := sqrt3_facts
  have hc : 0 ≤ tightCz (tightDim T) (T + 2) := (tightCz_pos _ (by omega)).le
  obtain ⟨hconv, huc, hdiam, -, -⟩ := (uc_tight_lower_bound T hL hμ hα hq hD hsmall).1 π
  obtain ⟨hgrad, hLip, hsc, -, -⟩ := lift_objective_constants (c := tightSM α q D T)
    (tc := tightTc L μ α q D T) hd hμ hμL
  have hlmo := (tightLMO_exact (q := q) hα hD T π).1
  have hgf : ∀ x z : Rn (tightDim T + 2),
      ‖(tightInst L μ α q D T π).g x - (tightInst L μ α q D T π).g z‖ =
      ‖liftGrad L μ (tightSM α q D T) (tightTc L μ α q D T) (e.symm x) -
        liftGrad L μ (tightSM α q D T) (tightTc L μ α q D T) (e.symm z)‖ := by
    intro x z; simp only [tightInst]; rw [← map_sub, LinearIsometryEquiv.norm_map]
  have hmodel : ∀ (ν : ℝ) (x z : Rn (tightDim T + 2)),
      model (tightInst L μ α q D T π).f (tightInst L μ α q D T π).g ν x z =
        model (liftObjective L μ (tightSM α q D T) (tightTc L μ α q D T))
          (liftGrad L μ (tightSM α q D T) (tightTc L μ α q D T)) ν (e.symm x) (e.symm z) := by
    intro ν x z
    simp only [model, tightInst]
    rw [← e.inner_map_map, map_sub, e.apply_symm_apply, e.apply_symm_apply, ← map_sub,
      LinearIsometryEquiv.norm_map]
  refine ⟨fun x => ?_, fun x z => ?_, fun x z => ?_, ?_, ?_, ?_, ?_, fun p => ?_, ?_⟩
  · apply hasGradientAt_of_quadratic_bound (C := L / 2)
    intro v
    simp only [tightInst]
    rw [map_add, liftObjective_expand (e.symm x) (e.symm x + e.symm v),
      show ⟪e (liftGrad L μ (tightSM α q D T) (tightTc L μ α q D T) (e.symm x)), v⟫_ℝ =
        ⟪liftGrad L μ (tightSM α q D T) (tightTc L μ α q D T) (e.symm x), e.symm v⟫_ℝ by
          rw [← e.inner_map_map, e.apply_symm_apply], add_sub_cancel_left]
    obtain ⟨h0, h1⟩ := liftObjective_quad_le (e.symm v) (L := L) hμ.le hμL
    rw [← LinearIsometryEquiv.norm_map e.symm v]
    rw [show ∀ a b c : ℝ, a + b + c - a - b = c by intros; ring, abs_of_nonneg h0]
    exact h1
  · rw [hgf, ← LinearIsometryEquiv.norm_map e.symm (x - z), map_sub]; exact hLip _ _
  · rw [hmodel]; exact hsc _ _
  · exact (isCompact_liftedBodyZ (fun i => truncWeight_nonneg _ _ π i) ha.le (by norm_num)
      hc).image e.continuous
  · exact hconv.is_linear_image e.toLinearEquiv.isLinear
  · exact uc_image e huc
  · show Metric.diam (e '' tightBody α q D T π) = D
    rw [e.isometry.diam_image]; exact hdiam
  · obtain ⟨hm, hmin⟩ := hlmo (e.symm p)
    refine ⟨⟨_, hm, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    show ⟪p, e (tightLMO α q D T π (e.symm p))⟫_ℝ ≤ ⟪p, e y⟫_ℝ
    rw [← e.apply_symm_apply p, e.inner_map_map, e.inner_map_map, e.symm_apply_apply]
    exact hmin y hy
  · exact ⟨_, start_mem_liftedBodyZ hab, rfl⟩

end TightFacts

set_option maxHeartbeats 4000000 in
/-- **Lower half of `cor:uc`** (all `T`): every randomized method that is feasible and measurable
on the class has error at least the rate of `thm:uc` (ii) on one of its instances, namely a fixed
member of the family of `uc_tight_lower_bound` in `ℝ^{128(T+1)+2}`. -/
theorem VTrand_uc_lower {L μ α q D : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hα : 0 < α) (hq : 2 ≤ q)
    (hD : 0 < D) (hsmall : 2 ^ q * α * D ^ (q - 1) ≤ 1) (T : ℕ) :
    ENNReal.ofReal (ucTightRate q α D L T) ≤ VTrand (UCAdmissible L μ α q D) T := by
  have hL : 0 < L := hμ.trans_le hμL
  refine le_iInf fun m => le_iInf fun hm => ?_
  set e := liftEquiv (tightDim T) with he_def
  let S : m.U → DeterministicAdaptiveStrategy (LQuery (tightDim T))
      (LAnswer (tightDim T)) (Lifted (tightDim T)) := fun u =>
    transferStrategy (m.strat (tightDim T + 2) (e (mkL 0 (tightT0 α q D T) 0)) u)
      (fun Q => (e.symm Q.1, e.symm Q.2)) (fun _ a => (a.1, e a.2.1, e a.2.2)) e.symm
  have hrun : ∀ u π, (S u).run (liftedOracle L μ (tightSM α q D T) (tightTc L μ α q D T)
      (tightLMO α q D T)) π T = e.symm (m.out T (tightInst L μ α q D T π) u) := by
    intro u π
    rw [transfer_run (m.strat (tightDim T + 2) (e (mkL 0 (tightT0 α q D T) 0)) u)
      (fun Q => (e.symm Q.1, e.symm Q.2)) (fun _ a => (a.1, e a.2.1, e a.2.2)) e.symm
      (fun π' => (tightInst L μ α q D T π').oracle ())
      (liftedOracle L μ (tightSM α q D T) (tightTc L μ α q D T) (tightLMO α q D T))
      (fun π' Q => rfl) π T]
    unfold RandMethod.out
    exact congrArg e.symm (run_congr (m.strat (tightDim T + 2) (e (mkL 0 (tightT0 α q D T) 0)) u)
      (fun π' => (tightInst L μ α q D T π').oracle ()) π (tightInst L μ α q D T π).oracle () rfl T)
  have hadm := fun π => tightInst_admissible hμ hμL hα hq hD hsmall T π
  have hfeas0 : ∀ u π, e.symm (m.out T (tightInst L μ α q D T π) u) ∈ tightBody α q D T π := by
    intro u π
    obtain ⟨y, hy, hye⟩ := (hm _ _ (hadm π)).1 u
    rw [← hye, e.symm_apply_apply]; exact hy
  obtain ⟨hgeom, hbound⟩ := uc_tight_lower_bound T hL hμ hα hq hD hsmall
  have hlb := hbound (tightLMO α q D T) (fun π => (tightLMO_exact (q := q) hα hD T π).1)
    (fun π => (tightLMO_exact (q := q) hα hD T π).2) m.ν S
    (fun u π => by
      have h := hfeas0 u π
      rw [← hrun u π] at h
      exact h)
    (fun π => by
      have h : Measurable fun u => e.symm (m.out T (tightInst L μ α q D T π) u) :=
        e.symm.continuous.measurable.comp (hm _ _ (hadm π)).2
      rw [show (fun u => e.symm (m.out T (tightInst L μ α q D T π) u)) = (fun u => (S u).run
          (liftedOracle L μ (tightSM α q D T) (tightTc L μ α q D T) (tightLMO α q D T)) π T) from
        funext fun u => (hrun u π).symm] at h
      exact h)
  obtain ⟨π, hπ⟩ := hlb.2
  have hπ' : ucTightRate q α D L T ≤ ∫ u, (liftObjective L μ (tightSM α q D T)
      (tightTc L μ α q D T) (e.symm (m.out T (tightInst L μ α q D T π) u)) -
        liftObjective L μ (tightSM α q D T) (tightTc L μ α q D T) (tightStar α q D T π)) ∂m.ν := by
    refine hπ.trans (le_of_eq ?_)
    congr 1; funext u
    show liftObjective L μ (tightSM α q D T) (tightTc L μ α q D T) ((S u).run (liftedOracle L μ
        (tightSM α q D T) (tightTc L μ α q D T) (tightLMO α q D T)) π T) -
        liftObjective L μ (tightSM α q D T) (tightTc L μ α q D T) (tightStar α q D T π) = _
    rw [hrun]
  obtain ⟨-, -, -, hstar, hmin⟩ := hgeom π
  have hnn : ∀ u, 0 ≤ liftObjective L μ (tightSM α q D T) (tightTc L μ α q D T)
      (e.symm (m.out T (tightInst L μ α q D T π) u)) -
        liftObjective L μ (tightSM α q D T) (tightTc L μ α q D T) (tightStar α q D T π) :=
    fun u => sub_nonneg.2 (hmin _ (hfeas0 u π))
  refine le_iSup_of_le (tightDim T + 2) (le_iSup_of_le (tightInst L μ α q D T π)
    (le_iSup_of_le (hadm π) ?_))
  calc ENNReal.ofReal (ucTightRate q α D L T)
      ≤ ENNReal.ofReal (∫ u, (liftObjective L μ (tightSM α q D T) (tightTc L μ α q D T)
          (e.symm (m.out T (tightInst L μ α q D T π) u)) -
            liftObjective L μ (tightSM α q D T) (tightTc L μ α q D T) (tightStar α q D T π)) ∂m.ν) :=
        ENNReal.ofReal_le_ofReal hπ'
    _ ≤ ∫⁻ u, ENNReal.ofReal (liftObjective L μ (tightSM α q D T) (tightTc L μ α q D T)
          (e.symm (m.out T (tightInst L μ α q D T π) u)) -
            liftObjective L μ (tightSM α q D T) (tightTc L μ α q D T) (tightStar α q D T π)) ∂m.ν :=
        ofReal_integral_le_lintegral m.ν hnn
    _ ≤ ∫⁻ u, (tightInst L μ α q D T π).err (m.out T (tightInst L μ α q D T π) u) ∂m.ν := by
        refine lintegral_mono fun u => ?_
        refine le_iSup₂_of_le (e (tightStar α q D T π)) ⟨_, hstar, rfl⟩ (le_of_eq ?_)
        congr 1
        show _ = liftObjective L μ (tightSM α q D T) (tightTc L μ α q D T)
            (e.symm (m.out T (tightInst L μ α q D T π) u)) -
          liftObjective L μ (tightSM α q D T) (tightTc L μ α q D T)
            (e.symm (e (tightStar α q D T π)))
        rw [e.symm_apply_apply]

/-! ### The two-sided rate -/

section Rate
variable {q α D L : ℝ}

private lemma log_consts :
    Real.log 4 = 2 * Real.log 2 ∧ Real.log 6 = Real.log 2 + Real.log 3 ∧
    Real.log 32 = 5 * Real.log 2 ∧ Real.log 192 = 6 * Real.log 2 + Real.log 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  · rw [show (6:ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  · rw [show (32:ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
  · rw [show (192:ℝ) = 2 ^ 6 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; norm_num

/-- The rate of `uc_tight_lower_bound` in the form displayed in `thm:uc` (ii):
`L/36864 · min{D²/(768d), (2^{2q+4}·192^{q-2}·α²·d^{q+2})^{-1/(q-1)}}`, `d = 128(T+1)`. -/
theorem ucTightRate_eq (hα : 0 < α) (hq : 2 ≤ q) (T : ℕ) :
    ucTightRate q α D L T = L / 36864 * min (D ^ 2 / (768 * (128 * ((T:ℝ) + 1))))
      (((2:ℝ) ^ (2 * q + 4) * (192:ℝ) ^ (q - 2) * α ^ 2 * (128 * ((T:ℝ) + 1)) ^ (q + 2))
        ^ (-1 / (q - 1))) := by
  obtain ⟨l4, l6, l32, l192⟩ := log_consts
  unfold ucTightRate
  set dd : ℝ := 128 * ((T:ℝ) + 1) with hdd
  have hd : 0 < dd := by positivity
  have hq1 : 0 < q - 1 := by linarith
  have hsplit : L / (36864 * dd ^ 2) = L / 36864 * (1 / dd ^ 2) := by field_simp
  rw [hsplit, mul_assoc, mul_min_of_nonneg _ _ (by positivity)]
  congr 2
  · field_simp
  · have h2q : (0:ℝ) < 2 ^ q := Real.rpow_pos_of_pos (by norm_num) _
    have hA0 : 0 < ((2:ℝ) ^ q * (2 * α)) ^ (-2 / (q - 1)) := Real.rpow_pos_of_pos (by positivity) _
    have hB0 : 0 < (6:ℝ) ^ (-(q - 2) / (q - 1)) := Real.rpow_pos_of_pos (by norm_num) _
    have hC0 : 0 < (4 * dd ^ 2) ^ (-1 / (q - 1)) := Real.rpow_pos_of_pos (by positivity) _
    have hE0 : 0 < (dd / 32) ^ ((q - 2) / (q - 1)) := Real.rpow_pos_of_pos (by positivity) _
    have hX1 : (0:ℝ) < 2 ^ (2 * q + 4) := Real.rpow_pos_of_pos (by norm_num) _
    have hX2 : (0:ℝ) < 192 ^ (q - 2) := Real.rpow_pos_of_pos (by norm_num) _
    have hX3 : 0 < dd ^ (q + 2) := Real.rpow_pos_of_pos hd _
    have hα2 : 0 < α ^ 2 := by positivity
    have hA : Real.log (((2:ℝ) ^ q * (2 * α)) ^ (-2 / (q - 1))) =
        -2 / (q - 1) * (q * Real.log 2 + (Real.log 2 + Real.log α)) := by
      rw [Real.log_rpow (by positivity), Real.log_mul h2q.ne' (by positivity),
        Real.log_rpow (by norm_num), Real.log_mul (by norm_num) hα.ne']
    have hB : Real.log ((6:ℝ) ^ (-(q - 2) / (q - 1))) =
        -(q - 2) / (q - 1) * (Real.log 2 + Real.log 3) := by
      rw [Real.log_rpow (by norm_num), l6]
    have hCc : Real.log ((4 * dd ^ 2) ^ (-1 / (q - 1))) =
        -1 / (q - 1) * (2 * Real.log 2 + 2 * Real.log dd) := by
      rw [Real.log_rpow (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        l4]; norm_num
    have hE : Real.log ((dd / 32) ^ ((q - 2) / (q - 1))) =
        (q - 2) / (q - 1) * (Real.log dd - 5 * Real.log 2) := by
      rw [Real.log_rpow (by positivity), Real.log_div hd.ne' (by norm_num), l32]
    have hR : Real.log (((2:ℝ) ^ (2 * q + 4) * (192:ℝ) ^ (q - 2) * α ^ 2 * dd ^ (q + 2))
        ^ (-1 / (q - 1))) = -1 / (q - 1) * ((2 * q + 4) * Real.log 2 +
          (q - 2) * (6 * Real.log 2 + Real.log 3) + 2 * Real.log α + (q + 2) * Real.log dd) := by
      rw [Real.log_rpow (by positivity), Real.log_mul (by positivity) hX3.ne',
        Real.log_mul (by positivity) hα2.ne', Real.log_mul hX1.ne' hX2.ne',
        Real.log_rpow (by norm_num), Real.log_rpow (by norm_num), Real.log_pow,
        Real.log_rpow hd, l192]; norm_num
    have hd2 : Real.log (1 / dd ^ 2) = -(2 * Real.log dd) := by
      rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_pow]; norm_num
    apply Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity))
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hE0.ne',
      Real.log_mul (by positivity) hC0.ne', Real.log_mul hA0.ne' hB0.ne', hA, hB, hCc, hE, hR, hd2]
    field_simp
    ring

/-- The constant of the lower bound in `cor:uc` is positive. -/
theorem ucLowConst_pos {q β : ℝ} (hβ : 0 < β) : 0 < ucLowConst q β := by
  unfold ucLowConst
  have h128 : (0:ℝ) < 128 ^ (-((q + 2) / (q - 1))) := Real.rpow_pos_of_pos (by norm_num) _
  have hb : 0 < β ^ (2 / (q - 1)) := Real.rpow_pos_of_pos hβ _
  have hk : 0 < ((2:ℝ) ^ (2 * q + 4) * 192 ^ (q - 2)) ^ (-1 / (q - 1)) :=
    Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (by norm_num) _)) _
  exact div_pos (lt_min (by positivity) (mul_pos h128 hk)) (by norm_num)

/-- The lower rate in the normalization of `cor:uc`. -/
lemma ucLow_le_rate (hL : 0 ≤ L) (hα : 0 < α) (hq : 2 ≤ q) (hD : 0 < D) (T : ℕ) :
    ucLowConst q (α * D ^ (q - 1)) * L * α ^ (-2 / (q - 1)) /
      ((T:ℝ) + 1) ^ ((q + 2) / (q - 1)) ≤ ucTightRate q α D L T := by
  rw [ucTightRate_eq hα hq]
  unfold ucLowConst
  set t : ℝ := (T:ℝ) + 1 with ht
  have ht1 : 1 ≤ t := by rw [ht]; have := T.cast_nonneg (α := ℝ); linarith
  have ht0 : 0 < t := by linarith
  have hq1 : 0 < q - 1 := by linarith
  set p := (q + 2) / (q - 1) with hp
  have hp1 : 1 ≤ p := by rw [hp, le_div_iff₀ hq1]; linarith
  have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht0 _
  have hDq : 0 < D ^ (q - 1) := Real.rpow_pos_of_pos hD _
  have h128 : (0:ℝ) < 128 ^ (-p) := Real.rpow_pos_of_pos (by norm_num) _
  have hαe : 0 < α ^ (-2 / (q - 1)) := Real.rpow_pos_of_pos hα _
  have hX1 : (0:ℝ) < 2 ^ (2 * q + 4) := Real.rpow_pos_of_pos (by norm_num) _
  have hX2 : (0:ℝ) < 192 ^ (q - 2) := Real.rpow_pos_of_pos (by norm_num) _
  set K : ℝ := ((2:ℝ) ^ (2 * q + 4) * (192:ℝ) ^ (q - 2)) ^ (-1 / (q - 1)) with hK
  set c : ℝ := α ^ (-2 / (q - 1)) / t ^ p with hc
  have hc0 : 0 ≤ c := by rw [hc]; exact (div_pos hαe htp).le
  have e3 : (128:ℝ) ^ (-p) / t ^ p = (128 * t) ^ (-p) := by
    rw [Real.mul_rpow (by norm_num) ht0.le, Real.rpow_neg ht0.le p]; ring
  -- the first term: `D²/(768·128·t^p) ≤ D²/(768·128·t)` because `p ≥ 1`
  have h1 : c * ((α * D ^ (q - 1)) ^ (2 / (q - 1)) / (768 * 128)) ≤ D ^ 2 / (768 * (128 * t)) := by
    have e1 : (α * D ^ (q - 1)) ^ (2 / (q - 1)) = α ^ (2 / (q - 1)) * D ^ 2 := by
      rw [Real.mul_rpow hα.le hDq.le, ← Real.rpow_mul hD.le,
        show (q - 1) * (2 / (q - 1)) = (2:ℝ) by field_simp, Real.rpow_two]
    have e2 : α ^ (-2 / (q - 1)) * α ^ (2 / (q - 1)) = 1 := by
      rw [← Real.rpow_add hα, show -2 / (q - 1) + 2 / (q - 1) = (0:ℝ) by ring, Real.rpow_zero]
    have e4 : t ≤ t ^ p := Real.self_le_rpow_of_one_le ht1 hp1
    have hpos : (0:ℝ) < 768 * 128 * t := by linarith
    calc c * ((α * D ^ (q - 1)) ^ (2 / (q - 1)) / (768 * 128))
        = (α ^ (-2 / (q - 1)) * α ^ (2 / (q - 1))) * D ^ 2 / (768 * 128 * t ^ p) := by
          rw [hc, e1]; ring
      _ = D ^ 2 / (768 * 128 * t ^ p) := by rw [e2, one_mul]
      _ ≤ D ^ 2 / (768 * 128 * t) :=
          div_le_div_of_nonneg_left (sq_nonneg D) hpos (by linarith)
      _ = D ^ 2 / (768 * (128 * t)) := by rw [mul_assoc]
  -- the second term is an identity
  have h2 : c * ((128:ℝ) ^ (-p) * K) =
      ((2:ℝ) ^ (2 * q + 4) * (192:ℝ) ^ (q - 2) * α ^ 2 * (128 * t) ^ (q + 2))
        ^ (-1 / (q - 1)) := by
    have hdd : 0 < (128 * t) ^ (q + 2) := Real.rpow_pos_of_pos (by positivity) _
    have e5 : (α ^ 2) ^ (-1 / (q - 1)) = α ^ (-2 / (q - 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hα.le]; congr 1; push_cast; ring
    have e6 : ((128 * t) ^ (q + 2)) ^ (-1 / (q - 1)) = (128:ℝ) ^ (-p) / t ^ p := by
      rw [← Real.rpow_mul (by positivity), show (q + 2) * (-1 / (q - 1)) = -p by rw [hp]; ring, e3]
    rw [Real.mul_rpow (by positivity) hdd.le, Real.mul_rpow (by positivity) (by positivity), ← hK,
      e5, e6, hc]
    ring
  calc min ((α * D ^ (q - 1)) ^ (2 / (q - 1)) / (768 * 128)) ((128:ℝ) ^ (-p) * K) / 36864 * L *
        α ^ (-2 / (q - 1)) / t ^ p
      = L / 36864 * (c * min ((α * D ^ (q - 1)) ^ (2 / (q - 1)) / (768 * 128))
          ((128:ℝ) ^ (-p) * K)) := by rw [hc]; ring
    _ = L / 36864 * min (c * ((α * D ^ (q - 1)) ^ (2 / (q - 1)) / (768 * 128)))
          (c * ((128:ℝ) ^ (-p) * K)) := by rw [mul_min_of_nonneg _ _ hc0]
    _ ≤ _ := mul_le_mul_of_nonneg_left (min_le_min h1 h2.le) (by positivity)

end Rate

/-- **Upper half of `cor:uc` for every `T ≥ 2`**, in the normalization of the corollary:
`V_T ≤ c_up L α^{-2/(q-1)} (T+1)^{-p}` with `c_up = ucUpConst q κ (αD^{q-1})`. For
`T ≥ 15 + 16κp` this is `VTdet_uc_upper`; below that threshold two calls suffice
(`VTdet_uc_upper_two`). -/
theorem VTdet_uc_upper_all {L μ α q D : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hα : 0 < α) (hq : 2 ≤ q)
    (hD : 0 < D) {T : ℕ} (hT : 2 ≤ T) :
    VTdet (UCAdmissible L μ α q D) T ≤ ENNReal.ofReal
      (ucUpConst q (L / μ) (α * D ^ (q - 1)) * L * α ^ (-2 / (q - 1)) /
        ((T:ℝ) + 1) ^ ((q + 2) / (q - 1))) := by
  have hL : 0 < L := hμ.trans_le hμL
  have hq1 : 0 < q - 1 := by linarith
  have hq2 : 0 < q + 2 := by linarith
  have hDq : 0 < D ^ (q - 1) := Real.rpow_pos_of_pos hD _
  have hCeq : ucUpperK q (α * D ^ (q - 1)) 1 = ucUpperK q α D :=
    (ucUpperK_normalize hα hq hD).symm
  unfold ucUpConst
  rw [hCeq]
  set κ := L / μ with hκ
  set γ := (q - 1) / (q + 2) with hγ
  set p := (q + 2) / (q - 1) with hp
  set C := ucUpperK q α D with hC
  have hκ1 : 1 ≤ κ := (one_le_div hμ).2 hμL
  have hκ0 : 0 < κ := by linarith
  have hγ0 : 0 < γ := div_pos hq1 hq2
  have hp0 : 0 < p := div_pos hq2 hq1
  have hp1 : 1 ≤ p := by rw [hp, le_div_iff₀ hq1]; linarith
  have hγp : γ * p = 1 := by rw [hp, hγ]; field_simp
  have hinv : 1 / γ = p := by rw [hp, hγ]; field_simp
  have hC0 : 0 ≤ C := ucUpperK_nonneg hα hq hD
  have hT1 : (0:ℝ) < (T:ℝ) + 1 := by positivity
  have hT1p : 0 < ((T:ℝ) + 1) ^ p := Real.rpow_pos_of_pos hT1 _
  have hκγ0 : 0 < κ ^ γ := Real.rpow_pos_of_pos hκ0 _
  have hx1 : 1 ≤ κ ^ γ := Real.one_le_rpow hκ1 hγ0.le
  have hcoef0 : 0 ≤ 32 * p + 2 * C :=
    add_nonneg (mul_nonneg (by norm_num) hp0.le) (mul_nonneg (by norm_num) hC0)
  have hLD : 0 ≤ L * D ^ 2 := by positivity
  -- `D² = β^{2/(q-1)} α^{-2/(q-1)}`
  have hD2 : (α * D ^ (q - 1)) ^ (2 / (q - 1)) * α ^ (-2 / (q - 1)) = D ^ 2 := by
    rw [Real.mul_rpow hα.le hDq.le, ← Real.rpow_mul hD.le,
      show (q - 1) * (2 / (q - 1)) = (2:ℝ) by field_simp, Real.rpow_two, mul_right_comm,
      ← Real.rpow_add hα, show 2 / (q - 1) + -2 / (q - 1) = (0:ℝ) by ring, Real.rpow_zero,
      one_mul]
  have htarget : (α * D ^ (q - 1)) ^ (2 / (q - 1)) * (32 * p + 2 * C) ^ p * κ ^ (p + 1) * L *
      α ^ (-2 / (q - 1)) / ((T:ℝ) + 1) ^ p =
      (32 * p + 2 * C) ^ p * κ ^ (p + 1) * (L * D ^ 2) / ((T:ℝ) + 1) ^ p := by
    rw [← hD2]; ring
  rw [htarget]
  by_cases hbig : 15 + 16 * κ / γ ≤ (T:ℝ)
  · refine (VTdet_uc_upper hμ hμL hα hq hD hbig).trans (ENNReal.ofReal_le_ofReal ?_)
    have hin0 : 0 ≤ 4 / γ + C * κ ^ γ :=
      add_nonneg (div_nonneg (by norm_num) hγ0.le) (mul_nonneg hC0 hκγ0.le)
    have hlhs0 : 0 ≤ 2 * κ * (4 / γ + C * κ ^ γ) := mul_nonneg (by positivity) hin0
    have hbase : 2 * κ * (4 / γ + C * κ ^ γ) ≤ (32 * p + 2 * C) * κ ^ (1 + γ) := by
      rw [Real.rpow_add hκ0, Real.rpow_one, show 4 / γ = 4 * p by rw [← hinv]; ring]
      nlinarith [mul_nonneg (mul_nonneg hp0.le hκ0.le) (sub_nonneg.2 hx1),
        mul_nonneg (mul_nonneg hp0.le hκ0.le) hκγ0.le]
    have hpow : (2 * κ * (4 / γ + C * κ ^ γ)) ^ p ≤ (32 * p + 2 * C) ^ p * κ ^ (p + 1) := by
      have h := Real.rpow_le_rpow hlhs0 hbase hp0.le
      rwa [Real.mul_rpow hcoef0 (Real.rpow_nonneg hκ0.le _), ← Real.rpow_mul hκ0.le,
        show (1 + γ) * p = p + 1 by rw [add_mul, hγp]; ring] at h
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hLD) hT1p.le
  · push Not at hbig
    refine (VTdet_uc_upper_two hμ hμL hT).trans (ENNReal.ofReal_le_ofReal ?_)
    have hκp : 1 ≤ κ * p := by nlinarith
    have h1 : (T:ℝ) + 1 ≤ (32 * p + 2 * C) * κ := by
      have h16 : 16 * κ / γ = 16 * (κ * p) := by rw [← hinv]; ring
      nlinarith [mul_nonneg hC0 hκ0.le]
    have h2 : ((T:ℝ) + 1) ^ p ≤ (32 * p + 2 * C) ^ p * κ ^ p := by
      have h := Real.rpow_le_rpow hT1.le h1 hp0.le
      rwa [Real.mul_rpow hcoef0 hκ0.le] at h
    have h3 : κ ^ p ≤ κ ^ (p + 1) := Real.rpow_le_rpow_of_exponent_le hκ1 (by linarith)
    have h4 : ((T:ℝ) + 1) ^ p ≤ (32 * p + 2 * C) ^ p * κ ^ (p + 1) :=
      h2.trans (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hcoef0 _))
    rw [le_div_iff₀ hT1p]
    nlinarith [mul_le_mul_of_nonneg_right h4 hLD, mul_nonneg hLD hT1p.le]

/-- Inverting two-sided rate bounds with a real exponent `p`. -/
lemma callsFor_bounds_rpow {V : ℕ → ENNReal} {cl cu p : ℝ} {T₀ : ℕ} (hp : 0 < p) (hcl : 0 ≤ cl)
    (hcu : 0 ≤ cu)
    (hlow : ∀ T : ℕ, ENNReal.ofReal (cl / ((T:ℝ) + 1) ^ p) ≤ V T)
    (hup : ∀ T : ℕ, T₀ ≤ T → V T ≤ ENNReal.ofReal (cu / ((T:ℝ) + 1) ^ p)) {ε : ℝ} (hε : 0 < ε) :
    (cl / ε) ^ (1 / p) ≤ (callsFor V ε : ℝ) + 1 ∧
      callsFor V ε ≤ max T₀ ⌈(cu / ε) ^ (1 / p)⌉₊ := by
  set Ts := max T₀ ⌈(cu / ε) ^ (1 / p)⌉₊
  have h1p : 0 ≤ 1 / p := one_div_nonneg.2 hp.le
  have hpow : ∀ x : ℝ, 0 ≤ x → (x ^ (1 / p)) ^ p = x := fun x hx => by
    rw [← Real.rpow_mul hx, one_div_mul_cancel hp.ne', Real.rpow_one]
  have hpow' : ∀ x : ℝ, 0 ≤ x → (x ^ p) ^ (1 / p) = x := fun x hx => by
    rw [← Real.rpow_mul hx, mul_one_div_cancel hp.ne', Real.rpow_one]
  have hTs : V Ts ≤ ENNReal.ofReal ε := by
    refine (hup Ts (le_max_left _ _)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : (cu / ε) ^ (1 / p) ≤ (Ts : ℝ) + 1 := by
      have := Nat.le_ceil ((cu / ε) ^ (1 / p))
      have h2 : (⌈(cu / ε) ^ (1 / p)⌉₊ : ℝ) ≤ Ts := by exact_mod_cast le_max_right _ _
      linarith
    have h4 : cu / ε ≤ ((Ts : ℝ) + 1) ^ p := by
      rw [← hpow (cu / ε) (div_nonneg hcu hε.le)]
      exact Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hcu hε.le) _) h1 hp.le
    have hpos : 0 < ((Ts : ℝ) + 1) ^ p := Real.rpow_pos_of_pos (by positivity) _
    rw [div_le_iff₀ hpos]
    rw [div_le_iff₀ hε] at h4
    linarith
  have hmem : Ts ∈ {T | V T ≤ ENNReal.ofReal ε} := hTs
  refine ⟨?_, Nat.sInf_le hmem⟩
  have hN := Nat.sInf_mem ⟨Ts, hmem⟩
  have hb := (hlow (callsFor V ε)).trans hN
  have hpos : 0 < ((callsFor V ε : ℝ) + 1) ^ p := Real.rpow_pos_of_pos (by positivity) _
  rw [ENNReal.ofReal_le_ofReal_iff hε.le, div_le_iff₀ hpos] at hb
  have h4 : cl / ε ≤ ((callsFor V ε : ℝ) + 1) ^ p := by
    rw [div_le_iff₀ hε]; linarith
  calc (cl / ε) ^ (1 / p) ≤ (((callsFor V ε : ℝ) + 1) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (div_nonneg hcl hε.le) h4 h1p
    _ = (callsFor V ε : ℝ) + 1 := hpow' _ (by positivity)

/-- **`cor:uc`**, packaged. For `q ≥ 2` and `2^q α D^{q-1} ≤ 1`, with `p = (q+2)/(q-1)`:
randomized and deterministic complexity are ordered; the lower bound
`c_lo L α^{-2/(q-1)} (T+1)^{-p}` holds for every `T`; the upper bound
`c_up L α^{-2/(q-1)} (T+1)^{-p}` holds for every `T ≥ 2` and for deterministic methods; and the
minimum number of calls for accuracy `ε` is bracketed accordingly. The constants `c_lo`, `c_up`
depend only on `q`, `κ` and `αD^{q-1}`. -/
theorem uc_matching_complexity {L μ α q D : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hα : 0 < α)
    (hq : 2 ≤ q) (hD : 0 < D) (hsmall : 2 ^ q * α * D ^ (q - 1) ≤ 1) :
    let κ := L / μ
    let p := (q + 2) / (q - 1)
    let cLow := ucLowConst q (α * D ^ (q - 1))
    let cUp := ucUpConst q κ (α * D ^ (q - 1))
    (∀ T, VTrand (UCAdmissible L μ α q D) T ≤ VTdet (UCAdmissible L μ α q D) T) ∧
    (∀ T : ℕ, ENNReal.ofReal (cLow * L * α ^ (-2 / (q - 1)) / ((T:ℝ) + 1) ^ p) ≤
      VTrand (UCAdmissible L μ α q D) T) ∧
    (∀ T : ℕ, 2 ≤ T → VTdet (UCAdmissible L μ α q D) T ≤
      ENNReal.ofReal (cUp * L * α ^ (-2 / (q - 1)) / ((T:ℝ) + 1) ^ p)) ∧
    (∀ V : ℕ → ENNReal, (∀ T, VTrand (UCAdmissible L μ α q D) T ≤ V T) →
      (∀ T, V T ≤ VTdet (UCAdmissible L μ α q D) T) → ∀ ε > 0,
        (cLow * L * α ^ (-2 / (q - 1)) / ε) ^ (1 / p) ≤ (callsFor V ε : ℝ) + 1 ∧
        callsFor V ε ≤ max 2 ⌈(cUp * L * α ^ (-2 / (q - 1)) / ε) ^ (1 / p)⌉₊) := by
  intro κ p cLow cUp
  have hL : 0 < L := hμ.trans_le hμL
  have hq1 : 0 < q - 1 := by linarith
  have hp0 : 0 < p := div_pos (by linarith) hq1
  have hκ0 : 0 < κ := div_pos hL hμ
  have hβ : 0 < α * D ^ (q - 1) := mul_pos hα (Real.rpow_pos_of_pos hD _)
  have hαe : 0 < α ^ (-2 / (q - 1)) := Real.rpow_pos_of_pos hα _
  have hcl : 0 ≤ cLow * L * α ^ (-2 / (q - 1)) := by
    have h0 : 0 ≤ cLow := (ucLowConst_pos hβ).le
    positivity
  have hcu : 0 ≤ cUp * L * α ^ (-2 / (q - 1)) := by
    have h0 : 0 ≤ cUp := by
      simp only [cUp, ucUpConst]
      have hC0 : 0 ≤ ucUpperK q (α * D ^ (q - 1)) 1 := ucUpperK_nonneg hβ hq one_pos
      have hb : 0 < (α * D ^ (q - 1)) ^ (2 / (q - 1)) := Real.rpow_pos_of_pos hβ _
      have hk : 0 ≤ (32 * ((q + 2) / (q - 1)) + 2 * ucUpperK q (α * D ^ (q - 1)) 1)
          ^ ((q + 2) / (q - 1)) :=
        Real.rpow_nonneg (add_nonneg (mul_nonneg (by norm_num) hp0.le)
          (mul_nonneg (by norm_num) hC0)) _
      have hκp : 0 < κ ^ ((q + 2) / (q - 1) + 1) := Real.rpow_pos_of_pos hκ0 _
      exact mul_nonneg (mul_nonneg hb.le hk) hκp.le
    positivity
  have hlow : ∀ T : ℕ, ENNReal.ofReal (cLow * L * α ^ (-2 / (q - 1)) / ((T:ℝ) + 1) ^ p) ≤
      VTrand (UCAdmissible L μ α q D) T := fun T =>
    (ENNReal.ofReal_le_ofReal (ucLow_le_rate hL.le hα hq hD T)).trans
      (VTrand_uc_lower hμ hμL hα hq hD hsmall T)
  have hup : ∀ T : ℕ, 2 ≤ T → VTdet (UCAdmissible L μ α q D) T ≤
      ENNReal.ofReal (cUp * L * α ^ (-2 / (q - 1)) / ((T:ℝ) + 1) ^ p) := fun T hT =>
    VTdet_uc_upper_all hμ hμL hα hq hD hT
  refine ⟨fun T => VTrand_le_VTdet _ T, hlow, hup, fun V hV1 hV2 ε hε => ?_⟩
  exact callsFor_bounds_rpow hp0 hcl hcu (fun T => (hlow T).trans (hV1 T))
    (fun T hT => (hV2 T).trans (hup T hT)) hε

/-! ### Strongly convex sets with small `αD` (`cor:small-curvature`) -/

/-- Every instance of the uniformly convex class with `q = 2` and constant `α/2` is an instance of
the strongly convex class with constant `α`. -/
lemma admissible_of_uc_two {L μ α D : ℝ} {n : ℕ} {I : Inst n}
    (h : UCAdmissible L μ (α / 2) 2 D I) : Admissible L μ α D I := by
  obtain ⟨hg, hLip, hlow, hK, hc, hs, hdiam, hlmo, hx⟩ := h
  exact ⟨hg, hLip, hlow, hK, hc, curved_of_uc_two hc hs, hdiam, hlmo, hx⟩

/-- **`cor:small-curvature` as a bound on the complexity `V_T` of `eq:complexity`.** For
`αD ≤ 1/2` and every `T`, the complexity of the class of `α`-strongly convex sets of diameter `D`
is at least `L/36864 · min{D²/(768d), 1/(64α²d⁴)}`, `d = 128(T+1)`. -/
theorem VTrand_small_curvature_lower {L μ α D : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hα : 0 < α)
    (hD : 0 < D) (hsmall : α * D ≤ 1 / 2) (T : ℕ) :
    ENNReal.ofReal (scSmallRate α D L T) ≤ VTrand (Admissible L μ α D) T := by
  have hs' : (2:ℝ) ^ (2:ℝ) * (α / 2) * D ^ ((2:ℝ) - 1) ≤ 1 := by
    rw [Real.rpow_two, show (2:ℝ) - 1 = 1 by norm_num, Real.rpow_one]; nlinarith
  have h := VTrand_uc_lower hμ hμL (by positivity : 0 < α / 2) le_rfl hD hs' T
  rw [ucTightRate_two hα] at h
  refine h.trans (le_iInf fun m => le_iInf fun hm => ?_)
  refine iInf_le_of_le m (iInf_le_of_le (fun n I hI => hm n I (admissible_of_uc_two hI)) ?_)
  exact iSup_mono fun n => iSup_mono fun I => iSup_le fun hI =>
    le_iSup_of_le (admissible_of_uc_two hI) le_rfl

end Lemmata.LinearOracleStronglyConvex.Proof
