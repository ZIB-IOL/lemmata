module

public import Lemmata.LinearOracleStronglyConvex.Proof.ComplexityDefs
public import Lemmata.LinearOracleStronglyConvex.Proof.SolverTree
public import Lemmata.LinearOracleStronglyConvex.Proof.AccelTree
public import Lemmata.LinearOracleStronglyConvex.Proof.UpperTheorem
public import Lemmata.LinearOracleStronglyConvex.Proof.AccelUpper
public import Lemmata.LinearOracleStronglyConvex.Proof.HorizonFamily
public import Mathlib.Tactic

@[expose] public section

/-! **`cor:main`.** Upper half: `slidingSolve` as a deterministic method of the transcript model
(`solverMethod`, via `SolverTree`), with the accuracy chosen from `T` so that the call bound of
`upper_bound` equals `T`. Lower half: any valid randomized method, restricted to the lifted family
transported to `ℝ^{64(T+1)+2}` (`hInst`, exact constants by `hInst_exact`), is transferred to the
lifted coordinates and `lower_bound` supplies a fixed member with large expected error. Then the
four versions of `V_T` are ordered, and the two-sided rate is inverted for `eq:intro-rate`. -/

namespace Lemmata.LinearOracleStronglyConvex.Proof
open QTree MeasureTheory
open scoped InnerProductSpace

/-- The deterministic method of `thm:upper` with accuracy `ε`, as a strategy in every dimension:
it follows the query tree of `slidingSolve` and returns the final point. -/
noncomputable def solverMethod (L μ α D ε : ℝ) : DetMethod where
  strat _ xin := toStrategy ((slidingSolveT xin L μ α D ε).bind fun st => .done st.point) (0, 0) xin

lemma solverMethod_out (L μ α D ε : ℝ) {n : ℕ} (I : Inst n) {T : ℕ}
    (hT : (slidingSolve (atomOf (I.oracle ())) (gradOf (I.oracle ())) I.xin L μ α D ε).atoms +
      (slidingSolve (atomOf (I.oracle ())) (gradOf (I.oracle ())) I.xin L μ α D ε).grads ≤ T) :
    (solverMethod L μ α D ε).out T I =
      (slidingSolve (atomOf (I.oracle ())) (gradOf (I.oracle ())) I.xin L μ α D ε).point := by
  have hs := slidingSolveT_spec (I.oracle ()) I.xin L μ α D ε
  unfold DetMethod.out solverMethod
  rw [toStrategy_run _ _ _ _ _ (by rw [calls_bind, hs.2, calls_done, add_zero]; exact hT),
    eval_bind, hs.1, eval_done]

/-- **Upper half of `cor:main`.** For `T ≥ 6`, the deterministic method `solverMethod` with
`ε_T = κ L A⁴/(α²(T-5)⁴)`, `A = 2080(1+128/(αD)³)κ`, makes at most `T` calls and has error at
most `ε_T` on every admissible instance in every dimension. -/
theorem VTdet_upper {L μ α D : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hα : 0 < α) (hD : 0 < α * D)
    {T : ℕ} (hT : 6 ≤ T) :
    VTdet (Admissible L μ α D) T ≤ ENNReal.ofReal (L / μ * L * (2080 * (1 + 128 / (α * D) ^ 3) *
      (L / μ)) ^ 4 / (α ^ 2 * ((T:ℝ) - 5) ^ 4)) := by
  set κ := L / μ with hκ
  set A := 2080 * (1 + 128 / (α * D) ^ 3) * κ with hA
  set ε := κ * L * A ^ 4 / (α ^ 2 * ((T:ℝ) - 5) ^ 4) with hεdef
  have hL : 0 < L := hμ.trans_le hμL
  have hκ0 : 0 < κ := div_pos hL hμ
  have hA0 : 0 < A := by rw [hA]; positivity
  have hT5 : (0:ℝ) < (T:ℝ) - 5 := by
    have : (6:ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hDpos : 0 < D := by
    by_contra h; push Not at h; nlinarith
  -- the call budget equals `T`
  have hbudget : 5 + 2080 * (1 + 128 / (α * D) ^ 3) * κ * fourth (κ * L / (α ^ 2 * ε)) = T := by
    have h1 : κ * L / (α ^ 2 * ε) = (((T:ℝ) - 5) / A) ^ 4 := by
      rw [hεdef]; field_simp
    rw [h1, fourth_pow_four (div_nonneg hT5.le hA0.le), ← hA]
    field_simp; ring
  have key : ∀ (n : ℕ) (I : Inst n), Admissible L μ α D I →
      (solverMethod L μ α D ε).out T I ∈ I.S ∧ I.err ((solverMethod L μ α D ε).out T I) ≤
        ENNReal.ofReal ε := by
    intro n I hI
    obtain ⟨hg, hLip, hlow, hK, hc, hs, hdiam, hlmo, hx⟩ := hI
    have ho : SupportOracle I.S (atomOf (I.oracle ())) := by
      intro p
      refine ⟨(hlmo (-p)).1, fun z hz => ?_⟩
      have := (hlmo (-p)).2 z hz
      simp only [inner_neg_left] at this
      show ⟪p, z⟫_ℝ ≤ ⟪p, I.lmo (-p)⟫_ℝ
      linarith
    obtain ⟨hmem, hopt, hcount, -⟩ := upper_bound I.f (gradOf (I.oracle ())) (atomOf (I.oracle ()))
      hμ hμL hα hDpos hε hg hLip hlow hK hc hs hdiam ho I.xin hx
    have hcalls : (slidingSolve (atomOf (I.oracle ())) (gradOf (I.oracle ())) I.xin L μ α D ε).atoms +
        (slidingSolve (atomOf (I.oracle ())) (gradOf (I.oracle ())) I.xin L μ α D ε).grads ≤ T := by
      have : ((slidingSolve (atomOf (I.oracle ())) (gradOf (I.oracle ())) I.xin L μ α D ε).atoms : ℝ) +
          (slidingSolve (atomOf (I.oracle ())) (gradOf (I.oracle ())) I.xin L μ α D ε).grads ≤ T :=
        hcount.trans hbudget.le
      exact_mod_cast this
    rw [solverMethod_out L μ α D ε I hcalls]
    refine ⟨hmem, iSup₂_le fun z hz => ENNReal.ofReal_le_ofReal ?_⟩
    linarith [hopt z hz]
  refine iInf_le_of_le (solverMethod L μ α D ε) (iInf_le_of_le (fun n I hI => (key n I hI).1) ?_)
  exact iSup_le fun n => iSup_le fun I => iSup_le fun hI => (key n I hI).2

end Lemmata.LinearOracleStronglyConvex.Proof
namespace Lemmata.LinearOracleStronglyConvex.Proof
open MeasureTheory Lemmata.DistributionalLowerBounds.Proof
open scoped InnerProductSpace Pointwise

section Transport
variable {F G : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G]
  [InnerProductSpace ℝ G]

lemma curved_image (e : F ≃ₗᵢ[ℝ] G) {S : Set F} {β : ℝ} (h : Curved S β) : Curved (e '' S) β := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩ θ hθ y hy
  refine ⟨e.symm y, h x hx z hz θ hθ ?_, by simp⟩
  rw [Metric.mem_closedBall] at hy ⊢
  have hd : dist (e.symm y) ((1 - θ) • x + θ • z) = dist y ((1 - θ) • e x + θ • e z) := by
    rw [← e.dist_map]; simp
  have hn : ‖e x - e z‖ = ‖x - z‖ := by rw [← map_sub, e.norm_map]
  rw [hd]; rw [hn] at hy; exact hy

lemma curved_of_image (e : F ≃ₗᵢ[ℝ] G) {S : Set F} {β : ℝ} (h : Curved (e '' S) β) : Curved S β := by
  have := curved_image e.symm h
  rwa [← Set.image_comp, show (⇑e.symm ∘ ⇑e) = id from funext fun x => by simp, Set.image_id]
    at this

lemma convex_of_curved {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Set E}
    {β : ℝ} (hβ : 0 ≤ β) (h : Curved S β) : Convex ℝ S := by
  intro x hx z hz a b ha hb hab
  have hθ : b ∈ Set.Icc (0:ℝ) 1 := ⟨hb, by linarith⟩
  have := h x hx z hz b hθ
  rw [show a = 1 - b by linarith]
  exact this (Metric.mem_closedBall_self (by
    have : 0 ≤ 1 - b := by linarith
    positivity))

/-- A function with an exact quadratic error bound has the given gradient. -/
lemma hasGradientAt_of_quadratic_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {g x : E} {C : ℝ}
    (h : ∀ v, |f (x + v) - f x - ⟪g, v⟫_ℝ| ≤ C * ‖v‖ ^ 2) : HasGradientAt f g x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun v : E => ‖v‖ ^ 2) ?_
    (Asymptotics.isLittleO_norm_pow_id (by norm_num))
  refine Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun v => ?_)
  rw [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact h v

end Transport

/-- Integral and lower integral of a nonnegative function. -/
lemma ofReal_integral_le_lintegral {U : Type} [MeasurableSpace U] (ν : Measure U) {F : U → ℝ}
    (hF : ∀ u, 0 ≤ F u) : ENNReal.ofReal (∫ u, F u ∂ν) ≤ ∫⁻ u, ENNReal.ofReal (F u) ∂ν := by
  calc ENNReal.ofReal (∫ u, F u ∂ν) ≤ ‖∫ u, F u ∂ν‖ₑ := by
        rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ ∫⁻ u, ‖F u‖ₑ ∂ν := enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ u, ENNReal.ofReal (F u) ∂ν := by
        congr 1; funext u; rw [Real.enorm_eq_ofReal (hF u)]

lemma transcript_congr {Q A O Ω Ω' : Type} (S : DeterministicAdaptiveStrategy Q A O)
    (o₁ : Ω → Q → A) (ω₁ : Ω) (o₂ : Ω' → Q → A) (ω₂ : Ω') (h : o₁ ω₁ = o₂ ω₂) (t : ℕ) :
    S.transcript o₁ ω₁ t = S.transcript o₂ ω₂ t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [DeterministicAdaptiveStrategy.transcript_succ,
      DeterministicAdaptiveStrategy.transcript_succ, ih, h]

lemma run_congr {Q A O Ω Ω' : Type} (S : DeterministicAdaptiveStrategy Q A O)
    (o₁ : Ω → Q → A) (ω₁ : Ω) (o₂ : Ω' → Q → A) (ω₂ : Ω') (h : o₁ ω₁ = o₂ ω₂) (T : ℕ) :
    S.run o₁ ω₁ T = S.run o₂ ω₂ T := by
  simp only [DeterministicAdaptiveStrategy.run]; rw [transcript_congr S o₁ ω₁ o₂ ω₂ h]

section Body
variable {d : ℕ}

lemma isCompact_hiddenSummand {w : Fin d → ℝ} {a b C : ℝ} (hw : ∀ i, 0 ≤ w i) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : IsCompact (hiddenSummand w a b C) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · apply isClosed_le _ continuous_const
    have := fun i : Fin d => continuous_hor (d := d) i
    have ht := continuous_tco (d := d)
    fun_prop
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨Real.sqrt (2 * a ^ 2 * C ^ 2), fun y hy => ?_⟩
    have h1 : 0 ≤ 2 * a * ∑ i, w i * |hor y i| :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (abs_nonneg _))
    have h2 : 0 ≤ 2 * b * |tco y| := by positivity
    have hy' : ‖y‖ ^ 2 ≤ 2 * a ^ 2 * C ^ 2 := by
      simp only [hiddenSummand, Set.mem_ofPred_eq] at hy; linarith
    exact Real.le_sqrt_of_sq_le hy'

lemma isCompact_publicSummand {a : ℝ} (ha : 0 ≤ a) : IsCompact (publicSummand d a) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · apply isClosed_le _ continuous_const
    have := fun i : Fin d => continuous_hor (d := d) i
    have ht := continuous_tco (d := d)
    have hz := continuous_zco (d := d)
    fun_prop
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨1, fun y hy => ?_⟩
    simp only [publicSummand, Set.mem_ofPred_eq] at hy
    have hs : 0 ≤ ∑ i, hor y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hsq := Real.sq_sqrt hs
    have hr := Real.sqrt_nonneg (∑ i, hor y i ^ 2)
    have hn : ‖y‖ ^ 2 ≤ 1 := by
      rw [norm_sq_lifted]; nlinarith [sq_nonneg (tco y), sq_nonneg (zco y)]
    nlinarith [norm_nonneg y]

lemma mixSet_eq_image (η : ℝ) (S P : Set (Lifted d)) :
    mixSet η S P = (fun q : Lifted d × Lifted d => η • q.1 + (1 - η) • q.2) '' (S ×ˢ P) := by
  ext z; constructor
  · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; exact ⟨x, hx, y, hy, rfl⟩

lemma isCompact_liftedBody (hd : 0 < d) {w : Fin d → ℝ} {a b C η R : ℝ} (hw : ∀ i, 0 ≤ w i)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : IsCompact (liftedBody w a b C η R) := by
  have _ := hd
  unfold liftedBody
  rw [mixSet_eq_image, ← Set.image_smul]
  exact (((isCompact_hiddenSummand hw ha hb).prod (isCompact_publicSummand ha)).image
    (by fun_prop)).image (continuous_const_smul R)

lemma start_mem_liftedBody {w : Fin d → ℝ} {a b C η R : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    mkL 0 (R * (1 - η) * b) 0 ∈ liftedBody w a b C η R := by
  have hH : (0 : Lifted d) ∈ hiddenSummand w a b C := by
    simp only [hiddenSummand, Set.mem_ofPred_eq, norm_zero]
    simp [hor, tco]; positivity
  have hP : mkL 0 b 0 ∈ publicSummand d a := by
    simp only [publicSummand, Set.mem_ofPred_eq, hor_mkL, tco_mkL, zco_mkL]
    simp; nlinarith
  refine ⟨η • (0 : Lifted d) + (1 - η) • mkL 0 b 0, ⟨0, hH, mkL 0 b 0, hP, rfl⟩, ?_⟩
  apply lifted_ext
  · intro i; simp [hor, mkL]
  · simp [tco, mkL]; ring
  · simp [zco, mkL]

end Body

/-- The isometry `Lifted d ≃ ℝ^{d+2}` that relabels the coordinates. -/
noncomputable def liftEquiv (d : ℕ) : Lifted d ≃ₗᵢ[ℝ] Rn (d + 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv

/-- The instance of `thm:lower` at horizon `T` for the permutation `π`, in `ℝ^{64(T+1)+2}`,
with the canonical exact LMO and the common feasible start `(0, t₀, 0)`. -/
noncomputable def hInst (L μ α D : ℝ) (T : ℕ) (π : Equiv.Perm (Fin (linearProofDimension T))) :
    Inst (linearProofDimension T + 2) where
  f x := liftObjective L μ (hSM α D T) (hTc L μ α D T) ((liftEquiv _).symm x)
  g x := liftEquiv _ (liftGrad L μ (hSM α D T) (hTc L μ α D T) ((liftEquiv _).symm x))
  S := liftEquiv _ '' hBody α D T π
  lmo p := liftEquiv _ (hLMO α D T π ((liftEquiv _).symm p))
  xin := liftEquiv _ (mkL 0 (hT0 α D T) 0)

lemma hInst_exact {L μ α D : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hα : 0 < α) (hD : 0 < α * D)
    (hD2 : α * D < 2) (T : ℕ) (π : Equiv.Perm (Fin (linearProofDimension T))) :
    ExactInst L μ α D (hInst L μ α D T π) := by
  set e := liftEquiv (linearProofDimension T) with he_def
  have hd : 0 < linearProofDimension T := by simp [linearProofDimension]
  have hL : 0 < L := hμ.trans_le hμL
  obtain ⟨hb, hshape⟩ := shapeRoot_spec hD hD2 T
  obtain ⟨hgeo, hdiam, hcurv, hnot⟩ := hard_geometry T π hL.le hμ hα hD hD2 hb hshape
  obtain ⟨hgrad, hLip, hsc, hnL, hnμ⟩ := lift_objective_constants (c := hSM α D T)
    (tc := hTc L μ α D T) hd hμ hμL
  have h1b : 0 < 1 - shapeRoot α D T ^ 2 := by nlinarith [hb.1, hb.2]
  have ha : 0 < hA α D T := Real.sqrt_pos.2 h1b
  have hab : hA α D T ^ 2 + shapeRoot α D T ^ 2 = 1 := by
    unfold hA; rw [Real.sq_sqrt h1b.le]; ring
  have hlmo := (hLMO_exact hα hD hD2 T π).1
  have hgf : ∀ x z : Rn (linearProofDimension T + 2), ‖(hInst L μ α D T π).g x - (hInst L μ α D T π).g z‖ =
      ‖liftGrad L μ (hSM α D T) (hTc L μ α D T) (e.symm x) -
        liftGrad L μ (hSM α D T) (hTc L μ α D T) (e.symm z)‖ := by
    intro x z; simp only [hInst]; rw [← map_sub, LinearIsometryEquiv.norm_map]
  have hmodel : ∀ (ν : ℝ) (x z : Rn (linearProofDimension T + 2)),
      model (hInst L μ α D T π).f (hInst L μ α D T π).g ν x z =
        model (liftObjective L μ (hSM α D T) (hTc L μ α D T))
          (liftGrad L μ (hSM α D T) (hTc L μ α D T)) ν (e.symm x) (e.symm z) := by
    intro ν x z
    simp only [model, hInst]
    rw [← e.inner_map_map, map_sub, e.apply_symm_apply, e.apply_symm_apply, ← map_sub,
      LinearIsometryEquiv.norm_map]
  refine ⟨⟨fun x => ?_, fun x z => ?_, fun x z => ?_, ?_, ?_, ?_, ?_, fun p => ?_, ?_⟩,
    fun L' hL' h => ?_, fun μ' hμ' h => ?_, fun β hβ h => ?_⟩
  · apply hasGradientAt_of_quadratic_bound (C := L / 2)
    intro v
    simp only [hInst]
    rw [map_add, liftObjective_expand (e.symm x) (e.symm x + e.symm v),
      show ⟪e (liftGrad L μ (hSM α D T) (hTc L μ α D T) (e.symm x)), v⟫_ℝ =
        ⟪liftGrad L μ (hSM α D T) (hTc L μ α D T) (e.symm x), e.symm v⟫_ℝ by
          rw [← e.inner_map_map, e.apply_symm_apply], add_sub_cancel_left]
    obtain ⟨h0, h1⟩ := liftObjective_quad_le (e.symm v) (L := L) hμ.le hμL
    rw [← LinearIsometryEquiv.norm_map e.symm v]
    rw [show ∀ a b c : ℝ, a + b + c - a - b = c by intros; ring, abs_of_nonneg h0]
    exact h1
  · rw [hgf, ← LinearIsometryEquiv.norm_map e.symm (x - z), map_sub]; exact hLip _ _
  · rw [hmodel]; exact hsc _ _
  · exact (isCompact_liftedBody hd (fun i => hardWeight_nonneg _ (π i)) ha.le hb.1.le).image
      e.continuous
  · exact convex_of_curved hα.le (curved_image e hcurv)
  · exact curved_image e hcurv
  · show Metric.diam (e '' hBody α D T π) = D
    rw [e.isometry.diam_image]; exact hdiam
  · obtain ⟨hm, hmin⟩ := hlmo (e.symm p)
    refine ⟨⟨_, hm, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    show ⟪p, e (hLMO α D T π (e.symm p))⟫_ℝ ≤ ⟪p, e y⟫_ℝ
    rw [← e.apply_symm_apply p, e.inner_map_map, e.inner_map_map, e.symm_apply_apply]
    exact hmin y hy
  · exact ⟨_, start_mem_liftedBody hab, rfl⟩
  · exact hnL L' hL' fun y w => by
      have := h (e y) (e w)
      rwa [hgf, e.symm_apply_apply, e.symm_apply_apply, ← map_sub, e.norm_map] at this
  · exact hnμ μ' hμ' fun y w => by
      have := h (e y) (e w)
      have hf : (hInst L μ α D T π).f (e w) = liftObjective L μ (hSM α D T) (hTc L μ α D T) w := by
        show liftObjective L μ (hSM α D T) (hTc L μ α D T) (e.symm (e w)) = _
        rw [e.symm_apply_apply]
      rwa [hmodel, e.symm_apply_apply, e.symm_apply_apply, hf] at this
  · exact hnot β hβ (curved_of_image e h)

end Lemmata.LinearOracleStronglyConvex.Proof
namespace Lemmata.LinearOracleStronglyConvex.Proof
open MeasureTheory Lemmata.DistributionalLowerBounds.Proof
open scoped InnerProductSpace

set_option maxHeartbeats 4000000 in
/-- **Lower half of `cor:main`** (all `T`): every randomized method that is feasible and
measurable on the instances attaining the constants exactly has error at least the rate of
`thm:lower` on one of them, namely a fixed member of the lifted family in `ℝ^{64(T+1)+2}`. -/
theorem VTrand_lower {L μ α D : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hα : 0 < α) (hD : 0 < α * D)
    (hD2 : α * D < 2) (T : ℕ) :
    ENNReal.ofReal (lowerRate lowerConst L α D T) ≤ VTrand (ExactInst L μ α D) T := by
  have hL : 0 < L := hμ.trans_le hμL
  refine le_iInf fun m => le_iInf fun hm => ?_
  set e := liftEquiv (linearProofDimension T) with he_def
  let S : m.U → DeterministicAdaptiveStrategy (LQuery (linearProofDimension T))
      (LAnswer (linearProofDimension T)) (Lifted (linearProofDimension T)) := fun u =>
    transferStrategy (m.strat (linearProofDimension T + 2) (e (mkL 0 (hT0 α D T) 0)) u)
      (fun q => (e.symm q.1, e.symm q.2)) (fun _ a => (a.1, e a.2.1, e a.2.2)) e.symm
  have hrun : ∀ u π, (S u).run (liftedOracle L μ (hSM α D T) (hTc L μ α D T) (hLMO α D T)) π T =
      e.symm (m.out T (hInst L μ α D T π) u) := by
    intro u π
    rw [transfer_run (m.strat (linearProofDimension T + 2) (e (mkL 0 (hT0 α D T) 0)) u)
      (fun q => (e.symm q.1, e.symm q.2)) (fun _ a => (a.1, e a.2.1, e a.2.2)) e.symm
      (fun π' => (hInst L μ α D T π').oracle ())
      (liftedOracle L μ (hSM α D T) (hTc L μ α D T) (hLMO α D T)) (fun π' q => rfl) π T]
    unfold RandMethod.out
    exact congrArg e.symm (run_congr (m.strat (linearProofDimension T + 2) (e (mkL 0 (hT0 α D T) 0)) u)
      (fun π' => (hInst L μ α D T π').oracle ()) π (hInst L μ α D T π).oracle () rfl T)
  have hfeas0 : ∀ u π, e.symm (m.out T (hInst L μ α D T π) u) ∈ hBody α D T π := by
    intro u π
    obtain ⟨y, hy, hye⟩ := (hm _ _ (hInst_exact hμ hμL hα hD hD2 T π)).1 u
    rw [← hye, e.symm_apply_apply]; exact hy
  obtain ⟨hb, hshape⟩ := shapeRoot_spec hD hD2 T
  have hlb := lower_bound T hL hμ hα hD hD2 hb hshape (hLMO α D T)
    (fun π => (hLMO_exact hα hD hD2 T π).1) (fun π => (hLMO_exact hα hD hD2 T π).2) m.ν S
    (fun u π => by
      have h := hfeas0 u π
      rw [← hrun u π] at h
      exact h)
    (fun π => by
      have h : Measurable fun u => e.symm (m.out T (hInst L μ α D T π) u) :=
        e.symm.continuous.measurable.comp (hm _ _ (hInst_exact hμ hμL hα hD hD2 T π)).2
      rw [show (fun u => e.symm (m.out T (hInst L μ α D T π) u)) = (fun u => (S u).run
          (liftedOracle L μ (hSM α D T) (hTc L μ α D T) (hLMO α D T)) π T) from
        funext fun u => (hrun u π).symm] at h
      exact h)
  obtain ⟨π, hπ⟩ := hlb.2
  have hπ' : lowerRate lowerConst L α D T ≤ ∫ u, (liftObjective L μ (hSM α D T) (hTc L μ α D T)
      (e.symm (m.out T (hInst L μ α D T π) u)) -
        liftObjective L μ (hSM α D T) (hTc L μ α D T) (hStar α D T π)) ∂m.ν := by
    refine hπ.trans (le_of_eq ?_)
    congr 1; funext u
    show liftObjective L μ (hSM α D T) (hTc L μ α D T) ((S u).run (liftedOracle L μ (hSM α D T)
        (hTc L μ α D T) (hLMO α D T)) π T) - liftObjective L μ (hSM α D T) (hTc L μ α D T)
        (hStar α D T π) = _
    rw [hrun]
  obtain ⟨hgeo, -⟩ := hard_geometry T π hL.le hμ hα hD hD2 hb hshape
  have hnn : ∀ u, 0 ≤ liftObjective L μ (hSM α D T) (hTc L μ α D T)
      (e.symm (m.out T (hInst L μ α D T π) u)) -
        liftObjective L μ (hSM α D T) (hTc L μ α D T) (hStar α D T π) := fun u =>
    le_trans (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _))
      (hgeo.2 _ (hfeas0 u π))
  refine le_iSup_of_le (linearProofDimension T + 2) (le_iSup_of_le (hInst L μ α D T π)
    (le_iSup_of_le (hInst_exact hμ hμL hα hD hD2 T π) ?_))
  calc ENNReal.ofReal (lowerRate lowerConst L α D T)
      ≤ ENNReal.ofReal (∫ u, (liftObjective L μ (hSM α D T) (hTc L μ α D T)
          (e.symm (m.out T (hInst L μ α D T π) u)) -
            liftObjective L μ (hSM α D T) (hTc L μ α D T) (hStar α D T π)) ∂m.ν) :=
        ENNReal.ofReal_le_ofReal hπ'
    _ ≤ ∫⁻ u, ENNReal.ofReal (liftObjective L μ (hSM α D T) (hTc L μ α D T)
          (e.symm (m.out T (hInst L μ α D T π) u)) -
            liftObjective L μ (hSM α D T) (hTc L μ α D T) (hStar α D T π)) ∂m.ν :=
        ofReal_integral_le_lintegral m.ν hnn
    _ ≤ ∫⁻ u, (hInst L μ α D T π).err (m.out T (hInst L μ α D T π) u) ∂m.ν := by
        refine lintegral_mono fun u => ?_
        refine le_iSup₂_of_le (e (hStar α D T π)) ⟨_, hgeo.1, rfl⟩ (le_of_eq ?_)
        congr 1
        show _ = liftObjective L μ (hSM α D T) (hTc L μ α D T)
            (e.symm (m.out T (hInst L μ α D T π) u)) -
          liftObjective L μ (hSM α D T) (hTc L μ α D T) (e.symm (e (hStar α D T π)))
        rw [e.symm_apply_apply]

lemma lowerRate_ge {L α D : ℝ} (hL : 0 ≤ L) (hα : 0 < α) (T : ℕ) :
    lowerConst * min ((α * D) ^ 2) ((1 - α * D / 2) ^ 3) * L / (α ^ 2 * ((T:ℝ) + 1) ^ 4) ≤
      lowerRate lowerConst L α D T := by
  unfold lowerRate
  have hc : 0 ≤ lowerConst := by unfold lowerConst; positivity
  have hT : (1:ℝ) ≤ (T:ℝ) + 1 := by have := T.cast_nonneg (α := ℝ); linarith
  have hT2 : 0 < ((T:ℝ) + 1) ^ 2 := by positivity
  have hT4 : ((T:ℝ) + 1) ^ 2 ≤ ((T:ℝ) + 1) ^ 4 := pow_le_pow_right₀ hT (by norm_num)
  have hm : min ((α * D) ^ 2) ((1 - α * D / 2) ^ 3) / (α ^ 2 * ((T:ℝ) + 1) ^ 4) ≤
      min (D ^ 2 / ((T:ℝ) + 1) ^ 2) ((1 - α * D / 2) ^ 3 / (α ^ 2 * ((T:ℝ) + 1) ^ 4)) := by
    apply le_min
    · calc min ((α * D) ^ 2) ((1 - α * D / 2) ^ 3) / (α ^ 2 * ((T:ℝ) + 1) ^ 4)
          ≤ (α * D) ^ 2 / (α ^ 2 * ((T:ℝ) + 1) ^ 4) :=
            div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = D ^ 2 / ((T:ℝ) + 1) ^ 4 := by field_simp
        _ ≤ D ^ 2 / ((T:ℝ) + 1) ^ 2 := div_le_div_of_nonneg_left (sq_nonneg D) hT2 hT4
    · exact div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
  calc lowerConst * min ((α * D) ^ 2) ((1 - α * D / 2) ^ 3) * L / (α ^ 2 * ((T:ℝ) + 1) ^ 4)
      = lowerConst * L * (min ((α * D) ^ 2) ((1 - α * D / 2) ^ 3) / (α ^ 2 * ((T:ℝ) + 1) ^ 4)) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (mul_nonneg hc hL)

/-- Deterministic methods are randomized methods with a trivial seed. -/
lemma VTrand_le_VTdet (C : ∀ {n : ℕ}, Inst n → Prop) (T : ℕ) : VTrand C T ≤ VTdet C T := by
  refine le_iInf fun m => le_iInf fun hm => ?_
  let m' : RandMethod := { U := Unit, ν := Measure.dirac (), strat := fun n xin _ => m.strat n xin }
  refine iInf_le_of_le m' (iInf_le_of_le (fun n I hI => ⟨fun _ => hm n I hI, Subsingleton.measurable⟩) ?_)
  refine iSup_mono fun n => iSup_mono fun I => iSup_mono fun _ => ?_
  show ∫⁻ u, I.err (m'.out T I u) ∂Measure.dirac () ≤ _
  rw [lintegral_dirac]; rfl

lemma VTrand_exact_le (L μ α D : ℝ) (T : ℕ) :
    VTrand (ExactInst L μ α D) T ≤ VTrand (Admissible L μ α D) T := by
  refine le_iInf fun m => le_iInf fun hm => ?_
  refine iInf_le_of_le m (iInf_le_of_le (fun n I hI => hm n I hI.1) ?_)
  exact iSup_mono fun n => iSup_mono fun I => iSup_le fun hI => le_iSup_of_le hI.1 le_rfl

lemma VTdet_exact_le (L μ α D : ℝ) (T : ℕ) :
    VTdet (ExactInst L μ α D) T ≤ VTdet (Admissible L μ α D) T := by
  refine le_iInf fun m => le_iInf fun hm => ?_
  refine iInf_le_of_le m (iInf_le_of_le (fun n I hI => hm n I hI.1) ?_)
  exact iSup_mono fun n => iSup_mono fun I => iSup_le fun hI => le_iSup_of_le hI.1 le_rfl

/-- Inverting two-sided rate bounds: the minimum number of calls for accuracy `ε`. -/
lemma callsFor_bounds {V : ℕ → ENNReal} {cl cu : ℝ} {T₀ : ℕ} (hcu : 0 ≤ cu)
    (hlow : ∀ T : ℕ, ENNReal.ofReal (cl / ((T:ℝ) + 1) ^ 4) ≤ V T)
    (hup : ∀ T : ℕ, T₀ ≤ T → V T ≤ ENNReal.ofReal (cu / ((T:ℝ) + 1) ^ 4)) {ε : ℝ} (hε : 0 < ε) :
    fourth (cl / ε) ≤ (callsFor V ε : ℝ) + 1 ∧ callsFor V ε ≤ max T₀ ⌈fourth (cu / ε)⌉₊ := by
  set Ts := max T₀ ⌈fourth (cu / ε)⌉₊
  have hTs : V Ts ≤ ENNReal.ofReal ε := by
    refine (hup Ts (le_max_left _ _)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : fourth (cu / ε) ≤ (Ts : ℝ) + 1 := by
      have := Nat.le_ceil (fourth (cu / ε))
      have h2 : (⌈fourth (cu / ε)⌉₊ : ℝ) ≤ Ts := by exact_mod_cast le_max_right _ _
      linarith
    have h4 : cu / ε ≤ ((Ts : ℝ) + 1) ^ 4 := by
      rw [← fourth_pow (div_nonneg hcu hε.le)]
      exact pow_le_pow_left₀ (fourth_nonneg _) h1 4
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hε] at h4
    linarith
  have hmem : Ts ∈ {T | V T ≤ ENNReal.ofReal ε} := hTs
  refine ⟨?_, Nat.sInf_le hmem⟩
  have hN := Nat.sInf_mem ⟨Ts, hmem⟩
  have hb := (hlow (callsFor V ε)).trans hN
  rw [ENNReal.ofReal_le_ofReal_iff hε.le, div_le_iff₀ (by positivity)] at hb
  have h4 : cl / ε ≤ ((callsFor V ε : ℝ) + 1) ^ 4 := by
    rw [div_le_iff₀ hε]; linarith
  calc fourth (cl / ε) ≤ fourth (((callsFor V ε : ℝ) + 1) ^ 4) := fourth_mono h4
    _ = (callsFor V ε : ℝ) + 1 := fourth_pow_four (by positivity)

open QTree in
lemma log_two_add_pow_four_le {T : ℝ} (hT : 1 ≤ T) : Real.log (2 + T^4) ≤ 2 + 8 * Real.sqrt T := by
  have hT0 : 0 < T := by linarith
  have hT4 : 1 ≤ T^4 := one_le_pow₀ hT
  have h1 : 2 + T^4 ≤ 3 * T^4 := by linarith
  have h2 : Real.log (2 + T^4) ≤ Real.log (3 * T^4) := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
  have h3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3); linarith
  have h4 : Real.log T ≤ 2 * Real.sqrt T := by
    have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT0
    have h5 := Real.log_le_sub_one_of_pos hs
    have hlog : Real.log (Real.sqrt T) = Real.log T / 2 := Real.log_sqrt hT0.le
    linarith
  push_cast at h2
  linarith

open QTree

/-- The accelerated method of `prop:accelerated` with accuracy `ε`, as a deterministic method
whose probe loops have fuel `F`. -/
noncomputable def accMethod (L μ α D ε : ℝ) (F : ℕ) : DetMethod where
  strat _ xin := toStrategy ((accSolveT xin L μ α D ε F).bind fun st => .done st.y) (0, 0) xin

/-- **Upper half of `cor:main` with the accelerated outer loop.** For
`T ≥ (72000(1+128/(αD)³)√(κ/(αD))+3)²`, the accelerated method with
`ε_T = 18200⁴(1+128/(αD)³)⁴ κ√κ L/(α²T⁴)` makes at most `T` calls and has error at most `ε_T`
on every admissible instance in every dimension. -/
theorem VTdet_upper_acc {L μ α D : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hα : 0 < α) (hD : 0 < α * D)
    (hD2 : α * D ≤ 2) {T : ℕ}
    (hT : (72000 * (1 + 128 / (α * D) ^ 3) * Real.sqrt (L / μ / (α * D)) + 3) ^ 2 ≤ T) :
    VTdet (Admissible L μ α D) T ≤ ENNReal.ofReal (18200 ^ 4 * (1 + 128 / (α * D) ^ 3) ^ 4 *
      (L / μ * Real.sqrt (L / μ)) * L / (α ^ 2 * (T:ℝ) ^ 4)) := by
  set κ := L / μ with hκ
  set A' := 1 + 128 / (α * D) ^ 3 with hA'
  set ε := 18200 ^ 4 * A' ^ 4 * (κ * Real.sqrt κ) * L / (α ^ 2 * (T:ℝ) ^ 4) with hεdef
  have hL : 0 < L := hμ.trans_le hμL
  have hκ1 : 1 ≤ κ := by rw [hκ, le_div_iff₀ hμ]; linarith
  have hκ0 : 0 < κ := by linarith
  have hA'1 : 1 ≤ A' := by rw [hA']; have : 0 ≤ 128 / (α * D) ^ 3 := by positivity
                           linarith
  have hDpos : 0 < D := by by_contra h; push Not at h; nlinarith
  have hsq1 : 1 ≤ Real.sqrt κ := Real.one_le_sqrt.2 hκ1
  have hT1 : (1:ℝ) ≤ T := by
    have : (1:ℝ) ≤ (72000 * A' * Real.sqrt (κ / (α * D)) + 3) ^ 2 := by
      have : (0:ℝ) ≤ 72000 * A' * Real.sqrt (κ / (α * D)) := by positivity
      nlinarith
    linarith
  have hTpos : (0:ℝ) < T := by linarith
  have hε : 0 < ε := by rw [hεdef]; positivity
  -- the call bound of the accelerated method is at most `T`
  have hbudget : 3 + A' * (4500 * Real.sqrt (κ / (α * D)) * Real.log (2 + L * D ^ 2 / ε)
      + 9100 * fourth (κ * Real.sqrt κ) * fourth (L / (α ^ 2 * ε))) ≤ T := by
    -- the fourth-root term equals `T/2`
    have hf : fourth (κ * Real.sqrt κ) * fourth (L / (α ^ 2 * ε)) = T / (18200 * A') := by
      rw [← fourth_mul (by positivity) (by positivity)]
      have : κ * Real.sqrt κ * (L / (α ^ 2 * ε)) = (T / (18200 * A')) ^ 4 := by
        rw [hεdef]; field_simp
      rw [this, fourth_pow_four (by positivity)]
    -- the logarithmic term is at most `T/2`
    have hratio : L * D ^ 2 / ε ≤ (T:ℝ) ^ 4 := by
      have h1 : (α * D) ^ 2 ≤ 4 := by
        nlinarith [mul_nonneg (sub_nonneg.2 hD2) (by linarith : (0:ℝ) ≤ 2 + α * D)]
      have h3 : 1 ≤ κ * Real.sqrt κ := by nlinarith
      have h5 : (1:ℝ) ≤ A' ^ 4 * (κ * Real.sqrt κ) := by
        have h2 : 1 ≤ A' ^ 4 := one_le_pow₀ hA'1
        nlinarith
      have hX : L * D ^ 2 * α ^ 2 ≤ 18200 ^ 4 * A' ^ 4 * (κ * Real.sqrt κ) * L := by
        have e1 : L * D ^ 2 * α ^ 2 = L * (α * D) ^ 2 := by ring
        have e2 : 18200 ^ 4 * A' ^ 4 * (κ * Real.sqrt κ) * L = L * (18200 ^ 4 * (A' ^ 4 * (κ * Real.sqrt κ))) := by ring
        rw [e1, e2]
        apply mul_le_mul_of_nonneg_left _ hL.le
        nlinarith
      rw [div_le_iff₀ hε, hεdef,
        show (T:ℝ) ^ 4 * (18200 ^ 4 * A' ^ 4 * (κ * Real.sqrt κ) * L / (α ^ 2 * (T:ℝ) ^ 4)) =
          18200 ^ 4 * A' ^ 4 * (κ * Real.sqrt κ) * L / α ^ 2 by field_simp,
        le_div_iff₀ (by positivity)]
      exact hX
    have hlog : Real.log (2 + L * D ^ 2 / ε) ≤ 2 + 8 * Real.sqrt T :=
      (Real.log_le_log (by positivity) (by linarith)).trans (log_two_add_pow_four_le hT1)
    set A := 4500 * A' * Real.sqrt (κ / (α * D)) with hAdef
    have hA0 : 0 ≤ A := by positivity
    have hx : 16 * A + 3 ≤ Real.sqrt T := by
      rw [show 16 * A + 3 = 72000 * A' * Real.sqrt (κ / (α * D)) + 3 by rw [hAdef]; ring]
      exact Real.le_sqrt_of_sq_le hT
    have hxT : Real.sqrt T ^ 2 = T := Real.sq_sqrt hTpos.le
    have hpart : 3 + A * (2 + 8 * Real.sqrt T) ≤ T / 2 := by nlinarith [Real.sqrt_nonneg (T:ℝ)]
    have e1 : A' * (4500 * Real.sqrt (κ / (α * D)) * Real.log (2 + L * D ^ 2 / ε)
        + 9100 * fourth (κ * Real.sqrt κ) * fourth (L / (α ^ 2 * ε)))
        = A * Real.log (2 + L * D ^ 2 / ε) + T / 2 := by
      rw [show 9100 * fourth (κ * Real.sqrt κ) * fourth (L / (α ^ 2 * ε)) =
        9100 * (fourth (κ * Real.sqrt κ) * fourth (L / (α ^ 2 * ε))) by ring, hf, hAdef]
      field_simp; ring
    rw [e1]
    have : A * Real.log (2 + L * D ^ 2 / ε) ≤ A * (2 + 8 * Real.sqrt T) :=
      mul_le_mul_of_nonneg_left hlog hA0
    linarith
  have key : ∀ (n : ℕ) (I : Inst n), Admissible L μ α D I →
      (accMethod L μ α D ε (T + 1)).out T I ∈ I.S ∧
      I.err ((accMethod L μ α D ε (T + 1)).out T I) ≤ ENNReal.ofReal ε := by
    intro n I hI
    obtain ⟨hg, hLip, hlow, hK, hc, hs, hdiam, hlmo, hx⟩ := hI
    have ho : SupportOracle I.S (atomOf (I.oracle ())) := by
      intro p
      refine ⟨(hlmo (-p)).1, fun z hz => ?_⟩
      have := (hlmo (-p)).2 z hz
      simp only [inner_neg_left] at this
      show ⟪p, z⟫_ℝ ≤ ⟪p, I.lmo (-p)⟫_ℝ
      linarith
    have hDp : 0 < D := hDpos
    obtain ⟨hmem, hopt, -, hcount⟩ := accelerated_upper_bound I.f (gradOf (I.oracle ()))
      (atomOf (I.oracle ())) hμ hμL hα hDp hε hg hLip hlow hK hc hs hdiam ho I.xin hx
    have hcount' : ((accSolve (atomOf (I.oracle ())) (gradOf (I.oracle ())) I.xin L μ α D ε).atoms : ℝ)
        + (accSolve (atomOf (I.oracle ())) (gradOf (I.oracle ())) I.xin L μ α D ε).grads ≤ T :=
      hcount.trans hbudget
    have hcnt : (accSolve (atomOf (I.oracle ())) (gradOf (I.oracle ())) I.xin L μ α D ε).atoms +
        (accSolve (atomOf (I.oracle ())) (gradOf (I.oracle ())) I.xin L μ α D ε).grads ≤ T := by
      exact_mod_cast hcount'
    -- the gap tests pass (geometry)
    have hex : gradOf (I.oracle ()) I.xin ≠ 0 → CertExists (atomOf (I.oracle ()))
        ((1/2:ℝ) • atomOf (I.oracle ()) (-gradOf (I.oracle ()) I.xin) +
          (1/2:ℝ) • atomOf (I.oracle ()) (gradOf (I.oracle ()) I.xin)) D α := by
      intro hz e t he heD ht
      obtain ⟨hr, hb, -⟩ := init_inball hK hα hs ho hdiam hDp hz
      exact cert_index_good hK hc hα hs ho t _ hr hb hdiam he heD ht
    have hsp := accSolveT_spec (I.oracle ()) I.xin hL hDp hα hex (F := T + 1) (ε := ε) (μ := μ)
      (by omega)
    have hout : (accMethod L μ α D ε (T + 1)).out T I =
        (accSolve (atomOf (I.oracle ())) (gradOf (I.oracle ())) I.xin L μ α D ε).y := by
      unfold DetMethod.out accMethod
      rw [toStrategy_run _ _ _ _ _ (by rw [calls_bind, hsp.2, calls_done, add_zero]; exact hcnt),
        eval_bind, hsp.1, eval_done]
    rw [hout]
    refine ⟨hmem, iSup₂_le fun z hz => ENNReal.ofReal_le_ofReal ?_⟩
    linarith [hopt z hz]
  refine iInf_le_of_le (accMethod L μ α D ε (T + 1)) (iInf_le_of_le (fun n I hI => (key n I hI).1) ?_)
  exact iSup_le fun n => iSup_le fun I => iSup_le fun hI => (key n I hI).2

/-- Accelerated form of `cor:main`, used by the packaged `matching_complexity` below. For fixed
`0 < μ ≤ L` and `0 < αD < 2`, with `κ = L/μ`:
* the four versions of `eq:complexity` (randomized or deterministic methods; all admissible
  instances or only those attaining the constants exactly) are ordered as stated;
* `V_T ≥ c_low L/(α²(T+1)⁴)` for every `T`, already for randomized methods on exact instances,
  with `c_low = c₀ min{(αD)², (1-αD/2)³}`;
* `V_T ≤ c_up L/(α²(T+1)⁴)` for `T ≥ T₀ = ⌈(72000(1+128/(αD)³)√(κ/(αD))+3)²⌉`, even for
  deterministic methods on all admissible instances, with the accelerated outer loop and
  `c_up = 16·18200⁴(1+128/(αD)³)⁴κ√κ`;
* hence `V_T = Θ_{κ,αD}(L/(α²(T+1)⁴))` for each version, and the minimum number of calls for
  accuracy `ε` satisfies `fourth(c_low L/(α²ε)) ≤ N(ε)+1` and
  `N(ε) ≤ max(T₀, ⌈fourth(c_up L/(α²ε))⌉)`, i.e. `eq:intro-rate`. -/
theorem matching_complexity_acc {L μ α D : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hα : 0 < α)
    (hD : 0 < α * D) (hD2 : α * D < 2) :
    let κ := L / μ
    let cLow := lowerConst * min ((α * D) ^ 2) ((1 - α * D / 2) ^ 3)
    let cUp := 16 * 18200 ^ 4 * (1 + 128 / (α * D) ^ 3) ^ 4 * (κ * Real.sqrt κ)
    let T₀ := ⌈(72000 * (1 + 128 / (α * D) ^ 3) * Real.sqrt (κ / (α * D)) + 3) ^ 2⌉₊
    (∀ T, VTrand (ExactInst L μ α D) T ≤ VTrand (Admissible L μ α D) T ∧
      VTrand (Admissible L μ α D) T ≤ VTdet (Admissible L μ α D) T ∧
      VTrand (ExactInst L μ α D) T ≤ VTdet (ExactInst L μ α D) T ∧
      VTdet (ExactInst L μ α D) T ≤ VTdet (Admissible L μ α D) T) ∧
    (∀ T : ℕ, ENNReal.ofReal (cLow * L / (α ^ 2 * ((T:ℝ) + 1) ^ 4)) ≤
      VTrand (ExactInst L μ α D) T) ∧
    (∀ T : ℕ, T₀ ≤ T → VTdet (Admissible L μ α D) T ≤
      ENNReal.ofReal (cUp * L / (α ^ 2 * ((T:ℝ) + 1) ^ 4))) ∧
    (∀ V : ℕ → ENNReal, (∀ T, VTrand (ExactInst L μ α D) T ≤ V T) →
      (∀ T, V T ≤ VTdet (Admissible L μ α D) T) → ∀ ε > 0,
        fourth (cLow * L / (α ^ 2 * ε)) ≤ (callsFor V ε : ℝ) + 1 ∧
        callsFor V ε ≤ max T₀ ⌈fourth (cUp * L / (α ^ 2 * ε))⌉₊) := by
  intro κ cLow cUp T₀
  have hL : 0 < L := hμ.trans_le hμL
  have hκ : 0 < κ := div_pos hL hμ
  have hcLow : 0 ≤ cLow := by
    have : 0 ≤ lowerConst := by unfold lowerConst; positivity
    have h3 : 0 ≤ 1 - α * D / 2 := by linarith
    exact mul_nonneg this (le_min (sq_nonneg _) (pow_nonneg h3 3))
  have hcUp : 0 ≤ cUp := by positivity
  have hlow : ∀ T : ℕ, ENNReal.ofReal (cLow * L / (α ^ 2 * ((T:ℝ) + 1) ^ 4)) ≤
      VTrand (ExactInst L μ α D) T := fun T =>
    (ENNReal.ofReal_le_ofReal (lowerRate_ge hL.le hα T)).trans (VTrand_lower hμ hμL hα hD hD2 T)
  have hup : ∀ T : ℕ, T₀ ≤ T → VTdet (Admissible L μ α D) T ≤
      ENNReal.ofReal (cUp * L / (α ^ 2 * ((T:ℝ) + 1) ^ 4)) := by
    intro T hT
    have hT' : (72000 * (1 + 128 / (α * D) ^ 3) * Real.sqrt (κ / (α * D)) + 3) ^ 2 ≤ (T:ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hT)
    refine (VTdet_upper_acc hμ hμL hα hD hD2.le hT').trans (ENNReal.ofReal_le_ofReal ?_)
    have hT1 : (1:ℝ) ≤ T := by
      have : (0:ℝ) ≤ 72000 * (1 + 128 / (α * D) ^ 3) * Real.sqrt (κ / (α * D)) := by positivity
      nlinarith
    have h6 : ((T:ℝ) + 1) ^ 4 ≤ 16 * (T:ℝ) ^ 4 := by
      have : (T:ℝ) + 1 ≤ 2 * (T:ℝ) := by linarith
      calc ((T:ℝ) + 1) ^ 4 ≤ (2 * (T:ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) this 4
        _ = 16 * (T:ℝ) ^ 4 := by ring
    have hX : 0 ≤ 18200 ^ 4 * (1 + 128 / (α * D) ^ 3) ^ 4 * (κ * Real.sqrt κ) * L := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    show 18200 ^ 4 * (1 + 128 / (α * D) ^ 3) ^ 4 * (κ * Real.sqrt κ) * L * (α ^ 2 * ((T:ℝ) + 1) ^ 4) ≤
      16 * 18200 ^ 4 * (1 + 128 / (α * D) ^ 3) ^ 4 * (κ * Real.sqrt κ) * L * (α ^ 2 * (T:ℝ) ^ 4)
    have := mul_le_mul_of_nonneg_left h6 (mul_nonneg hX (sq_nonneg α))
    nlinarith
  refine ⟨fun T => ⟨VTrand_exact_le L μ α D T, VTrand_le_VTdet _ T, VTrand_le_VTdet _ T,
    VTdet_exact_le L μ α D T⟩, hlow, hup, fun V hV1 hV2 ε hε => ?_⟩
  have := callsFor_bounds (V := V) (cl := cLow * L / α ^ 2) (cu := cUp * L / α ^ 2) (T₀ := T₀)
    (by positivity)
    (fun T => by
      rw [div_div]; exact (hlow T).trans (hV1 T))
    (fun T hT => by
      rw [div_div]; exact (hV2 T).trans (hup T hT)) hε
  simp only [div_div] at this
  exact this

/-- One gradient at the starting point, then the atom in that direction: two calls. -/
def twoCallTree {n : ℕ} (xin : Rn n) : QTree (Rn n × Rn n) (ℝ × Rn n × Rn n) (Rn n) :=
  .ask (xin, 0) fun a => .ask (0, a.2.1) fun b => .done b.2.2

/-- The two-call method of the proof of `cor:main`, as a deterministic method in every
dimension. -/
noncomputable def twoCallMethod : DetMethod where
  strat _ xin := toStrategy (twoCallTree xin) (0, 0) xin

lemma twoCallMethod_out {n : ℕ} (I : Inst n) {T : ℕ} (hT : 2 ≤ T) :
    twoCallMethod.out T I = I.lmo (I.g I.xin) := by
  unfold DetMethod.out twoCallMethod
  rw [toStrategy_run _ _ _ _ _ (by simp [twoCallTree]; omega)]
  simp [twoCallTree, Inst.oracle]

/-- With at least two calls, one gradient and the atom in its direction leave error at most
`LD²/2` on every admissible instance. -/
theorem VTdet_upper_two {L μ α D : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) {T : ℕ} (hT : 2 ≤ T) :
    VTdet (Admissible L μ α D) T ≤ ENNReal.ofReal (L * D ^ 2 / 2) := by
  have key : ∀ (n : ℕ) (I : Inst n), Admissible L μ α D I →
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

/-- **Upper half of `cor:main` without acceleration.** For every `T ≥ 2`,
`V_T ≤ 16·2080⁴(1+128/(αD)³)⁴ κ⁵ L/(α²(T+1)⁴)`. -/
theorem VTdet_upper_basic {L μ α D : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hα : 0 < α)
    (hD : 0 < α * D) (hD2 : α * D ≤ 2) {T : ℕ} (hT : 2 ≤ T) :
    VTdet (Admissible L μ α D) T ≤ ENNReal.ofReal (16 * 2080 ^ 4 * (1 + 128 / (α * D) ^ 3) ^ 4 *
      (L / μ) ^ 5 * L / (α ^ 2 * ((T:ℝ) + 1) ^ 4)) := by
  have hL : 0 < L := hμ.trans_le hμL
  set A := 1 + 128 / (α * D) ^ 3 with hAdef
  set κ := L / μ with hκdef
  have hκ1 : 1 ≤ κ := (one_le_div hμ).2 hμL
  have hA1 : 1 ≤ A := by
    have : 0 ≤ 128 / (α * D) ^ 3 := by positivity
    linarith
  have hT0 : (0:ℝ) < (T:ℝ) + 1 := by positivity
  by_cases h11 : 11 ≤ T
  · refine (VTdet_upper hμ hμL hα hD (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hT' : (11:ℝ) ≤ T := by exact_mod_cast h11
    have hT5 : (0:ℝ) < (T:ℝ) - 5 := by linarith
    have h6 : ((T:ℝ) + 1) ^ 4 ≤ 16 * ((T:ℝ) - 5) ^ 4 := by
      have : (T:ℝ) + 1 ≤ 2 * ((T:ℝ) - 5) := by linarith
      calc ((T:ℝ) + 1) ^ 4 ≤ (2 * ((T:ℝ) - 5)) ^ 4 := pow_le_pow_left₀ (by positivity) this 4
        _ = 16 * ((T:ℝ) - 5) ^ 4 := by ring
    have hX : 0 ≤ 2080 ^ 4 * A ^ 4 * κ ^ 5 * L := by positivity
    have heq : κ * L * (2080 * A * κ) ^ 4 = 2080 ^ 4 * A ^ 4 * κ ^ 5 * L := by ring
    rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left h6 (mul_nonneg hX (sq_nonneg α))
    nlinarith
  · push Not at h11
    refine (VTdet_upper_two hμ hμL hT).trans (ENNReal.ofReal_le_ofReal ?_)
    have hT10 : (T:ℝ) + 1 ≤ 11 := by
      have : (T:ℝ) ≤ 10 := by exact_mod_cast Nat.lt_succ_iff.1 h11
      linarith
    have hT4 : ((T:ℝ) + 1) ^ 4 ≤ 11 ^ 4 := pow_le_pow_left₀ hT0.le hT10 4
    have hαD : (α * D) ^ 2 ≤ 4 := by nlinarith
    have hbig : (1:ℝ) ≤ A ^ 4 * κ ^ 5 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA1) (one_le_pow₀ hκ1)
    rw [le_div_iff₀ (by positivity)]
    have hprod : (α * D) ^ 2 * ((T:ℝ) + 1) ^ 4 ≤ 4 * 11 ^ 4 :=
      mul_le_mul hαD hT4 (by positivity) (by norm_num)
    calc L * D ^ 2 / 2 * (α ^ 2 * ((T:ℝ) + 1) ^ 4)
        = L * ((α * D) ^ 2 * ((T:ℝ) + 1) ^ 4) / 2 := by ring
      _ ≤ L * (4 * 11 ^ 4) / 2 := by gcongr
      _ ≤ 16 * 2080 ^ 4 * (A ^ 4 * κ ^ 5) * L := by nlinarith
      _ = 16 * 2080 ^ 4 * A ^ 4 * κ ^ 5 * L := by ring

/-- **`cor:main`**, packaged: the four versions of `eq:complexity` are ordered; the lower bound
holds for every `T`; the upper bound with `κ⁵` holds for every `T ≥ 2`, and with the accelerated
`κ^{3/2}` for `T ≥ T₀`; and the minimum number of calls for accuracy `ε` (`eq:calls`) is
bracketed accordingly. -/
theorem matching_complexity {L μ α D : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hα : 0 < α)
    (hD : 0 < α * D) (hD2 : α * D < 2) :
    let κ := L / μ
    let cLow := lowerConst * min ((α * D) ^ 2) ((1 - α * D / 2) ^ 3)
    let cUp := 16 * 2080 ^ 4 * (1 + 128 / (α * D) ^ 3) ^ 4 * κ ^ 5
    let cAcc := 16 * 18200 ^ 4 * (1 + 128 / (α * D) ^ 3) ^ 4 * (κ * Real.sqrt κ)
    let T₀ := ⌈(72000 * (1 + 128 / (α * D) ^ 3) * Real.sqrt (κ / (α * D)) + 3) ^ 2⌉₊
    (∀ T, VTrand (ExactInst L μ α D) T ≤ VTrand (Admissible L μ α D) T ∧
      VTrand (Admissible L μ α D) T ≤ VTdet (Admissible L μ α D) T ∧
      VTrand (ExactInst L μ α D) T ≤ VTdet (ExactInst L μ α D) T ∧
      VTdet (ExactInst L μ α D) T ≤ VTdet (Admissible L μ α D) T) ∧
    (∀ T : ℕ, ENNReal.ofReal (cLow * L / (α ^ 2 * ((T:ℝ) + 1) ^ 4)) ≤
      VTrand (ExactInst L μ α D) T) ∧
    (∀ T : ℕ, 2 ≤ T → VTdet (Admissible L μ α D) T ≤
      ENNReal.ofReal (cUp * L / (α ^ 2 * ((T:ℝ) + 1) ^ 4))) ∧
    (∀ T : ℕ, T₀ ≤ T → VTdet (Admissible L μ α D) T ≤
      ENNReal.ofReal (cAcc * L / (α ^ 2 * ((T:ℝ) + 1) ^ 4))) ∧
    (∀ V : ℕ → ENNReal, (∀ T, VTrand (ExactInst L μ α D) T ≤ V T) →
      (∀ T, V T ≤ VTdet (Admissible L μ α D) T) → ∀ ε > 0,
        fourth (cLow * L / (α ^ 2 * ε)) ≤ (callsFor V ε : ℝ) + 1 ∧
        callsFor V ε ≤ max 2 ⌈fourth (cUp * L / (α ^ 2 * ε))⌉₊ ∧
        callsFor V ε ≤ max T₀ ⌈fourth (cAcc * L / (α ^ 2 * ε))⌉₊) := by
  intro κ cLow cUp cAcc T₀
  obtain ⟨hord, hlow, hacc, hcalls⟩ := matching_complexity_acc hμ hμL hα hD hD2
  have hL : 0 < L := hμ.trans_le hμL
  have hcUp : 0 ≤ cUp := by positivity
  have hup : ∀ T : ℕ, 2 ≤ T → VTdet (Admissible L μ α D) T ≤
      ENNReal.ofReal (cUp * L / (α ^ 2 * ((T:ℝ) + 1) ^ 4)) := fun T hT =>
    VTdet_upper_basic hμ hμL hα hD hD2.le hT
  refine ⟨hord, hlow, hup, hacc, fun V hV1 hV2 ε hε => ?_⟩
  obtain ⟨hlo, hupacc⟩ := hcalls V hV1 hV2 ε hε
  have := callsFor_bounds (V := V) (cl := cLow * L / α ^ 2) (cu := cUp * L / α ^ 2) (T₀ := 2)
    (by positivity)
    (fun T => by rw [div_div]; exact (hlow T).trans (hV1 T))
    (fun T hT => by rw [div_div]; exact (hV2 T).trans (hup T hT)) hε
  simp only [div_div] at this
  exact ⟨hlo, this.2, hupacc⟩

end Lemmata.LinearOracleStronglyConvex.Proof
