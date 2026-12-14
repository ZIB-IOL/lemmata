module

public import Lemmata.LinearOracleStronglyConvex.Proof.UCLower
public import Lemmata.LinearOracleStronglyConvex.Proof.TightSimulation
public import Lemmata.LinearOracleStronglyConvex.Proof.TightDiscovery

@[expose] public section

/-! **The tight lower bound for `(α, q)`-uniformly convex sets.**

The lift with raised ranks and a weighted `z`-coordinate (`TightDefs`) has a hidden summand of
diameter `2ζ = O(d^{-3/2})` at curvature radius `2`, so it may be scaled by a factor of order
`(α ζ^{q-2})^{-1/(q-1)}` (`liftedZ_uc`). A method for the lifted family with `T` calls is turned
into a method for the original family with `2T+1` calls: `T+1` indicator queries locate the raised
ranks (`discovery_spec`), then every lifted call is answered from one original call
(`liftedZ_lmo_eq`). The estimation bound of the original family at horizon `2T+1`
(`estimator_randomized_gen`) and the loss inequality give `tight_core`, and the choice of the
scales gives `uc_tight_lower_bound`, of order `T^{-(q+2)/(q-1)}`: the exponent of the upper bound
`uc_upper_bound`. -/

namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace Pointwise
open Lemmata.FrankWolfe (IsUniformlyConvexSet)
open Lemmata.DistributionalLowerBounds.Proof MeasureTheory

/-! ### Uniform convexity of the lifted body -/

lemma liftedBodyZ_eq_add {d : ℕ} (w : Fin d → ℝ) (a b c C η R : ℝ) :
    liftedBodyZ w a b c C η R
      = (R*η) • hiddenSummandZ w a b c C + (R*(1-η)) • publicSummand d a := by
  ext y; constructor
  · rintro ⟨_, ⟨h, hh, p, hp, rfl⟩, rfl⟩
    exact ⟨(R*η) • h, ⟨h, hh, rfl⟩, (R*(1-η)) • p, ⟨p, hp, rfl⟩, by
      simp only [smul_add, smul_smul]⟩
  · rintro ⟨_, ⟨h, hh, rfl⟩, _, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨η • h + (1-η) • p, ⟨h, hh, p, hp, rfl⟩, by simp only [smul_add, smul_smul]⟩

lemma liftedZ_convex {d : ℕ} (hd : 0 < d) {w : Fin d → ℝ} {a b c C η R : ℝ} (hw : ∀ i, 0 ≤ w i)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hab : a ^ 2 + b ^ 2 = 1)
    (hnorm : ∑ i, w i ^ 2 + 2 * C ^ 2 = 1) : Convex ℝ (liftedBodyZ w a b c C η R) := by
  rw [liftedBodyZ_eq_add]
  have hP : Convex ℝ (publicSummand d a) := by
    rw [publicSummand_eq_iInter hd ha]; exact convex_iInter fun v => convex_closedBall _ _
  exact ((hiddenZ_convex hw ha hb hc hab hnorm).smul _).add (hP.smul _)

/-- Uniform convexity of the lifted body with the weighted hidden summand, when both scaled
summands satisfy the `(2^{q-1}α, q)` bound obtained from their curvature (`1/2` and `1`) and their
diameters (`2ζ` and `2b`). -/
theorem liftedZ_uc {d : ℕ} (hd : 0 < d) {w : Fin d → ℝ} {a b c C η R α q ζ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hab : a ^ 2 + b ^ 2 = 1) (hnorm : ∑ i, w i ^ 2 + 2 * C ^ 2 = 1)
    (hη0 : 0 < η) (hη1 : η < 1) (hR : 0 < R) (hα : 0 ≤ α) (hq : 2 ≤ q) (hζ : 0 < ζ)
    (hnormH : ∀ y ∈ hiddenSummandZ w a b c C, ‖y‖ ≤ ζ)
    (hHc : 2 ^ (q-1) * α ≤ 1 / 2 / (R*η) / (2 * (2 * (R*η) * ζ) ^ (q-2)))
    (hPc : 2 ^ (q-1) * α ≤ 1 / (2 * (R*(1-η)) * (2 * (R*(1-η)) * b) ^ (q-2))) :
    IsUniformlyConvexSet (liftedBodyZ w a b c C η R) α q := by
  rw [liftedBodyZ_eq_add]
  have hRH : 0 < R*η := mul_pos hR hη0
  have hRP : 0 < R*(1-η) := mul_pos hR (by linarith)
  have hHcur := hiddenZ_curved_half hw ha.le hb.le hc hc1 hab hnorm (C := C)
  have hPcur : Curved (publicSummand d a) 1 := by
    rw [publicSummand_eq_iInter hd ha.le]
    exact curved_iInter fun v => closedBall_one_curved _
  have hHconv := hiddenZ_convex hw ha.le hb.le hc hab hnorm (C := C)
  have hPconv : Convex ℝ (publicSummand d a) := by
    rw [publicSummand_eq_iInter hd ha.le]
    exact convex_iInter fun v => convex_closedBall _ _
  -- the hidden part
  have hH : IsUniformlyConvexSet ((R*η) • hiddenSummandZ w a b c C) (2 ^ (q-1) * α) q := by
    have hcs := curved_smul hRH hHcur
    have hΔ : 0 < 2 * (R*η) * ζ := by positivity
    have hdist : ∀ x ∈ (R*η) • hiddenSummandZ w a b c C, ∀ z ∈ (R*η) • hiddenSummandZ w a b c C,
        ‖x - z‖ ≤ 2 * (R*η) * ζ := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩
      have h1 := hnormH x hx
      have h2 := hnormH z hz
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hRH]
      nlinarith [norm_sub_le x z]
    have hu := uc_of_curved (by positivity) hΔ hq hcs hdist
    exact uc_mono (hHconv.smul _) (by positivity) hHc hu
  -- the public part
  have hP : IsUniformlyConvexSet ((R*(1-η)) • publicSummand d a) (2 ^ (q-1) * α) q := by
    have hcs := curved_smul hRP hPcur
    have hΔ : 0 < 2 * (R*(1-η)) * b := by positivity
    have hdist : ∀ x ∈ (R*(1-η)) • publicSummand d a, ∀ z ∈ (R*(1-η)) • publicSummand d a,
        ‖x - z‖ ≤ 2 * (R*(1-η)) * b := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩
      have h1 := public_norm_le ha.le hb.le hab hx
      have h2 := public_norm_le ha.le hb.le hab hz
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hRP]
      nlinarith [norm_sub_le x z]
    have hu := uc_of_curved (by positivity) hΔ hq hcs hdist
    apply uc_mono (hPconv.smul _) (by positivity) _ hu
    calc 2 ^ (q-1) * α ≤ 1 / (2 * (R*(1-η)) * (2 * (R*(1-η)) * b) ^ (q-2)) := hPc
      _ = 1 / (R*(1-η)) / (2 * (2 * (R*(1-η)) * b) ^ (q-2)) := by field_simp
  exact uc_add hα (by linarith) (hHconv.smul _) (hPconv.smul _) hH hP

/-! ### The core bound -/

/-- A norm bound on the weighted hidden summand that needs no assumption on `c`. -/
lemma hiddenZ_norm_le_crude {d : ℕ} {w : Fin d → ℝ} {a b c C : ℝ} (hw : ∀ i, 0 ≤ w i)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hC : 0 ≤ C) {y : Lifted d}
    (hy : y ∈ hiddenSummandZ w a b c C) : ‖y‖ ≤ a * (Real.sqrt 2 * C) := by
  have h0 : 0 ≤ 2 * a * ∑ i, w i * |hor y i| + 2 * b * |tco y| + 2 * c * |zco y| := by
    have : 0 ≤ ∑ i, w i * |hor y i| := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (abs_nonneg _)
    positivity
  have hsq : ‖y‖ ^ 2 ≤ (a * (Real.sqrt 2 * C)) ^ 2 := by
    have h2 : (a * (Real.sqrt 2 * C)) ^ 2 = 2 * a ^ 2 * C ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring
    simp only [hiddenSummandZ, Set.mem_ofPred_eq] at hy
    rw [h2]; linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

lemma liftedZ_norm_le_crude {d : ℕ} {w : Fin d → ℝ} {a b c C η R : ℝ} (hw : ∀ i, 0 ≤ w i)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hC : 0 ≤ C) (hab : a ^ 2 + b ^ 2 = 1)
    (hη : η ∈ Set.Icc (0:ℝ) 1) (hR : 0 ≤ R) {y : Lifted d}
    (hy : y ∈ liftedBodyZ w a b c C η R) :
    ‖y‖ ≤ R * (η * (a * (Real.sqrt 2 * C)) + (1 - η) * b) := by
  obtain ⟨_, ⟨h, hh, p, hp, rfl⟩, rfl⟩ := hy
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hR]
  apply mul_le_mul_of_nonneg_left _ hR
  calc ‖η • h + (1 - η) • p‖ ≤ ‖η • h‖ + ‖(1 - η) • p‖ := norm_add_le _ _
    _ = η * ‖h‖ + (1 - η) * ‖p‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hη.1,
          abs_of_nonneg (sub_nonneg.2 hη.2)]
    _ ≤ η * (a * (Real.sqrt 2 * C)) + (1 - η) * b :=
        add_le_add (mul_le_mul_of_nonneg_left (hiddenZ_norm_le_crude hw ha hb hc hC hh) hη.1)
          (mul_le_mul_of_nonneg_left (public_norm_le ha hb hab hp) (sub_nonneg.2 hη.2))

/-- The estimate of the original optimizer built from a lifted output: the exact value on the
positions found in the first phase, the rescaled and shifted horizontal coordinate elsewhere. -/
noncomputable def tightOut {d : ℕ} (ρ2 W δ s : ℝ) (fm : Fin d → Option ℕ) (y : Lifted d)
    (i : Fin d) : ℝ :=
  (fm i).elim (hor y i / s - δ) (fun j => ρ2 * (W - hardC d * Real.sqrt (2 * ((j:ℝ) + 1))))

lemma tightDim_eq (T : ℕ) : tightDim T = 128 * (T + 1) := by
  simp only [tightDim, linearProofDimension]; ring

lemma tightDim_cast (T : ℕ) : (tightDim T : ℝ) = 128 * ((T:ℝ) + 1) := by
  rw [tightDim_eq]; push_cast; ring

set_option maxHeartbeats 1600000 in
/-- **Core of the tight lower bound.** For every choice of the lift parameters `(R, η, a, b, c)`
with `a² + b² = 1` and `0 ≤ c ≤ 1`, every valid method with `T` calls on the lifted family with
raised ranks (`m = T+2`, dimension `d = 128(T+1)`) has expected error at least
`L s² C₁²/(27648 d²)`, `s = Rηa`, and so does some fixed member. -/
theorem tight_core (T : ℕ) {L μ R η a b c : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hR : 0 < R)
    (hη : η ∈ Set.Icc (0:ℝ) 1) (hη0 : 0 < η) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hab : a ^ 2 + b ^ 2 = 1) :
    let d := tightDim T
    let m := T + 2
    let C₁ := truncC d m
    let M := truncA d m / (1 - truncRho d)
    let lam := truncRho d / (1 - truncRho d)
    let s := R * η * a
    let t₀ := R * (1 - η) * b
    let tc := t₀ + L * R * η * lam * b / μ
    let K : Equiv.Perm (Fin d) → Set (Lifted d) :=
      fun π => liftedBodyZ (truncWeight d m π) a b c C₁ η R
    let ystar : Equiv.Perm (Fin d) → Lifted d :=
      fun π => mkL (fun i => s * truncTarget d m π i) t₀ 0
    ∀ (O : Equiv.Perm (Fin d) → Lifted d → Lifted d),
      (∀ π P, O π P ∈ K π ∧ ∀ y ∈ K π, ⟪P, O π P⟫_ℝ ≤ ⟪P, y⟫_ℝ) → (∀ π, O π 0 = 0) →
      ∀ {U : Type} [MeasurableSpace U] (ν : Measure U) [IsProbabilityMeasure ν]
        (S : U → DeterministicAdaptiveStrategy (LQuery d) (LAnswer d) (Lifted d)),
        (∀ u π, (S u).run (liftedOracle L μ (s * M) tc O) π T ∈ K π) →
        (∀ π, Measurable fun u => (S u).run (liftedOracle L μ (s * M) tc O) π T) →
        L * s ^ 2 * (C₁ ^ 2 / (27648 * (d:ℝ) ^ 2)) ≤
          (FinitePMF.uniform _).expect (fun π => ∫ u,
            (liftObjective L μ (s * M) tc ((S u).run (liftedOracle L μ (s * M) tc O) π T)
              - liftObjective L μ (s * M) tc (ystar π)) ∂ν) ∧
        ∃ π, L * s ^ 2 * (C₁ ^ 2 / (27648 * (d:ℝ) ^ 2)) ≤ ∫ u,
            (liftObjective L μ (s * M) tc ((S u).run (liftedOracle L μ (s * M) tc O) π T)
              - liftObjective L μ (s * M) tc (ystar π)) ∂ν := by
  intro d m C₁ M lam s t₀ tc K ystar O hO hO0 U _ ν _ S hfeas hmeas
  have hdval : d = 128 * (T + 1) := tightDim_eq T
  have hd : 0 < d := by omega
  have hmd : m ≤ d := by simp only [m]; omega
  have hρ0 : 0 < truncRho d := truncRho_pos hd
  have hρ1 : truncRho d ≤ 1 / 3 := truncRho_le hd
  have hlam : 0 ≤ lam := div_nonneg hρ0.le (by linarith)
  have hs : 0 < s := by simp only [s]; positivity
  have hν : 0 < truncNorm d m := truncNorm_pos d m
  have hC₁ : 0 < C₁ := truncC_pos d m
  -- geometry of each instance
  have hgeom : ∀ π, ystar π ∈ K π ∧ ∀ y ∈ K π,
      L / 2 * ∑ i, (hor y i - s * truncTarget d m π i) ^ 2 ≤
        liftObjective L μ (s * M) tc y - liftObjective L μ (s * M) tc (ystar π) :=
    fun π => liftedZ_optimizer_loss hd (trunc_baseFacts hd hmd π) (trunc_stationarity hd π) hlam
      ha.le hb.le hc hab hη hR.le hL.le hμ
  -- the reduction to the original family at horizon `2T+1`
  set ρ2 : ℝ := truncRho d / truncNorm d m with hρ2
  set W : ℝ := hardTopWeight d with hW
  set δ : ℝ := truncA d m - truncRho d * (W / truncNorm d m) with hδ
  let Ob : Equiv.Perm (Fin d) → PairedQuery d → PairedAnswer d := concreteOracle d 0
  let Fof : List (PairedAnswer d) → List (Fin d) :=
    fun pfx => (List.finRange d).filter (fun i => (foundMap pfx i).isSome)
  let qmap : List (PairedAnswer d) → LQuery d → PairedQuery d :=
    fun pfx q => ((0 : Fin d → ℝ), zeroOn (Fof pfx) (fun i => hor q.2 i))
  let tr : List (PairedAnswer d) → LQuery d → PairedAnswer d → LAnswer d := fun pfx q a' =>
    (liftObjective L μ (s * M) tc q.1, liftGrad L μ (s * M) tc q.1,
      liftAnswerZ (hardC d) (truncNorm d m) (raisedWeight d m) a b c η R (Fof pfx) q.2 a'.2.2)
  let omap : List (PairedAnswer d) → Lifted d → (Fin d → ℝ) :=
    fun pfx y => tightOut ρ2 W δ s (foundMap pfx) y
  let S' : U → DeterministicAdaptiveStrategy (PairedQuery d) (PairedAnswer d) (Fin d → ℝ) :=
    fun u => prefixStrategy (T + 1) discQuery
      (fun pfx => transferStrategy (S u) (qmap pfx) (tr pfx) (omap pfx))
  let pfx : Equiv.Perm (Fin d) → List (PairedAnswer d) :=
    fun π => scripted discQuery (Ob π) (T + 1)
  have hfm : ∀ π i, foundMap (pfx π) i = if (π i).val < T + 1 then some (π i).val else none :=
    fun π i => discovery_spec 0 π (T + 1) (by omega) i
  have hF : ∀ π i, i ∈ Fof (pfx π) ↔ (π i).val + 1 < m := by
    intro π i
    simp only [Fof, List.mem_filter, List.mem_finRange, true_and, hfm π i, m]
    by_cases h : (π i).val < T + 1
    · simp [h]
    · simp [h]
  have hfac : ∀ π q, liftedOracle L μ (s * M) tc O π q = tr (pfx π) q (Ob π (qmap (pfx π) q)) := by
    intro π q
    have hO' := liftedZ_lmo_eq hd π ha hb hc hc1 hab hη hR (Fof (pfx π)) (hF π) (O π) (hO π)
      (hO0 π) q.2
    simp only [liftedOracle, tr, qmap, Ob, concreteOracle]
    rw [hO']
  have hrun : ∀ u π, (S' u).run Ob π (2 * T + 1) =
      omap (pfx π) ((S u).run (liftedOracle L μ (s * M) tc O) π T) := by
    intro u π
    rw [show 2 * T + 1 = (T + 1) + T by omega]
    simp only [S']
    rw [prefix_run]
    exact transfer_run_at (S u) (qmap (pfx π)) (tr (pfx π)) (omap (pfx π)) _ Ob π (hfac π) T
  -- the loss inequality in terms of the estimate
  have hloss : ∀ π u, L * s ^ 2 * halfMSE ρ2 π ((S' u).run Ob π (2 * T + 1))
      ≤ liftObjective L μ (s * M) tc ((S u).run (liftedOracle L μ (s * M) tc O) π T)
        - liftObjective L μ (s * M) tc (ystar π) := by
    intro π u
    rw [hrun]
    set y := (S u).run (liftedOracle L μ (s * M) tc O) π T with hy
    have hterm : ∀ i, (omap (pfx π) y i - optimizerPoint ρ2 W (permutedHardWeight d π) i) ^ 2
        ≤ (hor y i / s - truncTarget d m π i) ^ 2 := by
      intro i
      simp only [omap, tightOut, hfm π i]
      by_cases h : (π i).val < T + 1
      · rw [ite_eq_left h]
        have e : optimizerPoint ρ2 W (permutedHardWeight d π) i
            = ρ2 * (W - hardC d * Real.sqrt (2 * (((π i).val : ℝ) + 1))) := rfl
        rw [e]
        simp only [Option.elim_some, sub_self]
        have h0 : (0:ℝ) ^ 2 = 0 := by norm_num
        rw [h0]; positivity
      · rw [ite_eq_right h]
        have hrk : m ≤ (π i).val + 1 := by simp only [m]; omega
        have e : truncTarget d m π i
            = δ + optimizerPoint ρ2 W (permutedHardWeight d π) i := by
          have e1 : optimizerPoint ρ2 W (permutedHardWeight d π) i
              = ρ2 * (W - permutedHardWeight d π i) := rfl
          rw [e1]
          simp only [truncTarget, hδ, hρ2]
          rw [truncWeight_of_unknown hrk]
          field_simp
          ring
        rw [e]
        simp only [Option.elim_none]
        apply le_of_eq; ring
    have hsum : halfMSE ρ2 π (omap (pfx π) y)
        ≤ 1 / 2 * ∑ i, (hor y i / s - truncTarget d m π i) ^ 2 := by
      unfold halfMSE
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) (by norm_num)
    have hscale : L * s ^ 2 * (1 / 2 * ∑ i, (hor y i / s - truncTarget d m π i) ^ 2)
        = L / 2 * ∑ i, (hor y i - s * truncTarget d m π i) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by field_simp
    calc L * s ^ 2 * halfMSE ρ2 π (omap (pfx π) y)
        ≤ L * s ^ 2 * (1 / 2 * ∑ i, (hor y i / s - truncTarget d m π i) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = L / 2 * ∑ i, (hor y i - s * truncTarget d m π i) ^ 2 := hscale
      _ ≤ _ := (hgeom π).2 y (hfeas u π)
  -- uniform bound on the outputs and integrability
  have hbound : ∀ u π, ‖(S u).run (liftedOracle L μ (s * M) tc O) π T‖ ≤
      R * (η * (a * (Real.sqrt 2 * C₁)) + (1 - η) * b) := fun u π =>
    liftedZ_norm_le_crude (truncWeight_nonneg d m π) ha.le hb.le hc hC₁.le hab hη hR.le (hfeas u π)
  have hint : ∀ π, Integrable (fun u => halfMSE ρ2 π ((S' u).run Ob π (2 * T + 1))) ν := by
    intro π
    simp only [hrun]
    have hcoord : ∀ i, Continuous fun y : Lifted d => omap (pfx π) y i := by
      intro i
      simp only [omap, tightOut]
      cases foundMap (pfx π) i with
      | none =>
        change Continuous fun y : Lifted d => hor y i / s - δ
        exact ((continuous_hor i).div_const s).sub continuous_const
      | some j =>
        change Continuous fun _ : Lifted d =>
          ρ2 * (W - hardC d * Real.sqrt (2 * ((j:ℝ) + 1)))
        exact continuous_const
    have hG : Continuous fun y : Lifted d => halfMSE ρ2 π (omap (pfx π) y) := by
      unfold halfMSE
      fun_prop
    exact integrable_cont_bounded ν (hmeas π) (fun u => hbound u π) hG
  have hest := estimator_randomized_gen ν (2 * T + 1) 0 ρ2 S' hint
  have hint2 : ∀ π, Integrable (fun u =>
      liftObjective L μ (s * M) tc ((S u).run (liftedOracle L μ (s * M) tc O) π T)
        - liftObjective L μ (s * M) tc (ystar π)) ν := fun π =>
    integrable_cont_bounded ν (hmeas π) (fun u => hbound u π)
      ((continuous_liftObjective L μ (s * M) tc).sub continuous_const)
  -- the constant
  have hconst : C₁ ^ 2 / (27648 * (d:ℝ) ^ 2) = ρ2 ^ 2 * hardC d ^ 2 * (d:ℝ) ^ 2 / 3072 := by
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    simp only [C₁, hρ2, truncC, truncRho]
    field_simp
    ring
  suffices hmain : L * s ^ 2 * (C₁ ^ 2 / (27648 * (d:ℝ) ^ 2)) ≤
      (FinitePMF.uniform _).expect (fun π => ∫ u,
        (liftObjective L μ (s * M) tc ((S u).run (liftedOracle L μ (s * M) tc O) π T)
          - liftObjective L μ (s * M) tc (ystar π)) ∂ν) from
    ⟨hmain, exists_ge_of_le_expect _ _ hmain⟩
  calc L * s ^ 2 * (C₁ ^ 2 / (27648 * (d:ℝ) ^ 2))
      = L * s ^ 2 * (ρ2 ^ 2 * hardC d ^ 2 * (d:ℝ) ^ 2 / 3072) := by rw [hconst]
    _ ≤ L * s ^ 2 * (FinitePMF.uniform _).expect (fun π => ∫ u, halfMSE ρ2 π
          ((S' u).run Ob π (2 * T + 1)) ∂ν) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hest
    _ = (FinitePMF.uniform _).expect (fun π => ∫ u, L * s ^ 2 * halfMSE ρ2 π
          ((S' u).run Ob π (2 * T + 1)) ∂ν) := by
        rw [← FinitePMF.expect_const_mul]
        congr 1; funext π; rw [integral_const_mul]
    _ ≤ _ := by
        apply FinitePMF.expect_mono
        intro π
        exact integral_mono ((hint π).const_mul _) (hint2 π) (fun u => hloss π u)

/-! ### The tight lower bound -/

/-- The scalar step from the hidden scale to the rate: with `x = C₁²/C'² ≥ d/32` and
`C₁² ≥ 1/(4d²)`, the bound `min(D²/24, Y (C'²)^{1/(q-1)}) ≤ R_H² C'²` of `ucRH_sq_bound` gives
`min(D² d/768, Y (4d²)^{-1/(q-1)} (d/32)^{(q-2)/(q-1)}) ≤ R_H² C₁²`. -/
lemma tight_rate_step {q D Y dd c1 t RH2 : ℝ} (hq : 2 ≤ q) (hY : 0 ≤ Y) (hdd : 0 < dd)
    (hc1 : 0 < c1) (ht : 0 < t) (hx : dd / 32 ≤ c1 / t) (hc1d : 1 / (4 * dd ^ 2) ≤ c1)
    (hbase : min (D ^ 2 / 24) (Y * t ^ (1 / (q - 1))) ≤ RH2 * t) :
    min (D ^ 2 * dd / 768)
      (Y * (4 * dd ^ 2) ^ (-1 / (q - 1)) * (dd / 32) ^ ((q - 2) / (q - 1))) ≤ RH2 * c1 := by
  have hq1 : 0 < q - 1 := by linarith
  set x := c1 / t with hxdef
  have hxpos : 0 < x := by positivity
  have hxt : x * t = c1 := by simp only [hxdef]; field_simp
  have he0 : 0 ≤ (q - 2) / (q - 1) := div_nonneg (by linarith) hq1.le
  -- `x t^e = x^{1-e} c1^e`
  have hsplit : x * t ^ (1 / (q - 1)) = x ^ ((q - 2) / (q - 1)) * c1 ^ (1 / (q - 1)) := by
    have h1 : x = x ^ ((q - 2) / (q - 1)) * x ^ (1 / (q - 1)) := by
      rw [← Real.rpow_add hxpos]
      have : (q - 2) / (q - 1) + 1 / (q - 1) = 1 := by field_simp; ring
      rw [this, Real.rpow_one]
    have h2 : x ^ (1 / (q - 1)) * t ^ (1 / (q - 1)) = c1 ^ (1 / (q - 1)) := by
      rw [← Real.mul_rpow hxpos.le ht.le, hxt]
    calc x * t ^ (1 / (q - 1))
        = x ^ ((q - 2) / (q - 1)) * (x ^ (1 / (q - 1)) * t ^ (1 / (q - 1))) := by
          conv_lhs => rw [h1]
          ring
      _ = x ^ ((q - 2) / (q - 1)) * c1 ^ (1 / (q - 1)) := by rw [h2]
  have hp1 : (dd / 32) ^ ((q - 2) / (q - 1)) ≤ x ^ ((q - 2) / (q - 1)) :=
    Real.rpow_le_rpow (by positivity) hx he0
  have hp2 : (4 * dd ^ 2) ^ (-1 / (q - 1)) ≤ c1 ^ (1 / (q - 1)) := by
    rw [show -1 / (q - 1) = -(1 / (q - 1)) by ring, Real.rpow_neg (by positivity),
      ← Real.inv_rpow (by positivity), ← one_div]
    exact Real.rpow_le_rpow (by positivity) hc1d (by positivity)
  have hA0 : 0 ≤ (4 * dd ^ 2) ^ (-1 / (q - 1)) := Real.rpow_nonneg (by positivity) _
  have hB0 : 0 ≤ (dd / 32) ^ ((q - 2) / (q - 1)) := Real.rpow_nonneg (by positivity) _
  have hfirst : D ^ 2 * dd / 768 ≤ x * (D ^ 2 / 24) := by
    have := mul_le_mul_of_nonneg_right hx (show 0 ≤ D ^ 2 / 24 by positivity)
    linarith
  have hsecond : Y * (4 * dd ^ 2) ^ (-1 / (q - 1)) * (dd / 32) ^ ((q - 2) / (q - 1))
      ≤ x * (Y * t ^ (1 / (q - 1))) := by
    have e : x * (Y * t ^ (1 / (q - 1))) = Y * (x ^ ((q - 2) / (q - 1)) * c1 ^ (1 / (q - 1))) := by
      rw [← hsplit]; ring
    rw [e]
    have := mul_le_mul hp1 hp2 hA0 (Real.rpow_nonneg hxpos.le _)
    calc Y * (4 * dd ^ 2) ^ (-1 / (q - 1)) * (dd / 32) ^ ((q - 2) / (q - 1))
        = Y * ((dd / 32) ^ ((q - 2) / (q - 1)) * (4 * dd ^ 2) ^ (-1 / (q - 1))) := by ring
      _ ≤ Y * (x ^ ((q - 2) / (q - 1)) * c1 ^ (1 / (q - 1))) :=
        mul_le_mul_of_nonneg_left this hY
  calc min (D ^ 2 * dd / 768)
        (Y * (4 * dd ^ 2) ^ (-1 / (q - 1)) * (dd / 32) ^ ((q - 2) / (q - 1)))
      ≤ min (x * (D ^ 2 / 24)) (x * (Y * t ^ (1 / (q - 1)))) := min_le_min hfirst hsecond
    _ = x * min (D ^ 2 / 24) (Y * t ^ (1 / (q - 1))) := (mul_min_of_nonneg _ _ hxpos.le).symm
    _ ≤ x * (RH2 * t) := mul_le_mul_of_nonneg_left hbase hxpos.le
    _ = RH2 * c1 := by rw [← hxt]; ring

private lemma sub_scale_le {D z r : ℝ} (hz : 0 < z) (hr : 0 < r) : D - 2 * z * r ≤ D := by
  nlinarith [mul_pos hz hr]

private lemma zeta_ratio {dd mm z c1 : ℝ} (h1 : z ^ 2 * (8 * mm) ≤ 3 * c1) (hm : dd ≤ 128 * mm) :
    dd / 32 * (2 / 3 * z ^ 2) ≤ c1 := by
  nlinarith [mul_le_mul_of_nonneg_left hm (sq_nonneg z)]

set_option maxHeartbeats 1600000 in
/-- **The tight lower bound for `(α, q)`-uniformly convex sets.** For `q ≥ 2`,
`2^q α D^{q-1} ≤ 1` and every horizon `T`, the lift with raised ranks (`m = T+2`), weight
`c = a w¹_min` on `z`, `a = √3/2`, `b = 1/2`, hidden scale `R_H = ucRH q (2α) D (2ζ/√6)` and
public scale `R_P = D - 2ζR_H` consists of convex `(α, q)`-uniformly convex sets of diameter
exactly `D` in dimension `128(T+1)+2`; the common quadratic is minimized at `ystar π`; and every
randomized method with at most `T` calls has expected error at least `ucTightRate`, of order
`L α^{-2/(q-1)} T^{-(q+2)/(q-1)}`, under the uniform distribution and for some fixed member. -/
theorem uc_tight_lower_bound (T : ℕ) {L μ α q D : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hα : 0 < α)
    (hq : 2 ≤ q) (hD : 0 < D) (hsmall : 2^q*α*D^(q-1) ≤ 1) :
    let d := tightDim T
    let m := T + 2
    let a := Real.sqrt 3/2
    let b := (1:ℝ)/2
    let c := tightCz d m
    let C₁ := truncC d m
    let ζ := tightZeta d m
    let RH := ucRH q (2*α) D (2*ζ/Real.sqrt 6)
    let RP := D - 2*ζ*RH
    let R := RH + RP
    let η := RH/R
    let M := truncA d m / (1 - truncRho d)
    let lam := truncRho d / (1 - truncRho d)
    let s := R * η * a
    let t₀ := R * (1 - η) * b
    let tc := t₀ + L * R * η * lam * b / μ
    let K : Equiv.Perm (Fin d) → Set (Lifted d) :=
      fun π => liftedBodyZ (truncWeight d m π) a b c C₁ η R
    let ystar : Equiv.Perm (Fin d) → Lifted d :=
      fun π => mkL (fun i => s * truncTarget d m π i) t₀ 0
    (∀ π, Convex ℝ (K π) ∧ IsUniformlyConvexSet (K π) α q ∧ Metric.diam (K π) = D ∧
      ystar π ∈ K π ∧
      ∀ y ∈ K π, liftObjective L μ (s * M) tc (ystar π) ≤ liftObjective L μ (s * M) tc y) ∧
    ∀ (O : Equiv.Perm (Fin d) → Lifted d → Lifted d),
      (∀ π P, O π P ∈ K π ∧ ∀ y ∈ K π, ⟪P, O π P⟫_ℝ ≤ ⟪P, y⟫_ℝ) → (∀ π, O π 0 = 0) →
      ∀ {U : Type} [MeasurableSpace U] (ν : Measure U) [IsProbabilityMeasure ν]
        (S : U → DeterministicAdaptiveStrategy (LQuery d) (LAnswer d) (Lifted d)),
        (∀ u π, (S u).run (liftedOracle L μ (s * M) tc O) π T ∈ K π) →
        (∀ π, Measurable fun u => (S u).run (liftedOracle L μ (s * M) tc O) π T) →
        ucTightRate q α D L T ≤
          (FinitePMF.uniform _).expect (fun π => ∫ u,
            (liftObjective L μ (s * M) tc ((S u).run (liftedOracle L μ (s * M) tc O) π T)
              - liftObjective L μ (s * M) tc (ystar π)) ∂ν) ∧
        ∃ π, ucTightRate q α D L T ≤ ∫ u,
            (liftObjective L μ (s * M) tc ((S u).run (liftedOracle L μ (s * M) tc O) π T)
              - liftObjective L μ (s * M) tc (ystar π)) ∂ν := by
  intro d m a b c C₁ ζ RH RP R η M lam s t₀ tc K ystar
  have hdval : d = 128 * (T + 1) := tightDim_eq T
  have hd : 0 < d := by omega
  have hd4 : 4 ≤ d := by omega
  have hmd : m ≤ d := by simp only [m]; omega
  have hm2 : 2 * m ≤ d := by simp only [m]; omega
  have hm0 : 0 < m := by simp only [m]; omega
  have hdcast : (d:ℝ) = 128 * ((T:ℝ) + 1) := tightDim_cast T
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd
  have h6 : (0:ℝ) < Real.sqrt 6 := by positivity
  have hC₁ : 0 < C₁ := truncC_pos d m
  have hζ : 0 < ζ := tightZeta_pos d hm0
  have hc0 : 0 < c := tightCz_pos d hm0
  have hcb : c ≤ b := tightCz_le_half hd4 hm2
  have hc1 : c ≤ 1 := by simp only [b] at hcb; linarith
  have hC' : 0 < 2*ζ/Real.sqrt 6 := by positivity
  have h6C' : Real.sqrt 6 * (2*ζ/Real.sqrt 6) = 2*ζ := by field_simp
  have hα2 : 0 < 2*α := by positivity
  have hRH : 0 < RH := ucRH_pos hα2 hD hC'
  have hRHle : RH ≤ D/(2*Real.sqrt 6*(2*ζ/Real.sqrt 6)) := min_le_right _ _
  have hζRH : 2*ζ*RH ≤ D/2 := by
    have e : D/(2*Real.sqrt 6*(2*ζ/Real.sqrt 6)) = D/(4*ζ) := by
      rw [mul_assoc, h6C']; ring_nf
    rw [e] at hRHle
    calc 2*ζ*RH ≤ 2*ζ*(D/(4*ζ)) := mul_le_mul_of_nonneg_left hRHle (by positivity)
      _ = D/2 := by field_simp; ring
  have hRP : D/2 ≤ RP := by simp only [RP]; linarith
  have hRP0 : 0 < RP := by linarith
  have hRPD : RP ≤ D := sub_scale_le hζ hRH
  have hR : 0 < R := by simp only [R]; linarith
  have hRη : R*η = RH := by simp only [η]; field_simp
  have hR1η : R*(1-η) = RP := by simp only [η, R]; field_simp; ring
  have hη0 : 0 < η := div_pos hRH hR
  have hη1 : η < 1 := by simp only [η]; rw [div_lt_one hR]; simp only [R]; linarith
  have hη : η ∈ Set.Icc (0:ℝ) 1 := ⟨hη0.le, hη1.le⟩
  have ha : 0 < a := by simp only [a]; positivity
  have hb : 0 < b := by simp only [b]; norm_num
  have hab : a^2 + b^2 = 1 := by
    simp only [a, b]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have ha2 : a^2 = 3/4 := by simp only [a]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hρ0 : 0 < truncRho d := truncRho_pos hd
  have hρ1 : truncRho d ≤ 1 / 3 := truncRho_le hd
  have hlam : 0 ≤ lam := div_nonneg hρ0.le (by linarith)
  -- geometry of each member
  have hgeom : ∀ π, Convex ℝ (K π) ∧ IsUniformlyConvexSet (K π) α q ∧ Metric.diam (K π) = D ∧
      ystar π ∈ K π ∧
      ∀ y ∈ K π, liftObjective L μ (s * M) tc (ystar π) ≤ liftObjective L μ (s * M) tc y := by
    intro π
    have hw := truncWeight_nonneg d m π
    have hnorm := trunc_normalization (m := m) π
    have hcw : ∀ i, c ≤ a * truncWeight d m π i := tightCz_le_weight π
    have hnormH : ∀ y ∈ hiddenSummandZ (truncWeight d m π) a b c C₁, ‖y‖ ≤ ζ :=
      fun y hy => hiddenZ_norm_le hc0.le hcw hcb hy
    refine ⟨liftedZ_convex hd hw ha.le hb.le hc0.le hab hnorm, ?_, ?_, ?_⟩
    · apply liftedZ_uc hd hw ha hb hc0.le hc1 hab hnorm hη0 hη1 hR hα.le hq hζ hnormH
      · -- hidden condition
        rw [hRη]
        have hpos : 0 < 2 * (2 * RH * ζ)^(q-2) := by
          have := Real.rpow_pos_of_pos (show 0 < 2 * RH * ζ by positivity) (q-2); positivity
        rw [le_div_iff₀ hpos, le_div_iff₀ hRH, le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
        have hcond := ucRH_cond (q := q) hα2 hq hD hC'
        rw [h6C'] at hcond
        have e1 : (2 * RH * ζ)^(q-2) = (2*ζ)^(q-2) * RH^(q-2) := by
          rw [show 2 * RH * ζ = (2*ζ) * RH by ring]
          exact Real.mul_rpow (by positivity) hRH.le
        have e2 : RH^(q-2) * RH = RH^(q-1) := by
          rw [← Real.rpow_add_one hRH.ne']; ring_nf
        have e3 : (2:ℝ)^(q-1) * 2 = 2^q := by
          rw [← Real.rpow_add_one (by norm_num)]; ring_nf
        rw [e1]
        calc 2^(q-1)*α*(2*((2*ζ)^(q-2)*RH^(q-2)))*RH*2
            = (2^(q-1)*2)*(2*α)*(2*ζ)^(q-2)*(RH^(q-2)*RH) := by ring
          _ = 2^q*(2*α)*(2*ζ)^(q-2)*RH^(q-1) := by rw [e2, e3]
          _ ≤ 1 := hcond
      · -- public condition
        rw [hR1η, show 2 * RP * b = RP by simp only [b]; ring]
        have hposP : 0 < 2 * RP * RP^(q-2) := by
          have := Real.rpow_pos_of_pos hRP0 (q-2); positivity
        rw [le_div_iff₀ hposP]
        have e2 : RP * RP^(q-2) = RP^(q-1) := by
          rw [← Real.rpow_one_add' hRP0.le (by linarith)]; ring_nf
        have e3 : (2:ℝ)^(q-1) * 2 = 2^q := by
          rw [← Real.rpow_add_one (by norm_num)]; ring_nf
        have hmono : RP^(q-1) ≤ D^(q-1) := Real.rpow_le_rpow hRP0.le hRPD (by linarith)
        calc 2^(q-1)*α*(2*RP*RP^(q-2)) = (2^(q-1)*2)*α*(RP*RP^(q-2)) := by ring
          _ = 2^q*α*RP^(q-1) := by rw [e2, e3]
          _ ≤ 2^q*α*D^(q-1) := mul_le_mul_of_nonneg_left hmono (by positivity)
          _ ≤ 1 := hsmall
    · simp only [K]
      rw [liftedZ_diam ha.le hb.le hc0.le hcw hcb hab hη hR.le]
      have : R * (η * (Real.sqrt (c ^ 2 + 2 * a ^ 2 * C₁ ^ 2) - c) + (1 - η) * b)
          = (R*η)*ζ + R*(1-η)*b := by simp only [ζ, tightZeta, c, a, C₁]; ring
      rw [this, hRη, hR1η]; simp only [RP, b]; ring
    · obtain ⟨hmem, hloss⟩ := liftedZ_optimizer_loss hd (trunc_baseFacts hd hmd π)
        (trunc_stationarity hd π) hlam ha.le hb.le hc0.le hab hη hR.le hL.le hμ
        (a := a) (b := b) (c := c) (η := η) (R := R) (L := L) (μ := μ)
      refine ⟨hmem, fun y hy => ?_⟩
      have h1 := hloss y hy
      have h2 : 0 ≤ L / 2 * ∑ i, (hor y i - R * η * a * truncTarget d m π i) ^ 2 := by
        have : 0 ≤ ∑ i, (hor y i - R * η * a * truncTarget d m π i) ^ 2 :=
          Finset.sum_nonneg fun i _ => sq_nonneg _
        positivity
      linarith
  refine ⟨hgeom, ?_⟩
  intro O hO hO0 U _ ν _ S hfeas hmeas
  obtain ⟨hmain, π, hπ⟩ := tight_core T hL hμ hR hη hη0 ha hb hc0.le hc1 hab O hO hO0 ν S hfeas hmeas
  -- the rate
  have hrate : ucTightRate q α D L T ≤ L * s ^ 2 * (C₁ ^ 2 / (27648 * (d:ℝ) ^ 2)) := by
    unfold ucTightRate
    rw [← hdcast]
    have hs2 : s^2 = 3/4 * RH^2 := by
      simp only [s]; rw [hRη, mul_pow, ha2]; ring
    rw [hs2]
    -- the bound of `ucRH_sq_bound` for the hidden scale
    have hsq := ucRH_sq_bound (q := q) hα2 hq hD hC'
    have hC1d : 1 / (4 * (d:ℝ) ^ 2) ≤ C₁ ^ 2 := truncC_sq_ge (by omega) hm2
    have ht : 0 < (2*ζ/Real.sqrt 6)^2 := by positivity
    have hx : (d:ℝ) / 32 ≤ C₁ ^ 2 / (2*ζ/Real.sqrt 6)^2 := by
      rw [le_div_iff₀ ht]
      have hz := tightZeta_sq_le d hm0
      have hmreal : (d:ℝ) ≤ 128 * (m:ℝ) := by
        rw [hdcast]; simp only [m]; push_cast; linarith
      have hm' : (0:ℝ) < m := by exact_mod_cast hm0
      have e : (2*ζ/Real.sqrt 6)^2 = 2/3 * ζ^2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
      rw [e]
      have h1 : ζ ^ 2 * (8 * m) ≤ 3 * C₁ ^ 2 :=
        (le_div_iff₀ (by positivity : (0:ℝ) < 8 * m)).1 hz
      exact zeta_ratio h1 hmreal
    have hY : 0 ≤ (2^q*(2*α))^(-2/(q-1)) * 6^(-(q-2)/(q-1)) := by positivity
    have hstep := tight_rate_step (D := D) hq hY hdpos (by positivity : 0 < C₁ ^ 2) ht hx hC1d hsq
    calc L / (36864 * (d:ℝ) ^ 2) * min (D ^ 2 * d / 768)
          ((2 ^ q * (2 * α)) ^ (-2 / (q - 1)) * 6 ^ (-(q - 2) / (q - 1))
            * (4 * (d:ℝ) ^ 2) ^ (-1 / (q - 1)) * ((d:ℝ) / 32) ^ ((q - 2) / (q - 1)))
        ≤ L / (36864 * (d:ℝ) ^ 2) * (RH ^ 2 * C₁ ^ 2) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = L * (3/4 * RH^2) * (C₁^2 / (27648 * (d:ℝ)^2)) := by field_simp; ring
  exact ⟨hrate.trans hmain, π, hrate.trans hπ⟩

/-! ### Strongly convex sets with small `αD` (the case `q = 2`) -/

section SmallCurvature
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For convex sets, `(α/2, 2)`-uniform convexity is `α`-strong convexity. -/
lemma curved_of_uc_two {S : Set E} {α : ℝ} (hc : Convex ℝ S)
    (h : IsUniformlyConvexSet S (α / 2) 2) : Curved S α := by
  intro x hx z hz θ hθ
  apply ball_of_sphere hc (hc hx hz (sub_nonneg.2 hθ.2) hθ.1 (by ring))
  intro n hn
  have := h z hz x hx θ hθ n hn
  rw [Real.rpow_two, norm_sub_rev] at this
  convert this using 2
  · exact add_comm _ _
  · ring_nf

/-- `α`-strong convexity (manuscript convention) implies `(α/2, 2)`-uniform convexity. -/
lemma uc_two_of_curved {S : Set E} {α : ℝ} (hα : 0 ≤ α) (h : Curved S α) :
    IsUniformlyConvexSet S (α / 2) 2 := by
  intro x hx y hy θ hθ z hz
  apply h y hy x hx θ hθ
  rw [Metric.mem_closedBall, dist_eq_norm, Real.rpow_two]
  have e : θ • x + (1 - θ) • y + (θ * (1 - θ) * (α / 2) * ‖x - y‖ ^ 2) • z
      - ((1 - θ) • y + θ • x) = (θ * (1 - θ) * (α / 2) * ‖x - y‖ ^ 2) • z := by abel
  have h0 : 0 ≤ θ * (1 - θ) * (α / 2) * ‖x - y‖ ^ 2 := by
    have := hθ.1; have := sub_nonneg.2 hθ.2; positivity
  rw [e, norm_smul, hz, mul_one, Real.norm_eq_abs, abs_of_nonneg h0, norm_sub_rev y x]
  exact le_of_eq (by ring)

/-- **The two conventions agree for `q = 2`:** a convex set is `α`-strongly convex if and only if
it is `(α/2, 2)`-uniformly convex. -/
theorem uc_two_iff_curved {S : Set E} {α : ℝ} (hα : 0 ≤ α) (hc : Convex ℝ S) :
    IsUniformlyConvexSet S (α / 2) 2 ↔ Curved S α :=
  ⟨curved_of_uc_two hc, uc_two_of_curved hα⟩

end SmallCurvature

/-- `ucTightRate` at `q = 2` with uniform convexity constant `α/2`. -/
lemma ucTightRate_two {α D L : ℝ} (hα : 0 < α) (T : ℕ) :
    ucTightRate 2 (α / 2) D L T = scSmallRate α D L T := by
  unfold ucTightRate scSmallRate
  set dd : ℝ := 128 * ((T:ℝ) + 1) with hdd
  have hd : 0 < dd := by positivity
  have e1 : (-2 / ((2:ℝ) - 1)) = -2 := by norm_num
  have e2 : (-((2:ℝ) - 2) / ((2:ℝ) - 1)) = 0 := by norm_num
  have e3 : (-1 / ((2:ℝ) - 1)) = -1 := by norm_num
  have e4 : (((2:ℝ) - 2) / ((2:ℝ) - 1)) = 0 := by norm_num
  have e5 : (2:ℝ) ^ (2:ℝ) * (2 * (α / 2)) = 4 * α := by
    rw [Real.rpow_two]; ring
  rw [e1, e2, e3, e4, e5, Real.rpow_zero, Real.rpow_zero, Real.rpow_neg_one,
    Real.rpow_neg (by positivity), Real.rpow_two]
  have hpos : 0 ≤ 1 / dd ^ 2 := by positivity
  have hsplit : L / (36864 * dd ^ 2) = L / 36864 * (1 / dd ^ 2) := by field_simp
  rw [hsplit, mul_assoc, mul_min_of_nonneg _ _ hpos]
  congr 2
  · field_simp
  · field_simp; ring

set_option maxHeartbeats 1600000 in
/-- **Strongly convex sets with small `αD`** (the case `q = 2` of `uc_tight_lower_bound`). For
`αD ≤ 1/2` and every horizon `T` the members of the family are convex and `α`-strongly convex
with diameter exactly `D`, and every randomized method with at most `T` calls has expected error
at least `scSmallRate = L/36864 · min(D²/(768d), 1/(64α²d⁴))`, `d = 128(T+1)`: of order
`L min(D²/T, 1/(α²T⁴))`. -/
theorem sc_small_lower_bound (T : ℕ) {L μ α D : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hα : 0 < α)
    (hD : 0 < D) (hsmall : α * D ≤ 1 / 2) :
    let d := tightDim T
    let m := T + 2
    let a := Real.sqrt 3/2
    let b := (1:ℝ)/2
    let c := tightCz d m
    let C₁ := truncC d m
    let ζ := tightZeta d m
    let RH := ucRH 2 α D (2*ζ/Real.sqrt 6)
    let RP := D - 2*ζ*RH
    let R := RH + RP
    let η := RH/R
    let M := truncA d m / (1 - truncRho d)
    let lam := truncRho d / (1 - truncRho d)
    let s := R * η * a
    let t₀ := R * (1 - η) * b
    let tc := t₀ + L * R * η * lam * b / μ
    let K : Equiv.Perm (Fin d) → Set (Lifted d) :=
      fun π => liftedBodyZ (truncWeight d m π) a b c C₁ η R
    let ystar : Equiv.Perm (Fin d) → Lifted d :=
      fun π => mkL (fun i => s * truncTarget d m π i) t₀ 0
    (∀ π, Convex ℝ (K π) ∧ Curved (K π) α ∧ Metric.diam (K π) = D ∧
      ystar π ∈ K π ∧
      ∀ y ∈ K π, liftObjective L μ (s * M) tc (ystar π) ≤ liftObjective L μ (s * M) tc y) ∧
    ∀ (O : Equiv.Perm (Fin d) → Lifted d → Lifted d),
      (∀ π P, O π P ∈ K π ∧ ∀ y ∈ K π, ⟪P, O π P⟫_ℝ ≤ ⟪P, y⟫_ℝ) → (∀ π, O π 0 = 0) →
      ∀ {U : Type} [MeasurableSpace U] (ν : Measure U) [IsProbabilityMeasure ν]
        (S : U → DeterministicAdaptiveStrategy (LQuery d) (LAnswer d) (Lifted d)),
        (∀ u π, (S u).run (liftedOracle L μ (s * M) tc O) π T ∈ K π) →
        (∀ π, Measurable fun u => (S u).run (liftedOracle L μ (s * M) tc O) π T) →
        scSmallRate α D L T ≤
          (FinitePMF.uniform _).expect (fun π => ∫ u,
            (liftObjective L μ (s * M) tc ((S u).run (liftedOracle L μ (s * M) tc O) π T)
              - liftObjective L μ (s * M) tc (ystar π)) ∂ν) ∧
        ∃ π, scSmallRate α D L T ≤ ∫ u,
            (liftObjective L μ (s * M) tc ((S u).run (liftedOracle L μ (s * M) tc O) π T)
              - liftObjective L μ (s * M) tc (ystar π)) ∂ν := by
  have hs' : (2:ℝ) ^ (2:ℝ) * (α / 2) * D ^ ((2:ℝ) - 1) ≤ 1 := by
    rw [Real.rpow_two, show (2:ℝ) - 1 = 1 by norm_num, Real.rpow_one]; nlinarith
  have h := uc_tight_lower_bound (q := 2) (α := α / 2) T hL hμ (by positivity) le_rfl hD hs'
  rw [show (2:ℝ) * (α / 2) = α by ring, ucTightRate_two hα] at h
  intro d m a b c C₁ ζ RH RP R η M lam s t₀ tc K ystar
  obtain ⟨hgeom, hbound⟩ := h
  refine ⟨fun π => ?_, hbound⟩
  obtain ⟨hconv, huc, hdiam, hmem, hmin⟩ := hgeom π
  exact ⟨hconv, curved_of_uc_two hconv huc, hdiam, hmem, hmin⟩


/-! ### The geometry of the family, packaged (`lem:uc-geometry`) -/

/-- The scales of `uc_tight_lower_bound`: `R = R_H + R_P > 0`, `η = R_H/R ∈ (0,1)`, `Rη = R_H`
and `R(1-η) = R_P`. -/
lemma tight_scales {α q D : ℝ} (hα : 0 < α) (hD : 0 < D) (T : ℕ) :
    let ζ := tightZeta (tightDim T) (T + 2)
    let RH := ucRH q (2*α) D (2*ζ/Real.sqrt 6)
    let RP := D - 2*ζ*RH
    let R := RH + RP
    let η := RH/R
    0 < R ∧ 0 < η ∧ η < 1 ∧ R*η = RH ∧ R*(1-η) = RP := by
  intro ζ RH RP R η
  have hζ : 0 < ζ := tightZeta_pos _ (by omega)
  have h6 : (0:ℝ) < Real.sqrt 6 := by positivity
  have hC' : 0 < 2*ζ/Real.sqrt 6 := by positivity
  have h6C' : Real.sqrt 6 * (2*ζ/Real.sqrt 6) = 2*ζ := by field_simp
  have hRH : 0 < RH := ucRH_pos (q := q) (by positivity) hD hC'
  have hRHle : RH ≤ D/(2*Real.sqrt 6*(2*ζ/Real.sqrt 6)) := min_le_right _ _
  have hζRH : 2*ζ*RH ≤ D/2 := by
    have e : D/(2*Real.sqrt 6*(2*ζ/Real.sqrt 6)) = D/(4*ζ) := by
      rw [mul_assoc, h6C']; ring_nf
    rw [e] at hRHle
    calc 2*ζ*RH ≤ 2*ζ*(D/(4*ζ)) := mul_le_mul_of_nonneg_left hRHle (by positivity)
      _ = D/2 := by field_simp; ring
  have hRP : D/2 ≤ RP := by simp only [RP]; linarith
  have hR : 0 < R := by simp only [R]; linarith
  refine ⟨hR, div_pos hRH hR, ?_, ?_, ?_⟩
  · simp only [η]; rw [div_lt_one hR]; simp only [R]; linarith
  · simp only [η]; field_simp
  · have h1 : R*η = RH := by simp only [η]; field_simp
    calc R*(1-η) = R - R*η := by ring
      _ = R - RH := by rw [h1]
      _ = RP := by simp only [R]; ring

private lemma sqrt_one_add_sq_le_two {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Real.sqrt (1 + c ^ 2) ≤ 2 := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← h4]
  exact Real.sqrt_le_sqrt (by nlinarith)

set_option maxHeartbeats 1600000 in
/-- **`lem:uc-geometry`**, for every member of the family of `uc_tight_lower_bound`.
(a) The hidden summand is an intersection of balls of radius `√(1+c²) ≤ 2`, its largest norm is
`ζ`, attained at `(0, 0, ±ζ)`, and `ζ² ≤ 3C₁²/(8m)`. (b) The hidden part `u` of the optimizer is
nonnegative, lies on the boundary of the base set and is stationary, and the unit vector
`n = (a(u+w), b, 0)` supports the hidden summand at `(a u, 0, 0)` and the public summand at
`(0, b, 0)`. (c) The body is `R_H H + R_P P_a`, convex, `(α, q)`-uniformly convex with diameter
`D`, and the loss inequality holds at `ystar`. -/
theorem tight_geometry (T : ℕ) {L μ α q D : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hα : 0 < α)
    (hq : 2 ≤ q) (hD : 0 < D) (hsmall : 2^q*α*D^(q-1) ≤ 1) (π : Equiv.Perm (Fin (tightDim T))) :
    let d := tightDim T
    let m := T + 2
    let a := Real.sqrt 3/2
    let b := (1:ℝ)/2
    let c := tightCz d m
    let C₁ := truncC d m
    let ζ := tightZeta d m
    let RH := ucRH q (2*α) D (2*ζ/Real.sqrt 6)
    let RP := D - 2*ζ*RH
    let R := RH + RP
    let η := RH/R
    let M := truncA d m / (1 - truncRho d)
    let lam := truncRho d / (1 - truncRho d)
    let s := R * η * a
    let t₀ := R * (1 - η) * b
    let tc := t₀ + L * R * η * lam * b / μ
    let w := truncWeight d m π
    let u := truncTarget d m π
    let H := hiddenSummandZ w a b c C₁
    let K := liftedBodyZ w a b c C₁ η R
    let n := liftNormal u w a b
    let ystar : Lifted d := mkL (fun i => s * u i) t₀ 0
    ((∃ (ι : Type) (cen : ι → Lifted d),
        H = ⋂ σ, Metric.closedBall (cen σ) (Real.sqrt (1 + c ^ 2))) ∧
      Real.sqrt (1 + c ^ 2) ≤ 2 ∧ (∀ y ∈ H, ‖y‖ ≤ ζ) ∧
      mkL (fun _ => (0:ℝ)) 0 ζ ∈ H ∧ mkL (fun _ => (0:ℝ)) 0 (-ζ) ∈ H ∧
      ζ ^ 2 ≤ 3 * C₁ ^ 2 / (8 * m)) ∧
    ((∀ i, 0 ≤ u i) ∧ 1 / 2 * ∑ i, u i ^ 2 + ∑ i, w i * u i = C₁ ^ 2 ∧
      (∀ i, M - u i = lam * (u i + w i)) ∧ ‖n‖ = 1 ∧
      Supports H n (mkL (fun i => a * u i) 0 0) ∧
      Supports (publicSummand d a) n (mkL (fun _ => 0) b 0)) ∧
    (K = RH • H + RP • publicSummand d a ∧ Convex ℝ K ∧ IsUniformlyConvexSet K α q ∧
      Metric.diam K = D ∧ ystar ∈ K ∧
      ∀ y ∈ K, L / 2 * ∑ i, (hor y i - s * u i) ^ 2 ≤
        liftObjective L μ (s * M) tc y - liftObjective L μ (s * M) tc ystar) := by
  intro d m a b c C₁ ζ RH RP R η M lam s t₀ tc w u H K n ystar
  have hdval : d = 128 * (T + 1) := tightDim_eq T
  have hd : 0 < d := by omega
  have hd4 : 4 ≤ d := by omega
  have hmd : m ≤ d := by simp only [m]; omega
  have hm2 : 2 * m ≤ d := by simp only [m]; omega
  have hm0 : 0 < m := by simp only [m]; omega
  have hc0 : 0 < c := tightCz_pos d hm0
  have hcb : c ≤ b := tightCz_le_half hd4 hm2
  have hc1 : c ≤ 1 := by simp only [b] at hcb; linarith
  have ha : 0 < a := by simp only [a]; positivity
  have hb : 0 < b := by simp only [b]; norm_num
  have hab : a^2 + b^2 = 1 := by
    simp only [a, b]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hw : ∀ i, 0 ≤ w i := truncWeight_nonneg d m π
  have hnorm : ∑ i, w i ^ 2 + 2 * C₁ ^ 2 = 1 := trunc_normalization (m := m) π
  have hcw : ∀ i, c ≤ a * w i := tightCz_le_weight π
  have hbase : BaseFacts w u C₁ := trunc_baseFacts hd hmd π
  obtain ⟨hR, hη0, hη1, hRη, hR1η⟩ := tight_scales (q := q) hα hD T
  have hη : η ∈ Set.Icc (0:ℝ) 1 := ⟨hη0.le, hη1.le⟩
  have hρ0 : 0 < truncRho d := truncRho_pos hd
  have hρ1 : truncRho d ≤ 1 / 3 := truncRho_le hd
  have hlam : 0 ≤ lam := div_nonneg hρ0.le (by linarith)
  refine ⟨⟨⟨_, _, hiddenSummandZ_eq_iInter hw ha.le hb.le hc0.le hab hnorm⟩, ?_,
      fun y hy => hiddenZ_norm_le hc0.le hcw hcb hy, ?_, ?_, tightZeta_sq_le d hm0⟩,
    ⟨hbase.u_nonneg, hbase.boundary, trunc_stationarity hd π, liftNormal_norm hbase hab,
      hiddenZ_supports hbase ha.le hb.le hc0.le, public_supports hd hbase ha.le hab⟩, ?_⟩
  · exact sqrt_one_add_sq_le_two hc0.le hc1
  · have h := hiddenZ_pole_mem (w := w) (a := a) (b := b) (c := c) (C := C₁) (σ := 1) (Or.inl rfl)
    rw [one_mul] at h
    exact h
  · have h := hiddenZ_pole_mem (w := w) (a := a) (b := b) (c := c) (C := C₁) (σ := -1)
      (Or.inr rfl)
    rw [neg_one_mul] at h
    exact h
  · obtain ⟨hconv, huc, hdiam, hmem, -⟩ := (uc_tight_lower_bound T hL hμ hα hq hD hsmall).1 π
    obtain ⟨-, hloss⟩ := liftedZ_optimizer_loss hd hbase (trunc_stationarity hd π) hlam ha.le
      hb.le hc0.le hab hη hR.le hL.le hμ (a := a) (b := b) (c := c) (η := η) (R := R) (L := L)
      (μ := μ)
    refine ⟨?_, hconv, huc, hdiam, hmem, hloss⟩
    show liftedBodyZ w a b c C₁ η R = _
    rw [liftedBodyZ_eq_add, hRη, hR1η]

end Lemmata.LinearOracleStronglyConvex.Proof
