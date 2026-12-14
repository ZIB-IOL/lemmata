module

public import Lemmata.LinearOracleStronglyConvex.Proof.Simulation
public import Lemmata.LinearOracleStronglyConvex.Proof.Transfer
public import Lemmata.LinearOracleStronglyConvex.Proof.Estimator
public import Lemmata.LinearOracleStronglyConvex.Proof.Lower
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Tactic

@[expose] public section

/-! **`thm:lower`**: assembly from `lem:simulate`, the transfer of methods, the estimator bound of
`lem:variance` (on Lemmata's formalization of Pokutta 2026), the loss inequality of
`lem:hard-geometry` and the scale estimate `lift_scale`. -/

open scoped InnerProductSpace Pointwise
namespace Lemmata.LinearOracleStronglyConvex.Proof
open Lemmata.DistributionalLowerBounds.Proof


open MeasureTheory

/-! ### The lifted oracle model and `thm:lower` -/

lemma halfMSE_rescale {d : ℕ} (ρ : ℝ) (π : Equiv.Perm (Fin d)) {s L : ℝ} (hs : 0 < s)
    (y : Lifted d) :
    L * s ^ 2 * halfMSE ρ π (fun i => hor y i / s) =
      L / 2 * ∑ i, (hor y i - s * optimizerPoint ρ (hardTopWeight d) (permutedHardWeight d π) i) ^ 2 := by
  unfold halfMSE
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by field_simp


/-- Arithmetic of the final constant. -/
theorem lower_constant (T : ℕ) {L α D s C : ℝ} (hL : 0 ≤ L) (hα : 0 < α) (hD : 0 < α * D)
    (hD2 : α * D < 2) (hC : 0 < C)
    (hC2 : C ^ 2 = 1 / ((64 * ((T:ℝ) + 1)) ^ 2 + 64 * ((T:ℝ) + 1) + 2))
    (hs : min ((1 / α) ^ 2 * (1 - α * D / 2) ^ 3 / 4)
      ((1 / α) ^ 2 * (α * D / 2) ^ 2 / (8 * (Real.sqrt 2 * C) ^ 2)) ≤ s ^ 2) :
    lowerRate lowerConst L α D T ≤ L * s ^ 2 * (C ^ 2 / (768 * (64 * ((T:ℝ) + 1)) ^ 2)) := by
  set n : ℝ := (T:ℝ) + 1 with hn
  have hn1 : 1 ≤ n := by simp [hn]
  have hnpos : 0 < n := by linarith
  set dd : ℝ := 64 * n with hdd
  have hdpos : 0 < dd := by positivity
  set k : ℝ := C ^ 2 / (768 * dd ^ 2) with hk
  have hk0 : 0 ≤ k := by positivity
  set m := α * D / 2 with hm
  have hm1 : 0 < 1 - m := by linarith
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set A1 := (1 / α) ^ 2 * (1 - m) ^ 3 / 4 with hA1
  set A2 := (1 / α) ^ 2 * m ^ 2 / (8 * (Real.sqrt 2 * C) ^ 2) with hA2
  set X := (1 - α * D / 2) ^ 3 / (α ^ 2 * n ^ 4) with hX
  set Y := D ^ 2 / n ^ 2 with hY
  -- the two scaled bounds
  have hC2' : 1 / (2 * dd ^ 2) ≤ C ^ 2 := by
    rw [hC2]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hA1k : lowerConst * X ≤ A1 * k := by
    simp only [hA1, hk, hX, lowerConst, hm]
    have hm3 : 0 < (1 - α * D / 2) ^ 3 := by positivity
    have : C ^ 2 / (768 * dd ^ 2) ≥ 1 / (1536 * dd ^ 4) := by
      rw [ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)]
      have := hC2'
      rw [div_le_iff₀ (by positivity)] at this
      nlinarith
    calc 1 / (6144 * 64 ^ 4) * ((1 - α * D / 2) ^ 3 / (α ^ 2 * n ^ 4))
        = (1 / α) ^ 2 * (1 - α * D / 2) ^ 3 / 4 * (1 / (1536 * dd ^ 4)) := by
          rw [hdd]; field_simp; ring
      _ ≤ (1 / α) ^ 2 * (1 - α * D / 2) ^ 3 / 4 * (C ^ 2 / (768 * dd ^ 2)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
  have hA2k : lowerConst * Y ≤ A2 * k := by
    simp only [hA2, hk, hY, lowerConst, hm]
    have e : (1 / α) ^ 2 * (α * D / 2) ^ 2 / (8 * (Real.sqrt 2 * C) ^ 2) * (C ^ 2 / (768 * dd ^ 2))
        = D ^ 2 / (49152 * dd ^ 2) := by
      rw [mul_pow, h2]; field_simp; ring
    rw [e, hdd]
    have : 1 / (6144 * 64 ^ 4 : ℝ) * (D ^ 2 / n ^ 2) ≤ D ^ 2 / (49152 * (64 * n) ^ 2) := by
      rw [show D ^ 2 / (49152 * (64 * n) ^ 2) = 1 / (49152 * 64 ^ 2) * (D ^ 2 / n ^ 2) by
        field_simp]
      apply mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact this
  -- combine
  have hmin : lowerConst * min Y X ≤ min A1 A2 * k := by
    rw [min_mul_of_nonneg _ _ hk0]
    rcases le_total Y X with h | h
    · rw [min_eq_left h]
      exact le_min ((mul_le_mul_of_nonneg_left h (by unfold lowerConst; positivity)).trans hA1k) hA2k
    · rw [min_eq_right h]
      exact le_min hA1k ((mul_le_mul_of_nonneg_left h (by unfold lowerConst; positivity)).trans hA2k)
  have hlr : lowerRate lowerConst L α D T = L * (lowerConst * min Y X) := by
    simp only [lowerRate, hY, hX, hn]; ring
  rw [hlr]
  calc L * (lowerConst * min Y X) ≤ L * (min A1 A2 * k) := mul_le_mul_of_nonneg_left hmin hL
    _ ≤ L * (s ^ 2 * k) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hk0) hL
    _ = L * s ^ 2 * k := by ring


lemma continuous_hor {d : ℕ} (i : Fin d) : Continuous fun y : Lifted d => hor y i := by
  unfold hor; fun_prop

lemma continuous_tco {d : ℕ} : Continuous fun y : Lifted d => tco y := by unfold tco; fun_prop
lemma continuous_zco {d : ℕ} : Continuous fun y : Lifted d => zco y := by unfold zco; fun_prop

lemma continuous_liftObjective {d : ℕ} (L μ c tc : ℝ) : Continuous (liftObjective (d := d) L μ c tc) := by
  unfold liftObjective
  have := fun i : Fin d => continuous_hor (d := d) i
  have ht := continuous_tco (d := d); have hz := continuous_zco (d := d)
  fun_prop

lemma hor_sq_le_norm_sq {d : ℕ} (y : Lifted d) (i : Fin d) : hor y i ^ 2 ≤ ‖y‖ ^ 2 := by
  rw [norm_sq_lifted]
  have : hor y i ^ 2 ≤ ∑ j, hor y j ^ 2 :=
    Finset.single_le_sum (f := fun j => hor y j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [sq_nonneg (tco y), sq_nonneg (zco y)]

/-- Integrability of a continuous function of a measurable, uniformly bounded lifted output. -/
lemma integrable_cont_bounded {d : ℕ} {U : Type} [MeasurableSpace U] (ν : Measure U)
    [IsFiniteMeasure ν] {X : U → Lifted d} (hX : Measurable X) {ρ₀ : ℝ} (hb : ∀ u, ‖X u‖ ≤ ρ₀)
    {G : Lifted d → ℝ} (hG : Continuous G) : Integrable (fun u => G (X u)) ν := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Lifted d) ρ₀).exists_bound_of_continuousOn
    hG.continuousOn
  exact Integrable.mono' (integrable_const B) (hG.measurable.comp hX).aestronglyMeasurable
    (ae_of_all _ fun u => hB _ (by simpa using hb u))

section ObjectiveConstants
variable {d : ℕ} {L μ c tc : ℝ}


/-- Exact second-order expansion of the lifted quadratic. -/
lemma liftObjective_expand (y z : Lifted d) :
    liftObjective L μ c tc z = liftObjective L μ c tc y + ⟪liftGrad L μ c tc y, z - y⟫_ℝ
      + (L / 2 * ∑ i, hor (z - y) i ^ 2 + μ / 2 * (tco (z - y) ^ 2 + zco (z - y) ^ 2)) := by
  simp only [liftObjective, inner_lifted, liftGrad, hor_mkL, tco_mkL, zco_mkL, hor_sub, tco_sub,
    zco_sub]
  have key : L / 2 * ∑ i, (hor z i - c) ^ 2 = L / 2 * ∑ i, (hor y i - c) ^ 2
      + ∑ i, L * (hor y i - c) * (hor z i - hor y i) + L / 2 * ∑ i, (hor z i - hor y i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [key]; ring

lemma liftObjective_quad_le (h : Lifted d) (hμ : 0 ≤ μ) (hμL : μ ≤ L) :
    0 ≤ L / 2 * ∑ i, hor h i ^ 2 + μ / 2 * (tco h ^ 2 + zco h ^ 2) ∧
    L / 2 * ∑ i, hor h i ^ 2 + μ / 2 * (tco h ^ 2 + zco h ^ 2) ≤ L / 2 * ‖h‖ ^ 2 := by
  have hs : 0 ≤ ∑ i, hor h i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [norm_sq_lifted]
  constructor
  · have : 0 ≤ L := hμ.trans hμL
    positivity
  · nlinarith [sq_nonneg (tco h), sq_nonneg (zco h)]

lemma liftObjective_hasGradient (hμ : 0 ≤ μ) (hμL : μ ≤ L) (y : Lifted d) :
    HasGradientAt (liftObjective L μ c tc) (liftGrad L μ c tc y) y := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  have hQ : (fun h : Lifted d => liftObjective L μ c tc (y + h) - liftObjective L μ c tc y
      - (InnerProductSpace.toDual ℝ (Lifted d) (liftGrad L μ c tc y)) h) =
      fun h => L / 2 * ∑ i, hor h i ^ 2 + μ / 2 * (tco h ^ 2 + zco h ^ 2) := by
    funext h
    rw [InnerProductSpace.toDual_apply_apply, liftObjective_expand y (y + h), add_sub_cancel_left]
    ring
  rw [hQ]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : Lifted d => ‖h‖ ^ 2) ?_
    (Asymptotics.isLittleO_norm_pow_id (by norm_num))
  refine Asymptotics.IsBigO.of_bound (L / 2) (Filter.Eventually.of_forall fun h => ?_)
  obtain ⟨h0, h1⟩ := liftObjective_quad_le h hμ hμL
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (by positivity)]
  exact h1

lemma liftGrad_sub (y z : Lifted d) :
    ‖liftGrad L μ c tc y - liftGrad L μ c tc z‖ ^ 2 =
      L ^ 2 * ∑ i, hor (y - z) i ^ 2 + μ ^ 2 * (tco (y - z) ^ 2 + zco (y - z) ^ 2) := by
  rw [norm_sq_lifted]
  simp only [liftGrad, hor_sub, tco_sub, zco_sub, hor_mkL, tco_mkL, zco_mkL, Finset.mul_sum]
  have : ∀ i, (L * (hor y i - c) - L * (hor z i - c)) ^ 2 = L ^ 2 * (hor y i - hor z i) ^ 2 :=
    fun i => by ring
  simp only [this]; ring

/-- **Constants of the common objective.** The oracle's gradient is the gradient of `f`, it is
`L`-Lipschitz, `f` is `μ`-strongly convex, and neither constant can be improved. -/
theorem lift_objective_constants (hd : 0 < d) (hμ : 0 < μ) (hμL : μ ≤ L) :
    (∀ y : Lifted d, HasGradientAt (liftObjective L μ c tc) (liftGrad L μ c tc y) y) ∧
    (∀ y z : Lifted d, ‖liftGrad L μ c tc y - liftGrad L μ c tc z‖ ≤ L * ‖y - z‖) ∧
    (∀ y z : Lifted d, model (liftObjective L μ c tc) (liftGrad L μ c tc) μ y z ≤
      liftObjective L μ c tc z) ∧
    (∀ L' < L, ¬ ∀ y z : Lifted d, ‖liftGrad L μ c tc y - liftGrad L μ c tc z‖ ≤ L' * ‖y - z‖) ∧
    (∀ μ' > μ, ¬ ∀ y z : Lifted d, model (liftObjective L μ c tc) (liftGrad L μ c tc) μ' y z ≤
      liftObjective L μ c tc z) := by
  have hL : 0 < L := hμ.trans_le hμL
  refine ⟨liftObjective_hasGradient hμ.le hμL, fun y z => ?_, fun y z => ?_, fun L' hL' h => ?_,
    fun μ' hμ' h => ?_⟩
  · -- Lipschitz gradient
    have hsq : ‖liftGrad L μ c tc y - liftGrad L μ c tc z‖ ^ 2 ≤ (L * ‖y - z‖) ^ 2 := by
      rw [liftGrad_sub, mul_pow, norm_sq_lifted]
      have hs : 0 ≤ ∑ i, hor (y - z) i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have hμ2 : μ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hμ.le hμL 2
      nlinarith [sq_nonneg (tco (y - z)), sq_nonneg (zco (y - z))]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  · -- strong convexity
    unfold model
    rw [liftObjective_expand y z (L := L) (μ := μ) (c := c) (tc := tc), norm_sq_lifted]
    have hs : 0 ≤ ∑ i, hor (z - y) i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    nlinarith
  · -- the smoothness constant is attained along a horizontal direction
    let y : Lifted d := mkL (fun _ => 1) 0 0
    have hy : ‖y‖ ^ 2 = d := by rw [norm_sq_lifted]; simp [y]
    have hy0 : 0 < ‖y‖ := by
      have : (0:ℝ) < ‖y‖ ^ 2 := by rw [hy]; exact_mod_cast hd
      by_contra hn
      have h0 : ‖y‖ = 0 := le_antisymm (not_lt.1 hn) (norm_nonneg _)
      rw [h0] at this; norm_num at this
    have hg : ‖liftGrad L μ c tc y - liftGrad L μ c tc 0‖ = L * ‖y‖ := by
      have h2 : ‖liftGrad L μ c tc y - liftGrad L μ c tc 0‖ ^ 2 = (L * ‖y‖) ^ 2 := by
        rw [liftGrad_sub, mul_pow, hy, sub_zero]; simp [y]
      exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
    have := h y 0
    rw [hg, sub_zero] at this
    nlinarith
  · -- the strong convexity constant is attained along the `z`-axis
    let z : Lifted d := mkL 0 0 1
    have hz : ‖z‖ ^ 2 = 1 := by rw [norm_sq_lifted]; simp [z]
    have := h 0 z
    unfold model at this
    rw [liftObjective_expand 0 z (L := L) (μ := μ) (c := c) (tc := tc), sub_zero, hz] at this
    simp [z] at this
    linarith

end ObjectiveConstants

/-- Some outcome of a finite law is at least its mean. -/
lemma exists_ge_of_le_expect {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : FinitePMF Ω) (X : Ω → ℝ)
    {c : ℝ} (h : c ≤ P.expect X) : ∃ ω, c ≤ X ω := by
  obtain ⟨ω₀, -, hmax⟩ := Finset.exists_max_image Finset.univ X Finset.univ_nonempty
  refine ⟨ω₀, h.trans ?_⟩
  calc P.expect X ≤ P.expect (fun _ => X ω₀) := P.expect_mono fun ω => hmax ω (Finset.mem_univ _)
    _ = X ω₀ := P.expect_const _

set_option maxHeartbeats 4000000 in
/-- **`thm:lower`.** For every horizon `T`, all `0 < μ`, `0 < L`, `α > 0` and `0 < αD < 2`, and every
root `b` of the shape equation: on the lifted family `K_π` (dimension `64(T+1)+2`, diameter `D`,
largest strong convexity constant `α`, by `hard_geometry`) with the common quadratic objective,
every randomized method that makes `T` calls to the paired oracle `(f, ∇f, O)` — for **any** exact
linear minimization selection `O` that answers the zero direction by `0` — and returns a feasible
point, measurably in its seed, has expected error under the uniform prior on `π` at least
`c₀ L min{D²/(T+1)², (1-αD/2)³/(α²(T+1)⁴)}` with `c₀ = 1/(6144·64⁴)`, and some fixed member
of the family satisfies the same bound in expectation over the seed alone. The proof simulates the
method on the original family (`lem:simulate`, `transfer_run`), applies the estimator bound
`estimator_randomized` (on Lemmata's formalization of Pokutta 2026) and the loss inequality. -/
theorem lower_bound (T : ℕ) {L μ α D b : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hα : 0 < α)
    (hD : 0 < α * D) (hD2 : α * D < 2) (hb : b ∈ Set.Ioo (0:ℝ) 1)
    (hshape : min (1 - α * D / 2) (α * D / 2 / (Real.sqrt 2 * hardC (linearProofDimension T))) / 2
        * (Real.sqrt 2 * hardC (linearProofDimension T)) * Real.sqrt (1 - b ^ 2)
      + (1 - min (1 - α * D / 2) (α * D / 2 / (Real.sqrt 2 * hardC (linearProofDimension T))) / 2)
        * b = α * D / 2) :
    let d := linearProofDimension T
    let C := hardC d
    let M := objectiveCenter (hardRho T) (hardTopWeight d)
    let lam := optimizerMultiplier (hardRho T)
    let R := 1 / α
    let η := min (1 - α * D / 2) (α * D / 2 / (Real.sqrt 2 * C)) / 2
    let a := Real.sqrt (1 - b ^ 2)
    let s := R * η * a
    let t₀ := R * (1 - η) * b
    let tc := t₀ + L * R * η * lam * b / μ
    let K : Equiv.Perm (Fin d) → Set (Lifted d) := fun π => liftedBody (permutedHardWeight d π) a b C η R
    let ystar : Equiv.Perm (Fin d) → Lifted d := fun π =>
      mkL (fun i => s * optimizerPoint (hardRho T) (hardTopWeight d) (permutedHardWeight d π) i) t₀ 0
    ∀ (O : Equiv.Perm (Fin d) → Lifted d → Lifted d),
      (∀ π P, O π P ∈ K π ∧ ∀ y ∈ K π, ⟪P, O π P⟫_ℝ ≤ ⟪P, y⟫_ℝ) → (∀ π, O π 0 = 0) →
      ∀ {U : Type} [MeasurableSpace U] (ν : Measure U) [IsProbabilityMeasure ν]
        (S : U → DeterministicAdaptiveStrategy (LQuery d) (LAnswer d) (Lifted d)),
        (∀ u π, (S u).run (liftedOracle L μ (s * M) tc O) π T ∈ K π) →
        (∀ π, Measurable fun u => (S u).run (liftedOracle L μ (s * M) tc O) π T) →
        lowerRate lowerConst L α D T ≤
          (FinitePMF.uniform _).expect (fun π => ∫ u,
            (liftObjective L μ (s * M) tc ((S u).run (liftedOracle L μ (s * M) tc O) π T)
              - liftObjective L μ (s * M) tc (ystar π)) ∂ν) ∧
        ∃ π, lowerRate lowerConst L α D T ≤ ∫ u,
            (liftObjective L μ (s * M) tc ((S u).run (liftedOracle L μ (s * M) tc O) π T)
              - liftObjective L μ (s * M) tc (ystar π)) ∂ν := by
  intro d C M lam R η a s t₀ tc K ystar O hO hO0 U _ ν _ S hfeas hmeas
  have hd : 0 < d := by simp [d, linearProofDimension]
  have hC : 0 < C := hardC_pos d
  have hc : 0 < Real.sqrt 2 * C := by positivity
  have hm0 : 0 < α * D / 2 := by linarith
  have hm1 : α * D / 2 < 1 := by linarith
  have hη0 : 0 < η := by
    have : 0 < min (1 - α * D / 2) (α * D / 2 / (Real.sqrt 2 * C)) :=
      lt_min (by linarith) (div_pos hm0 hc)
    simp only [η]; linarith
  have hη1 : η ≤ 1 := by
    have : min (1 - α * D / 2) (α * D / 2 / (Real.sqrt 2 * C)) ≤ 1 - α * D / 2 := min_le_left _ _
    simp only [η]; linarith
  have hη : η ∈ Set.Icc (0:ℝ) 1 := ⟨hη0.le, hη1⟩
  have h1b : 0 < 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
  have ha : 0 < a := Real.sqrt_pos.2 h1b
  have hab : a ^ 2 + b ^ 2 = 1 := by simp only [a]; rw [Real.sq_sqrt h1b.le]; ring
  have hR : 0 < R := by simp only [R]; positivity
  have hs : 0 < s := by simp only [s]; positivity
  -- geometry of each instance
  have hgeom : ∀ π, ystar π ∈ K π ∧ ∀ y ∈ K π, L / 2 * ∑ i, (hor y i - s *
      optimizerPoint (hardRho T) (hardTopWeight d) (permutedHardWeight d π) i) ^ 2 ≤
        liftObjective L μ (s * M) tc y - liftObjective L μ (s * M) tc (ystar π) :=
    fun π => (hard_geometry T π hL.le hμ hα hD hD2 hb hshape).1
  -- the simulation on the original family
  let qmap : LQuery d → PairedQuery d := fun q => ((0 : Fin d → ℝ), fun i => hor q.2 i)
  let tr : LQuery d → PairedAnswer d → LAnswer d := fun q a' =>
    (liftObjective L μ (s * M) tc q.1, liftGrad L μ (s * M) tc q.1, liftAnswer C a b η R q.2 a'.2.2)
  let omap : Lifted d → (Fin d → ℝ) := fun y i => hor y i / s
  have hfac : ∀ π q, liftedOracle L μ (s * M) tc O π q =
      tr q (concreteOracle d (hardRho T) π (qmap q)) := by
    intro π q
    have hO' := lifted_lmo_eq hd π ha hb.1 hab hη hR (O π) (hO π) (hO0 π) q.2
    simp only [liftedOracle, tr, qmap, concreteOracle]
    rw [hO']
  let S' : U → DeterministicAdaptiveStrategy (PairedQuery d) (PairedAnswer d) (Fin d → ℝ) :=
    fun u => transferStrategy (S u) qmap tr omap
  have hrun : ∀ u π, (S' u).run (concreteOracle d (hardRho T)) π T =
      omap ((S u).run (liftedOracle L μ (s * M) tc O) π T) :=
    fun u π => transfer_run (S u) qmap tr omap _ _ hfac π T
  -- uniform bound on the outputs
  have hbound : ∀ u π, ‖(S u).run (liftedOracle L μ (s * M) tc O) π T‖ ≤
      R * (η * (a * (Real.sqrt 2 * C)) + (1 - η) * b) := fun u π =>
    lifted_norm_le (fun i => hardWeight_nonneg d (π i)) ha.le hb.1.le hC.le hab hη hR.le (hfeas u π)
  have homap : Continuous omap := by
    simp only [omap]
    exact continuous_pi fun i => (continuous_hor i).div_const s
  -- the estimator bound for the simulated method
  have hint : ∀ π, Integrable (fun u => halfMSE (hardRho T) π
      ((S' u).run (concreteOracle d (hardRho T)) π T)) ν := by
    intro π
    simp only [hrun]
    have hG : Continuous fun y : Lifted d => halfMSE (hardRho T) π (omap y) := by
      unfold halfMSE
      have := fun i : Fin d => (continuous_apply i).comp homap
      fun_prop
    exact integrable_cont_bounded ν (hmeas π) (fun u => hbound u π) hG
  have hest := estimator_randomized ν T S' hint
  -- loss inequality and integrability of the loss
  have hloss : ∀ π u, L * s ^ 2 * halfMSE (hardRho T) π ((S' u).run (concreteOracle d (hardRho T)) π T)
      ≤ liftObjective L μ (s * M) tc ((S u).run (liftedOracle L μ (s * M) tc O) π T)
        - liftObjective L μ (s * M) tc (ystar π) := by
    intro π u
    rw [hrun]
    simp only [omap]
    rw [halfMSE_rescale (hardRho T) π hs]
    exact (hgeom π).2 _ (hfeas u π)
  have hint2 : ∀ π, Integrable (fun u =>
      liftObjective L μ (s * M) tc ((S u).run (liftedOracle L μ (s * M) tc O) π T)
        - liftObjective L μ (s * M) tc (ystar π)) ν := fun π =>
    integrable_cont_bounded ν (hmeas π) (fun u => hbound u π)
      ((continuous_liftObjective L μ (s * M) tc).sub continuous_const)
  -- the constant
  have hC2 : C ^ 2 = 1 / ((64 * ((T:ℝ) + 1)) ^ 2 + 64 * ((T:ℝ) + 1) + 2) := by
    simp only [C, d]; rw [hardC_sq, linearProofDimension_cast]
  have hc1 : Real.sqrt 2 * C ≤ 1 := by
    have h2 : (Real.sqrt 2 * C) ^ 2 ≤ 1 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), hC2]
      rw [mul_one_div, div_le_one (by positivity)]
      nlinarith
    nlinarith [Real.sqrt_nonneg 2]
  have hscale := lift_scale (R := R) hR hm0 hm1 hc hc1 hb.1.le ha.le hab
    (by simpa [a, mul_comm, mul_assoc, mul_left_comm] using hshape)
  have hconst := lower_constant T hL.le hα hD hD2 hC hC2 (s := s) hscale
  have hdcast : (d : ℝ) = 64 * ((T:ℝ) + 1) := linearProofDimension_cast T
  suffices hmain : lowerRate lowerConst L α D T ≤
      (FinitePMF.uniform _).expect (fun π => ∫ u,
        (liftObjective L μ (s * M) tc ((S u).run (liftedOracle L μ (s * M) tc O) π T)
          - liftObjective L μ (s * M) tc (ystar π)) ∂ν) from
    ⟨hmain, exists_ge_of_le_expect _ _ hmain⟩
  calc lowerRate lowerConst L α D T
      ≤ L * s ^ 2 * (C ^ 2 / (768 * (64 * ((T:ℝ) + 1)) ^ 2)) := hconst
    _ ≤ L * s ^ 2 * (FinitePMF.uniform _).expect (fun π => ∫ u, halfMSE (hardRho T) π
          ((S' u).run (concreteOracle d (hardRho T)) π T) ∂ν) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← hdcast]; exact hest
    _ = (FinitePMF.uniform _).expect (fun π => ∫ u, L * s ^ 2 * halfMSE (hardRho T) π
          ((S' u).run (concreteOracle d (hardRho T)) π T) ∂ν) := by
        rw [← FinitePMF.expect_const_mul]
        congr 1; funext π; rw [integral_const_mul]
    _ ≤ _ := by
        apply FinitePMF.expect_mono
        intro π
        exact integral_mono ((hint π).const_mul _) (hint2 π) (fun u => hloss π u)


end Lemmata.LinearOracleStronglyConvex.Proof
