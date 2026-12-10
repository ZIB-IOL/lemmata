module

public import Lemmata.LinearOracleStronglyConvex.Proof.LowerBound
public import Lemmata.LinearOracleStronglyConvex.Proof.UCDefs
public import Lemmata.LinearOracleStronglyConvex.Proof.UCGeometry
public import Lemmata.LinearOracleStronglyConvex.Proof.CurvedBasics
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic

@[expose] public section

/-! **The lower bound for `(α, q)`-uniformly convex sets.** Strongly convex sets of bounded
diameter are uniformly convex (`uc_of_curved`), Minkowski sums keep uniform convexity
(`uc_add`), and the lift of `thm:lower` with a hidden scale `ucRH` and a public scale of order `D`
consists of `(α, q)`-uniformly convex sets of diameter `D` (`lifted_uc`). The lower bound of
`thm:lower` holds for every choice of lift parameters (`lower_bound_core`); with this choice it
gives `uc_lower_bound`. -/

namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace Pointwise
open Lemmata.FrankWolfe (IsUniformlyConvexSet)

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A smaller constant keeps uniform convexity (for convex sets). -/
lemma uc_mono {A : Set E} {α α' q : ℝ} (hA : Convex ℝ A) (h0 : 0 ≤ α) (hαα : α ≤ α')
    (hU : IsUniformlyConvexSet A α' q) : IsUniformlyConvexSet A α q := by
  intro x hx y hy θ hθ z hz
  set c := θ • x + (1 - θ) • y
  have hc : c ∈ A := hA hx hy hθ.1 (sub_nonneg.2 hθ.2) (by ring)
  have hp := hU x hx y hy θ hθ z hz
  set R' := θ * (1 - θ) * α' * ‖x - y‖ ^ q
  set R := θ * (1 - θ) * α * ‖x - y‖ ^ q
  have hθθ : 0 ≤ θ * (1 - θ) := mul_nonneg hθ.1 (sub_nonneg.2 hθ.2)
  have hpow : 0 ≤ ‖x - y‖ ^ q := Real.rpow_nonneg (norm_nonneg _) _
  have hR0 : 0 ≤ R := by positivity
  have hRR : R ≤ R' := by
    simp only [R, R']
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hαα hθθ) hpow
  by_cases hR' : R' = 0
  · have : R = 0 := le_antisymm (hR' ▸ hRR) hR0
    rw [this, zero_smul, add_zero]; exact hc
  have hR'pos : 0 < R' := lt_of_le_of_ne (hR0.trans hRR) (Ne.symm hR')
  have hconv := hA hc hp (sub_nonneg.2 ((div_le_one hR'pos).2 hRR)) (div_nonneg hR0 hR'pos.le)
    (by ring)
  convert hconv using 1
  simp only [smul_add, smul_smul]
  rw [show R / R' * R' = R by field_simp]
  module

/-- A strongly convex set (manuscript convention, constant `β`) whose points are within `Δ` of each
other is `(β/(2Δ^{q-2}), q)`-uniformly convex. -/
theorem uc_of_curved {A : Set E} {β Δ q : ℝ} (hβ : 0 ≤ β) (hΔ : 0 < Δ) (hq : 2 ≤ q)
    (hA : Curved A β) (hdist : ∀ x ∈ A, ∀ z ∈ A, ‖x - z‖ ≤ Δ) :
    IsUniformlyConvexSet A (β / (2 * Δ ^ (q - 2))) q := by
  intro x hx y hy θ hθ z hz
  have hball := hA y hy x hx θ hθ
  apply hball
  rw [Metric.mem_closedBall, dist_eq_norm]
  have he : θ • x + (1 - θ) • y + (θ * (1 - θ) * (β / (2 * Δ ^ (q - 2))) * ‖x - y‖ ^ q) • z -
      ((1 - θ) • y + θ • x) = (θ * (1 - θ) * (β / (2 * Δ ^ (q - 2))) * ‖x - y‖ ^ q) • z := by abel
  rw [he, norm_smul, hz, mul_one, Real.norm_eq_abs, norm_sub_rev y x]
  have hθθ : 0 ≤ θ * (1 - θ) := mul_nonneg hθ.1 (sub_nonneg.2 hθ.2)
  have hΔq : 0 < Δ ^ (q - 2) := Real.rpow_pos_of_pos hΔ _
  have hd : ‖x - y‖ ≤ Δ := hdist x hx y hy
  -- ‖x-y‖^q ≤ Δ^{q-2} ‖x-y‖²
  have hpow : ‖x - y‖ ^ q ≤ Δ ^ (q - 2) * ‖x - y‖ ^ 2 := by
    by_cases h0 : ‖x - y‖ = 0
    · rw [h0, Real.zero_rpow (by linarith)]; positivity
    have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have e : ‖x - y‖ ^ q = ‖x - y‖ ^ (q - 2) * ‖x - y‖ ^ 2 := by
      rw [← Real.rpow_natCast ‖x - y‖ 2, ← Real.rpow_add hpos]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hpos.le hd (by linarith)) (sq_nonneg _)
  have hval : 0 ≤ θ * (1 - θ) * (β / (2 * Δ ^ (q - 2))) * ‖x - y‖ ^ q := by
    have := Real.rpow_nonneg (norm_nonneg (x - y)) q; positivity
  rw [abs_of_nonneg hval]
  calc θ * (1 - θ) * (β / (2 * Δ ^ (q - 2))) * ‖x - y‖ ^ q
      ≤ θ * (1 - θ) * (β / (2 * Δ ^ (q - 2))) * (Δ ^ (q - 2) * ‖x - y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = β / 2 * θ * (1 - θ) * ‖x - y‖ ^ 2 := by field_simp

/-- `(a+b)^q ≤ 2^{q-1}(a^q+b^q)` for `a, b ≥ 0`, `q ≥ 1`. -/
lemma add_rpow_le_two {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 1 ≤ q) :
    (a + b) ^ q ≤ 2 ^ (q - 1) * (a ^ q + b ^ q) := by
  have hc := (convexOn_rpow hq).2 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 hb)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at hc
  have e1 : 1/2 * a + 1/2 * b = (a + b) / 2 := by ring
  rw [e1, Real.div_rpow (by positivity) (by norm_num)] at hc
  have h2 : (0:ℝ) < 2 ^ q := by positivity
  have e2 : (2:ℝ) ^ q = 2 * 2 ^ (q - 1) := by
    rw [show q = 1 + (q - 1) by ring, Real.rpow_add (by norm_num), Real.rpow_one]; ring_nf
  rw [div_le_iff₀ h2] at hc
  nlinarith [Real.rpow_nonneg ha q, Real.rpow_nonneg hb q]

/-- Minkowski sums: if `A` and `B` are convex and `(2^{q-1}α, q)`-uniformly convex, then `A + B`
is `(α, q)`-uniformly convex. -/
theorem uc_add {A B : Set E} {α q : ℝ} (hα : 0 ≤ α) (hq : 1 ≤ q) (hA : Convex ℝ A)
    (hB : Convex ℝ B) (hUA : IsUniformlyConvexSet A (2 ^ (q - 1) * α) q)
    (hUB : IsUniformlyConvexSet B (2 ^ (q - 1) * α) q) : IsUniformlyConvexSet (A + B) α q := by
  rintro _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ _ ⟨a₂, ha₂, b₂, hb₂, rfl⟩ θ hθ z hz
  set dA := a₁ - a₂; set dB := b₁ - b₂
  have hθθ : 0 ≤ θ * (1 - θ) := mul_nonneg hθ.1 (sub_nonneg.2 hθ.2)
  set k := 2 ^ (q - 1) * α
  have hk : 0 ≤ k := by positivity
  set sA := θ * (1 - θ) * k * ‖dA‖ ^ q
  set sB := θ * (1 - θ) * k * ‖dB‖ ^ q
  set t := θ * (1 - θ) * α * ‖a₁ + b₁ - (a₂ + b₂)‖ ^ q
  have hsA : 0 ≤ sA := by have := Real.rpow_nonneg (norm_nonneg dA) q; positivity
  have hsB : 0 ≤ sB := by have := Real.rpow_nonneg (norm_nonneg dB) q; positivity
  have ht0 : 0 ≤ t := by have := Real.rpow_nonneg (norm_nonneg (a₁ + b₁ - (a₂ + b₂))) q; positivity
  have htle : t ≤ sA + sB := by
    have hdiff : a₁ + b₁ - (a₂ + b₂) = dA + dB := by simp only [dA, dB]; abel
    have h1 : ‖dA + dB‖ ^ q ≤ (‖dA‖ + ‖dB‖) ^ q :=
      Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) (by linarith)
    have h2 := add_rpow_le_two (norm_nonneg dA) (norm_nonneg dB) hq
    simp only [t, sA, sB, k, hdiff]
    have hm : 0 ≤ θ * (1 - θ) * α := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (h1.trans h2) hm]
  set cA := θ • a₁ + (1 - θ) • a₂
  set cB := θ • b₁ + (1 - θ) • b₂
  have hcA : cA ∈ A := hA ha₁ ha₂ hθ.1 (sub_nonneg.2 hθ.2) (by ring)
  have hcB : cB ∈ B := hB hb₁ hb₂ hθ.1 (sub_nonneg.2 hθ.2) (by ring)
  have hpA := hUA a₁ ha₁ a₂ ha₂ θ hθ z hz
  have hpB := hUB b₁ hb₁ b₂ hb₂ θ hθ z hz
  change cA + sA • z ∈ A at hpA; change cB + sB • z ∈ B at hpB
  have hdecomp : θ • (a₁ + b₁) + (1 - θ) • (a₂ + b₂) + t • z = (cA + cB) + t • z := by
    simp only [cA, cB, smul_add]; abel
  rw [hdecomp]
  by_cases hs : sA + sB = 0
  · have ht : t = 0 := le_antisymm (hs ▸ htle) ht0
    rw [ht, zero_smul, add_zero]; exact Set.add_mem_add hcA hcB
  have hspos : 0 < sA + sB := lt_of_le_of_ne (add_nonneg hsA hsB) (Ne.symm hs)
  set l := t / (sA + sB)
  have hl0 : 0 ≤ l := div_nonneg ht0 hspos.le
  have hl1 : l ≤ 1 := (div_le_one hspos).2 htle
  have hA' : cA + (l * sA) • z ∈ A := by
    have := hA hcA hpA (sub_nonneg.2 hl1) hl0 (by ring)
    convert this using 1; simp only [smul_add, smul_smul]; module
  have hB' : cB + (l * sB) • z ∈ B := by
    have := hB hcB hpB (sub_nonneg.2 hl1) hl0 (by ring)
    convert this using 1; simp only [smul_add, smul_smul]; module
  have ht' : t = l * sA + l * sB := by simp only [l]; field_simp
  have := Set.add_mem_add hA' hB'
  convert this using 1
  rw [ht', add_smul]; abel

end
end Lemmata.LinearOracleStronglyConvex.Proof
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace Pointwise
open Lemmata.FrankWolfe (IsUniformlyConvexSet)
open Lemmata.DistributionalLowerBounds.Proof MeasureTheory

lemma liftedBody_eq_add {d : ℕ} (w : Fin d → ℝ) (a b C η R : ℝ) :
    liftedBody w a b C η R = (R*η) • hiddenSummand w a b C + (R*(1-η)) • publicSummand d a := by
  ext y; constructor
  · rintro ⟨_, ⟨h, hh, p, hp, rfl⟩, rfl⟩
    exact ⟨(R*η) • h, ⟨h, hh, rfl⟩, (R*(1-η)) • p, ⟨p, hp, rfl⟩, by
      simp only [smul_add, smul_smul]⟩
  · rintro ⟨_, ⟨h, hh, rfl⟩, _, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨η • h + (1-η) • p, ⟨h, hh, p, hp, rfl⟩, by simp only [smul_add, smul_smul]⟩

/-- Uniform convexity of the lifted body when both scaled summands satisfy the
`(2^{q-1}α, q)` bound obtained from their curvature and diameters. -/
theorem lifted_uc {d : ℕ} (hd : 0 < d) {w : Fin d → ℝ} {a b C η R α q : ℝ} (hw : ∀ i, 0 ≤ w i)
    (ha : 0 < a) (hb : 0 < b) (hab : a ^ 2 + b ^ 2 = 1) (hnorm : ∑ i, w i ^ 2 + 2 * C ^ 2 = 1)
    (hC : 0 < C) (hη0 : 0 < η) (hη1 : η < 1) (hR : 0 < R) (hα : 0 ≤ α) (hq : 2 ≤ q)
    (hHc : 2 ^ (q-1) * α ≤ 1 / (2 * (R*η) * (2 * (R*η) * (a * (Real.sqrt 2 * C))) ^ (q-2)))
    (hPc : 2 ^ (q-1) * α ≤ 1 / (2 * (R*(1-η)) * (2 * (R*(1-η)) * b) ^ (q-2))) :
    IsUniformlyConvexSet (liftedBody w a b C η R) α q := by
  rw [liftedBody_eq_add]
  have hRH : 0 < R*η := mul_pos hR hη0
  have hRP : 0 < R*(1-η) := mul_pos hR (by linarith)
  have hHcur : Curved (hiddenSummand w a b C) 1 := by
    rw [hiddenSummand_eq_iInter hw ha.le hb.le hab hnorm]
    exact curved_iInter fun σ => closedBall_one_curved _
  have hPcur : Curved (publicSummand d a) 1 := by
    rw [publicSummand_eq_iInter hd ha.le]
    exact curved_iInter fun v => closedBall_one_curved _
  have hHconv : Convex ℝ (hiddenSummand w a b C) := by
    rw [hiddenSummand_eq_iInter hw ha.le hb.le hab hnorm]
    exact convex_iInter fun σ => convex_closedBall _ _
  have hPconv : Convex ℝ (publicSummand d a) := by
    rw [publicSummand_eq_iInter hd ha.le]
    exact convex_iInter fun v => convex_closedBall _ _
  -- the hidden part
  have hH : IsUniformlyConvexSet ((R*η) • hiddenSummand w a b C) (2 ^ (q-1) * α) q := by
    have hc := curved_smul hRH hHcur
    have hΔ : 0 < 2 * (R*η) * (a * (Real.sqrt 2 * C)) := by positivity
    have hdist : ∀ x ∈ (R*η) • hiddenSummand w a b C, ∀ z ∈ (R*η) • hiddenSummand w a b C,
        ‖x - z‖ ≤ 2 * (R*η) * (a * (Real.sqrt 2 * C)) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩
      have h1 := hidden_norm_le hw ha.le hb.le hC.le hx
      have h2 := hidden_norm_le hw ha.le hb.le hC.le hz
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hRH]
      nlinarith [norm_sub_le x z]
    have hu := uc_of_curved (by positivity) hΔ hq hc hdist
    apply uc_mono (hHconv.smul _) (by positivity) _ hu
    calc 2 ^ (q-1) * α ≤ 1 / (2 * (R*η) * (2 * (R*η) * (a * (Real.sqrt 2 * C))) ^ (q-2)) := hHc
      _ = 1 / (R*η) / (2 * (2 * (R*η) * (a * (Real.sqrt 2 * C))) ^ (q-2)) := by field_simp
  -- the public part
  have hP : IsUniformlyConvexSet ((R*(1-η)) • publicSummand d a) (2 ^ (q-1) * α) q := by
    have hc := curved_smul hRP hPcur
    have hΔ : 0 < 2 * (R*(1-η)) * b := by positivity
    have hdist : ∀ x ∈ (R*(1-η)) • publicSummand d a, ∀ z ∈ (R*(1-η)) • publicSummand d a,
        ‖x - z‖ ≤ 2 * (R*(1-η)) * b := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩
      have h1 := public_norm_le ha.le hb.le hab hx
      have h2 := public_norm_le ha.le hb.le hab hz
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hRP]
      nlinarith [norm_sub_le x z]
    have hu := uc_of_curved (by positivity) hΔ hq hc hdist
    apply uc_mono (hPconv.smul _) (by positivity) _ hu
    calc 2 ^ (q-1) * α ≤ 1 / (2 * (R*(1-η)) * (2 * (R*(1-η)) * b) ^ (q-2)) := hPc
      _ = 1 / (R*(1-η)) / (2 * (2 * (R*(1-η)) * b) ^ (q-2)) := by field_simp
  exact uc_add hα (by linarith) (hHconv.smul _) (hPconv.smul _) hH hP

end Lemmata.LinearOracleStronglyConvex.Proof
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace Pointwise
open Lemmata.DistributionalLowerBounds.Proof MeasureTheory

/-- `thm:lower` for an arbitrary choice of the lift parameters `(R, η, a, b)`: every valid method
has expected error at least `L s² C²/(768 d²)` with `s = Rηa`, and so does some fixed member. -/
theorem lower_bound_core (T : ℕ) {L μ R η a b : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hR : 0 < R)
    (hη : η ∈ Set.Icc (0:ℝ) 1) (hη0 : 0 < η) (ha : 0 < a) (hb : 0 < b) (hab : a ^ 2 + b ^ 2 = 1) :
    let d := linearProofDimension T
    let C := hardC d
    let M := objectiveCenter (hardRho T) (hardTopWeight d)
    let lam := optimizerMultiplier (hardRho T)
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
        L * s ^ 2 * (C ^ 2 / (768 * (d:ℝ) ^ 2)) ≤
          (FinitePMF.uniform _).expect (fun π => ∫ u,
            (liftObjective L μ (s * M) tc ((S u).run (liftedOracle L μ (s * M) tc O) π T)
              - liftObjective L μ (s * M) tc (ystar π)) ∂ν) ∧
        ∃ π, L * s ^ 2 * (C ^ 2 / (768 * (d:ℝ) ^ 2)) ≤ ∫ u,
            (liftObjective L μ (s * M) tc ((S u).run (liftedOracle L μ (s * M) tc O) π T)
              - liftObjective L μ (s * M) tc (ystar π)) ∂ν := by
  intro d C M lam s t₀ tc K ystar O hO hO0 U _ ν _ S hfeas hmeas
  have hd : 0 < d := by simp [d, linearProofDimension]
  have hC : 0 < C := hardC_pos d
  have hs : 0 < s := by simp only [s]; positivity
  have hlam : 0 ≤ lam := by
    have := (hardRho_spec T).1
    simp only [lam, optimizerMultiplier]; exact div_nonneg this.1.le (by linarith [this.2])
  -- geometry of each instance
  have hgeom : ∀ π, ystar π ∈ K π ∧ ∀ y ∈ K π, L / 2 * ∑ i, (hor y i - s *
      optimizerPoint (hardRho T) (hardTopWeight d) (permutedHardWeight d π) i) ^ 2 ≤
        liftObjective L μ (s * M) tc y - liftObjective L μ (s * M) tc (ystar π) :=
    fun π => lifted_optimizer_loss hd (concrete_baseFacts T π) (concrete_stationarity T π) hlam
      ha.le hb.le hab hη hR.le hL.le hμ
  -- the simulation on the original family
  let qmap : LQuery d → PairedQuery d := fun q => ((0 : Fin d → ℝ), fun i => hor q.2 i)
  let tr : LQuery d → PairedAnswer d → LAnswer d := fun q a' =>
    (liftObjective L μ (s * M) tc q.1, liftGrad L μ (s * M) tc q.1, liftAnswer C a b η R q.2 a'.2.2)
  let omap : Lifted d → (Fin d → ℝ) := fun y i => hor y i / s
  have hfac : ∀ π q, liftedOracle L μ (s * M) tc O π q =
      tr q (concreteOracle d (hardRho T) π (qmap q)) := by
    intro π q
    have hO' := lifted_lmo_eq hd π ha hb hab hη hR (O π) (hO π) (hO0 π) q.2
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
    lifted_norm_le (fun i => hardWeight_nonneg d (π i)) ha.le hb.le hC.le hab hη hR.le (hfeas u π)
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
  have hdcast : (d : ℝ) = 64 * ((T:ℝ) + 1) := linearProofDimension_cast T
  suffices hmain : L * s ^ 2 * (C ^ 2 / (768 * (d:ℝ) ^ 2)) ≤
      (FinitePMF.uniform _).expect (fun π => ∫ u,
        (liftObjective L μ (s * M) tc ((S u).run (liftedOracle L μ (s * M) tc O) π T)
          - liftObjective L μ (s * M) tc (ystar π)) ∂ν) from
    ⟨hmain, exists_ge_of_le_expect _ _ hmain⟩
  calc L * s ^ 2 * (C ^ 2 / (768 * (d:ℝ) ^ 2))
      ≤ L * s ^ 2 * (FinitePMF.uniform _).expect (fun π => ∫ u, halfMSE (hardRho T) π
          ((S' u).run (concreteOracle d (hardRho T)) π T) ∂ν) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hest
    _ = (FinitePMF.uniform _).expect (fun π => ∫ u, L * s ^ 2 * halfMSE (hardRho T) π
          ((S' u).run (concreteOracle d (hardRho T)) π T) ∂ν) := by
        rw [← FinitePMF.expect_const_mul]
        congr 1; funext π; rw [integral_const_mul]
    _ ≤ _ := by
        apply FinitePMF.expect_mono
        intro π
        exact integral_mono ((hint π).const_mul _) (hint2 π) (fun u => hloss π u)


end Lemmata.LinearOracleStronglyConvex.Proof
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace Pointwise
open Lemmata.FrankWolfe (IsUniformlyConvexSet)
open Lemmata.DistributionalLowerBounds.Proof MeasureTheory


section
variable {q α D C : ℝ}

lemma ucRHstar_pos (hα : 0 < α) (hC : 0 < C) : 0 < ucRHstar q α C := by
  unfold ucRHstar
  have := Real.rpow_pos_of_pos (show 0 < Real.sqrt 6 * C by positivity) (q-2)
  exact Real.rpow_pos_of_pos (by positivity) _

lemma ucRH_pos (hα : 0 < α) (hD : 0 < D) (hC : 0 < C) : 0 < ucRH q α D C :=
  lt_min (ucRHstar_pos hα hC) (by positivity)

/-- The hidden condition: `2^q α (√6 C)^{q-2} R_H^{q-1} ≤ 1`. -/
lemma ucRH_cond (hα : 0 < α) (hq : 2 ≤ q) (hD : 0 < D) (hC : 0 < C) :
    2^q*α*(Real.sqrt 6*C)^(q-2)*(ucRH q α D C)^(q-1) ≤ 1 := by
  have hR := ucRH_pos (q := q) hα hD hC
  have hle : ucRH q α D C ≤ ucRHstar q α C := min_le_left _ _
  have hK : 0 < 2^q*α*(Real.sqrt 6*C)^(q-2) := by
    have := Real.rpow_pos_of_pos (show 0 < Real.sqrt 6 * C by positivity) (q-2); positivity
  have hpow : (ucRHstar q α C)^(q-1) = 1/(2^q*α*(Real.sqrt 6*C)^(q-2)) := by
    unfold ucRHstar
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
  have hmono : (ucRH q α D C)^(q-1) ≤ (ucRHstar q α C)^(q-1) :=
    Real.rpow_le_rpow hR.le hle (by linarith)
  rw [hpow] at hmono
  calc 2^q*α*(Real.sqrt 6*C)^(q-2)*(ucRH q α D C)^(q-1)
      ≤ 2^q*α*(Real.sqrt 6*C)^(q-2)*(1/(2^q*α*(Real.sqrt 6*C)^(q-2))) :=
        mul_le_mul_of_nonneg_left hmono hK.le
    _ = 1 := by field_simp

/-- The explicit rate: `R_H² C² ≥ min(D²/24, (2^qα)^{-2/(q-1)} 6^{-(q-2)/(q-1)} (C²)^{1/(q-1)})`. -/
lemma ucRH_sq_bound (hα : 0 < α) (hq : 2 ≤ q) (hD : 0 < D) (hC : 0 < C) :
    min (D^2/24) ((2^q*α)^(-2/(q-1)) * 6^(-(q-2)/(q-1)) * (C^2)^(1/(q-1))) ≤
      (ucRH q α D C)^2 * C^2 := by
  have hq1 : 0 < q - 1 := by linarith
  have h6 : (0:ℝ) < Real.sqrt 6 := by positivity
  rcases min_choice (ucRHstar q α C) (D/(2*Real.sqrt 6*C)) with hm | hm
  · -- R_H = R*
    apply (min_le_right _ _).trans (le_of_eq _)
    rw [show ucRH q α D C = ucRHstar q α C from hm]
    unfold ucRHstar
    have hX : 0 < 2^q*α := by positivity
    have hY : 0 < (Real.sqrt 6*C)^(q-2) := Real.rpow_pos_of_pos (by positivity) _
    have hZ : 0 < 1/(2^q*α*(Real.sqrt 6*C)^(q-2)) := by positivity
    have hR : 0 < (1/(2^q*α*(Real.sqrt 6*C)^(q-2)))^(1/(q-1)) := Real.rpow_pos_of_pos hZ _
    have hLpos : 0 < (2^q*α)^(-2/(q-1)) * 6^(-(q-2)/(q-1)) * (C^2)^(1/(q-1)) := by positivity
    have hRpos : 0 < ((1/(2^q*α*(Real.sqrt 6*C)^(q-2)))^(1/(q-1)))^2 * C^2 := by positivity
    have hlogL : Real.log ((2^q*α)^(-2/(q-1)) * 6^(-(q-2)/(q-1)) * (C^2)^(1/(q-1))) =
        -2/(q-1)*Real.log (2^q*α) + (-(q-2)/(q-1))*Real.log 6 + 1/(q-1)*(2*Real.log C) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_rpow hX, Real.log_rpow (by norm_num), Real.log_rpow (by positivity), Real.log_pow]
      push_cast; ring
    have hlogR : Real.log (((1/(2^q*α*(Real.sqrt 6*C)^(q-2)))^(1/(q-1)))^2 * C^2) =
        2*(1/(q-1)*(-(Real.log (2^q*α) + (q-2)*(Real.log 6/2 + Real.log C)))) + 2*Real.log C := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hZ, Real.log_pow,
        one_div (2^q*α*(Real.sqrt 6*C)^(q-2)), Real.log_inv, Real.log_mul hX.ne' hY.ne',
        Real.log_rpow (by positivity), Real.log_mul h6.ne' hC.ne', Real.log_sqrt (by norm_num)]
      push_cast; ring
    rw [← Real.exp_log hLpos, ← Real.exp_log hRpos, hlogL, hlogR]
    congr 1; field_simp; ring
  · -- R_H = D/(2√6 C)
    apply (min_le_left _ _).trans (le_of_eq _)
    rw [show ucRH q α D C = D/(2*Real.sqrt 6*C) from hm]
    field_simp
    rw [Real.sq_sqrt (by norm_num)]; ring

end
end Lemmata.LinearOracleStronglyConvex.Proof
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace Pointwise
open Lemmata.FrankWolfe (IsUniformlyConvexSet)
open Lemmata.DistributionalLowerBounds.Proof MeasureTheory

/-- **The lower bound for `(α, q)`-uniformly convex sets.** For `q ≥ 2`, `2^q α D^{q-1} ≤ 1` and
every horizon `T`, the lift with hidden scale `R_H = ucRH`, public scale `R_P = D - √6 C R_H`,
`a = √3/2`, `b = 1/2` consists of convex `(α, q)`-uniformly convex sets of diameter exactly `D`
(in dimension `64(T+1)+2`), and every randomized method with at most `T` calls has expected error
at least `ucLowerRate = L/(1024 d²) min(D²/24, (2^qα)^{-2/(q-1)} 6^{-(q-2)/(q-1)} (2d²)^{-1/(q-1)})`,
`d = 64(T+1)`, under the uniform distribution and for some fixed member of the family. -/
theorem uc_lower_bound (T : ℕ) {L μ α q D : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hα : 0 < α) (hq : 2 ≤ q)
    (hD : 0 < D) (hsmall : 2^q*α*D^(q-1) ≤ 1) :
    let d := linearProofDimension T
    let C := hardC d
    let RH := ucRH q α D C
    let RP := D - Real.sqrt 6*C*RH
    let R := RH + RP
    let η := RH/R
    let a := Real.sqrt 3/2
    let b := (1:ℝ)/2
    let M := objectiveCenter (hardRho T) (hardTopWeight d)
    let lam := optimizerMultiplier (hardRho T)
    let s := R * η * a
    let t₀ := R * (1 - η) * b
    let tc := t₀ + L * R * η * lam * b / μ
    let K : Equiv.Perm (Fin d) → Set (Lifted d) := fun π => liftedBody (permutedHardWeight d π) a b C η R
    let ystar : Equiv.Perm (Fin d) → Lifted d := fun π =>
      mkL (fun i => s * optimizerPoint (hardRho T) (hardTopWeight d) (permutedHardWeight d π) i) t₀ 0
    (∀ π, Convex ℝ (K π) ∧ IsUniformlyConvexSet (K π) α q ∧ Metric.diam (K π) = D) ∧
    ∀ (O : Equiv.Perm (Fin d) → Lifted d → Lifted d),
      (∀ π P, O π P ∈ K π ∧ ∀ y ∈ K π, ⟪P, O π P⟫_ℝ ≤ ⟪P, y⟫_ℝ) → (∀ π, O π 0 = 0) →
      ∀ {U : Type} [MeasurableSpace U] (ν : Measure U) [IsProbabilityMeasure ν]
        (S : U → DeterministicAdaptiveStrategy (LQuery d) (LAnswer d) (Lifted d)),
        (∀ u π, (S u).run (liftedOracle L μ (s * M) tc O) π T ∈ K π) →
        (∀ π, Measurable fun u => (S u).run (liftedOracle L μ (s * M) tc O) π T) →
        ucLowerRate q α D L T ≤
          (FinitePMF.uniform _).expect (fun π => ∫ u,
            (liftObjective L μ (s * M) tc ((S u).run (liftedOracle L μ (s * M) tc O) π T)
              - liftObjective L μ (s * M) tc (ystar π)) ∂ν) ∧
        ∃ π, ucLowerRate q α D L T ≤ ∫ u,
            (liftObjective L μ (s * M) tc ((S u).run (liftedOracle L μ (s * M) tc O) π T)
              - liftObjective L μ (s * M) tc (ystar π)) ∂ν := by
  intro d C RH RP R η a b M lam s t₀ tc K ystar
  have hd : 0 < d := by simp [d, linearProofDimension]
  have hC : 0 < C := hardC_pos d
  have h6 : (0:ℝ) < Real.sqrt 6 := by positivity
  have hRH : 0 < RH := ucRH_pos hα hD hC
  have hRHle : RH ≤ D/(2*Real.sqrt 6*C) := min_le_right _ _
  have hcRH : Real.sqrt 6*C*RH ≤ D/2 := by
    have := mul_le_mul_of_nonneg_left hRHle (show 0 ≤ Real.sqrt 6*C by positivity)
    calc _ ≤ Real.sqrt 6*C*(D/(2*Real.sqrt 6*C)) := this
      _ = D/2 := by field_simp
  have hRP : D/2 ≤ RP := by simp only [RP]; linarith
  have hRP0 : 0 < RP := by linarith
  have hRPD : RP ≤ D := by simp only [RP]; nlinarith [mul_pos (mul_pos h6 hC) hRH]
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
  have hs6 : a * Real.sqrt 2 = Real.sqrt 6 / 2 := by
    simp only [a]; rw [div_mul_eq_mul_div, ← Real.sqrt_mul (by norm_num)]; norm_num
  -- geometry of each member
  have hgeom : ∀ π, Convex ℝ (K π) ∧ IsUniformlyConvexSet (K π) α q ∧ Metric.diam (K π) = D := by
    intro π
    have hbase := concrete_baseFacts T π
    refine ⟨?_, ?_, ?_⟩
    · simp only [K]; rw [liftedBody_eq_add]
      have hH : Convex ℝ (hiddenSummand (permutedHardWeight d π) a b C) := by
        rw [hiddenSummand_eq_iInter hbase.w_nonneg ha.le hb.le hab hbase.normalization]
        exact convex_iInter fun σ => convex_closedBall _ _
      have hP : Convex ℝ (publicSummand d a) := by
        rw [publicSummand_eq_iInter hd ha.le]; exact convex_iInter fun v => convex_closedBall _ _
      exact (hH.smul _).add (hP.smul _)
    · apply lifted_uc hd hbase.w_nonneg ha hb hab hbase.normalization hC hη0 hη1 hR hα.le hq
      · -- hidden condition
        rw [hRη, show 2 * RH * (a * (Real.sqrt 2 * C)) = Real.sqrt 6 * C * RH by
          rw [← mul_assoc a, hs6]; ring]
        have hpos6 : 0 < 2 * RH * (Real.sqrt 6*C*RH)^(q-2) := by
          have := Real.rpow_pos_of_pos (show 0 < Real.sqrt 6*C*RH by positivity) (q-2); positivity
        rw [le_div_iff₀ hpos6]
        have hcond := ucRH_cond (q := q) hα hq hD hC
        have e1 : (Real.sqrt 6*C*RH)^(q-2) = (Real.sqrt 6*C)^(q-2) * RH^(q-2) :=
          Real.mul_rpow (by positivity) hRH.le
        have e2 : RH * RH^(q-2) = RH^(q-1) := by
          rw [← Real.rpow_one_add' hRH.le (by linarith)]; ring_nf
        have e3 : (2:ℝ)^(q-1) * 2 = 2^q := by
          rw [← Real.rpow_add_one (by norm_num)]; ring_nf
        rw [e1]
        calc 2^(q-1)*α*(2*RH*((Real.sqrt 6*C)^(q-2)*RH^(q-2)))
            = (2^(q-1)*2)*α*(Real.sqrt 6*C)^(q-2)*(RH*RH^(q-2)) := by ring
          _ = 2^q*α*(Real.sqrt 6*C)^(q-2)*RH^(q-1) := by rw [e2, e3]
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
      rw [lifted_diam hbase.w_nonneg ha.le hb.le hC.le hab hη hR.le]
      have : R * (η * (a * (Real.sqrt 2 * C)) + (1 - η) * b) = (R*η)*(a*Real.sqrt 2)*C + R*(1-η)*b := by ring
      rw [this, hRη, hR1η, hs6]; simp only [RP, b]; ring
  refine ⟨hgeom, ?_⟩
  intro O hO hO0 U _ ν _ S hfeas hmeas
  obtain ⟨hmain, π, hπ⟩ := lower_bound_core T hL hμ hR hη hη0 ha hb hab O hO hO0 ν S hfeas hmeas
  -- the rate
  have hdcast : (d:ℝ) = 64*((T:ℝ)+1) := linearProofDimension_cast T
  have hC2 : C^2 = 1/((d:ℝ)^2 + d + 2) := by simp only [C]; rw [hardC_sq]
  have hd2 : (2:ℝ) ≤ d := by rw [hdcast]; have := (Nat.cast_nonneg T : (0:ℝ) ≤ T); linarith
  have hCd : 1/(2*(d:ℝ)^2) ≤ C^2 := by
    rw [hC2]; apply one_div_le_one_div_of_le (by positivity); nlinarith
  have hq1 : 0 < q - 1 := by linarith
  have hpow : (2*(d:ℝ)^2)^(-1/(q-1)) ≤ (C^2)^(1/(q-1)) := by
    rw [show -1/(q-1) = -(1/(q-1)) by ring, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
      ← one_div]
    exact Real.rpow_le_rpow (by positivity) hCd (by positivity)
  have hsq := ucRH_sq_bound (q := q) hα hq hD hC
  have hmin : min (D^2/24) ((2^q*α)^(-2/(q-1)) * 6^(-(q-2)/(q-1)) * (2*(d:ℝ)^2)^(-1/(q-1))) ≤
      RH^2 * C^2 := by
    refine le_trans (min_le_min_left _ ?_) hsq
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hrate : ucLowerRate q α D L T ≤ L * s ^ 2 * (C ^ 2 / (768 * (d:ℝ) ^ 2)) := by
    unfold ucLowerRate
    rw [← hdcast]
    have hs2 : s^2 = 3/4 * RH^2 := by
      simp only [s]; rw [hRη]; simp only [a]; rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [hs2]
    have hdpos : (0:ℝ) < d := by linarith
    calc L / (1024 * (d:ℝ) ^ 2) * min (D^2/24) ((2^q*α)^(-2/(q-1)) * 6^(-(q-2)/(q-1)) *
            (2*(d:ℝ)^2)^(-1/(q-1)))
        ≤ L / (1024 * (d:ℝ) ^ 2) * (RH^2 * C^2) := mul_le_mul_of_nonneg_left hmin (by positivity)
      _ = L * (3/4 * RH^2) * (C^2 / (768 * (d:ℝ)^2)) := by field_simp; ring
  exact ⟨hrate.trans hmain, π, hrate.trans hπ⟩

end Lemmata.LinearOracleStronglyConvex.Proof
