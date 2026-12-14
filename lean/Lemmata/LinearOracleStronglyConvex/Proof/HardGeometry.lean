module

public import Lemmata.LinearOracleStronglyConvex.Proof.LiftedBody
public import Lemmata.DistributionalLowerBounds.Proof.UnconditionalController
public import Mathlib.Tactic

/-! **`lem:hard-geometry` and `lem:sharp` for the actual lifted family of `thm:lower`.** The base
family (weights `w^π`, constant `C`, optimizer `u_π`, multiplier `λ`, center `M`, `ρ = hardRho T`)
is Pokutta's permuted family as formalized in Lemmata (entry 2610.00007); its facts discharge the
hypotheses of the parametric lemmas in `LiftedBody`. -/

@[expose] public section
open scoped InnerProductSpace Pointwise
namespace Lemmata.LinearOracleStronglyConvex.Proof
open Lemmata.DistributionalLowerBounds.Proof

/-- The base facts hold for the concrete permuted family of Pokutta (2026) (as formalized in
Lemmata): weights `w^π`, constant `C`, optimizer `u_π` at `ρ = hardRho T`. -/
theorem concrete_baseFacts (T : ℕ) (π : Equiv.Perm (Fin (linearProofDimension T))) :
    BaseFacts (permutedHardWeight (linearProofDimension T) π)
      (optimizerPoint (hardRho T) (hardTopWeight (linearProofDimension T))
        (permutedHardWeight (linearProofDimension T) π))
      (hardC (linearProofDimension T)) := by
  obtain ⟨hρ, hρeq⟩ := hardRho_spec T
  have hwd : ∀ i, permutedHardWeight (linearProofDimension T) π i ≤
      hardTopWeight (linearProofDimension T) :=
    fun i => hardWeight_le_top (linearProofDimension T) (π i)
  have hu : ∀ i, 0 ≤ optimizerPoint (hardRho T) (hardTopWeight (linearProofDimension T))
      (permutedHardWeight (linearProofDimension T) π) i :=
    fun i => mul_nonneg hρ.1.le (sub_nonneg.2 (hwd i))
  refine ⟨fun i => hardWeight_nonneg (linearProofDimension T) (π i), hu,
    permutedHardWeight_normalization (linearProofDimension T) π, ?_⟩
  have hb := optimizerPoint_boundary (permutedHardWeight (linearProofDimension T) π)
    (hardTopWeight (linearProofDimension T)) (hardRho T)
    (hardC (linearProofDimension T)) hρ.1.le hwd (by rw [rhoLHS_permutedHardWeight]; exact hρeq)
  unfold coordinateEnergy at hb
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hb
  have habs : ∑ i, permutedHardWeight (linearProofDimension T) π i *
      |optimizerPoint (hardRho T) (hardTopWeight (linearProofDimension T))
        (permutedHardWeight (linearProofDimension T) π) i| =
      ∑ i, permutedHardWeight (linearProofDimension T) π i *
        optimizerPoint (hardRho T) (hardTopWeight (linearProofDimension T))
          (permutedHardWeight (linearProofDimension T) π) i :=
    Finset.sum_congr rfl fun i _ => by rw [abs_of_nonneg (hu i)]
  linarith

/-- The base stationarity identity `M - u_i = λ(u_i + w_i)`. -/
theorem concrete_stationarity (T : ℕ) (π : Equiv.Perm (Fin (linearProofDimension T)))
    (i : Fin (linearProofDimension T)) :
    objectiveCenter (hardRho T) (hardTopWeight (linearProofDimension T)) -
        optimizerPoint (hardRho T) (hardTopWeight (linearProofDimension T))
          (permutedHardWeight (linearProofDimension T) π) i =
      optimizerMultiplier (hardRho T) *
        (optimizerPoint (hardRho T) (hardTopWeight (linearProofDimension T))
          (permutedHardWeight (linearProofDimension T) π) i +
          permutedHardWeight (linearProofDimension T) π i) := by
  have h := optimizer_stationarity (wd := hardTopWeight (linearProofDimension T))
    (w := permutedHardWeight (linearProofDimension T) π i) (hardRho_spec T).1.2.ne
  simp only [optimizerPoint]
  linarith


/-- **`lem:hard-geometry`** for the actual lifted family `K_π = R(ηH_π + (1-η)P_a)` of
`thm:lower`: `R = 1/α`, `m = αD/2`, `c_d = √2 C`, `η = min(1-m, m/c_d)/2`, `a = √(1-b²)` for a
root `b ∈ (0,1)` of the shape equation (`eq:shape`, see `shape_exists`), the objective
`f = (L/2)‖x - sM𝟏‖² + (μ/2)((t - t_c)² + z²)`. The optimizer is `y⋆_π = (s u_π, t₀, 0)` with
`f(y) - f(y⋆_π) ≥ (L/2)‖x - s u_π‖²` on `K_π`, `diam K_π = D`, and `K_π` is `α`-strongly
convex, and no larger constant works (`lem:sharp`). -/
theorem hard_geometry (T : ℕ) (π : Equiv.Perm (Fin (linearProofDimension T)))
    {L μ α D b : ℝ} (hL : 0 ≤ L) (hμ : 0 < μ) (hα : 0 < α) (hD : 0 < α * D) (hD2 : α * D < 2)
    (hb : b ∈ Set.Ioo (0:ℝ) 1)
    (hshape : min (1 - α * D / 2) (α * D / 2 / (Real.sqrt 2 * hardC (linearProofDimension T))) / 2
        * (Real.sqrt 2 * hardC (linearProofDimension T)) * Real.sqrt (1 - b ^ 2)
      + (1 - min (1 - α * D / 2) (α * D / 2 / (Real.sqrt 2 * hardC (linearProofDimension T))) / 2)
        * b = α * D / 2) :
    let d := linearProofDimension T
    let w := permutedHardWeight d π
    let C := hardC d
    let u := optimizerPoint (hardRho T) (hardTopWeight d) w
    let M := objectiveCenter (hardRho T) (hardTopWeight d)
    let lam := optimizerMultiplier (hardRho T)
    let R := 1 / α
    let η := min (1 - α * D / 2) (α * D / 2 / (Real.sqrt 2 * C)) / 2
    let a := Real.sqrt (1 - b ^ 2)
    let s := R * η * a
    let t₀ := R * (1 - η) * b
    let tc := t₀ + L * R * η * lam * b / μ
    let K := liftedBody w a b C η R
    let ystar : Lifted d := mkL (fun i => s * u i) t₀ 0
    (ystar ∈ K ∧ ∀ y ∈ K, L / 2 * ∑ i, (hor y i - s * u i) ^ 2 ≤
        liftObjective L μ (s * M) tc y - liftObjective L μ (s * M) tc ystar) ∧
      Metric.diam K = D ∧ Curved K α ∧ ∀ β, α < β → ¬ Curved K β := by
  intro d w C u M lam R η a s t₀ tc K ystar
  have hd : 0 < d := by simp [d, linearProofDimension]
  have hbase := concrete_baseFacts T π
  have hC : 0 < C := hardC_pos d
  have hc : 0 < Real.sqrt 2 * C := by positivity
  have hm0 : 0 < α * D / 2 := by linarith
  have hm1 : α * D / 2 < 1 := by linarith
  have hη0 : 0 ≤ η := by
    have : 0 < min (1 - α * D / 2) (α * D / 2 / (Real.sqrt 2 * C)) :=
      lt_min (by linarith) (div_pos hm0 hc)
    simp only [η]; linarith
  have hη1 : η ≤ 1 := by
    have : min (1 - α * D / 2) (α * D / 2 / (Real.sqrt 2 * C)) ≤ 1 - α * D / 2 := min_le_left _ _
    simp only [η]; linarith
  have hη : η ∈ Set.Icc (0:ℝ) 1 := ⟨hη0, hη1⟩
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hab : a ^ 2 + b ^ 2 = 1 := by
    simp only [a]; rw [Real.sq_sqrt (by nlinarith [hb.1, hb.2])]; ring
  have hR : 0 < R := by simp only [R]; positivity
  have hlam : 0 ≤ lam := by
    have := (hardRho_spec T).1
    simp only [lam, optimizerMultiplier]; exact div_nonneg this.1.le (by linarith [this.2])
  refine ⟨lifted_optimizer_loss hd hbase (concrete_stationarity T π) hlam ha hb.1.le hab hη hR.le hL hμ,
    ?_, ?_⟩
  · rw [lifted_diam hbase.w_nonneg ha hb.1.le hC.le hab hη hR.le]
    have e : η * (a * (Real.sqrt 2 * C)) + (1 - η) * b = α * D / 2 := by
      rw [← hshape]; simp only [η, a]; ring
    rw [e]; simp only [R]; field_simp
  · have e : (1:ℝ) / R = α := by simp only [R]; field_simp
    refine ⟨?_, fun β hβ => ?_⟩
    · have := lifted_curved hd hbase.w_nonneg ha hb.1.le hab hbase.normalization hη hR
      rw [e] at this
      exact this
    · have ha' : 0 < a := Real.sqrt_pos.2 (by nlinarith [hb.1, hb.2])
      exact lifted_not_curved hd hbase hC ha' hb.1 hab hη hR (by rw [e]; exact hβ)


end Lemmata.LinearOracleStronglyConvex.Proof
