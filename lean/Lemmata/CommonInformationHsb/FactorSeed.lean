module

public import Lemmata.CommonInformationHsb.Seeds
public import Lemmata.ExtendedFormulations.Main
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# The seed of a factorization

A nonnegative factorization of a matrix of positive total mass gives a product seed of the
normalized matrix: every factor is normalized to a product distribution and gets its share of the
mass as weight.
-/

namespace Lemmata.CommonInformationHsb

open scoped BigOperators
open Lemmata.ExtendedFormulations

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Normalize a nonnegative vector, with a uniform fallback for a zero vector. -/
noncomputable def normalizeVector (p : I → ℝ) (i : I) : ℝ :=
  if ∑ j, p j = 0 then (Fintype.card I : ℝ)⁻¹ else p i / ∑ j, p j

theorem normalizeVector_probability [Nonempty I] {p : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) : IsProbability (normalizeVector p) := by
  classical
  by_cases hs : ∑ i, p i = 0
  · simp [isProbability_def, normalizeVector, hs, Fintype.card_ne_zero]
  · have hpos : 0 < ∑ i, p i := lt_of_le_of_ne
      (Finset.sum_nonneg (fun i _ => hp i)) (Ne.symm hs)
    simpa [isProbability_def, normalizeVector, hs] using isProbability_div_sum hp hpos

theorem sum_mul_normalizeVector {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (i : I) :
    (∑ j, p j) * normalizeVector p i = p i := by
  classical
  by_cases hs : ∑ j, p j = 0
  · have hi : p i = 0 := le_antisymm (by
      simpa [hs] using Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)) (hp i)
    simp [normalizeVector, hs, hi]
  · simpa only [normalizeVector, ite_eq_right hs] using mul_div_cancel₀ (p i) hs

theorem factor_mass {M : I → J → ℝ} {k : ℕ} (F : NonnegativeFactorization M k) :
    ∑ z, (∑ i, F.left z i) * (∑ j, F.right z j) = matrixMass M := by
  calc
    _ = ∑ z, ∑ i, ∑ j, F.left z i * F.right z j := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
    _ = ∑ i, ∑ j, ∑ z, F.left z i * F.right z j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = matrixMass M := by simp only [matrixMass, F.reconstruct]

/-- The seed induced by an arbitrary nonnegative factorization; zero factors are retained. -/
noncomputable def factorSeed [Nonempty I] [Nonempty J] {M : I → J → ℝ} {k : ℕ}
    (F : NonnegativeFactorization M k) (hmass : 0 < matrixMass M) :
    ProductSeed (normalize M) k where
  weight z := (∑ i, F.left z i) * (∑ j, F.right z j) / matrixMass M
  left z := normalizeVector (F.left z)
  right z := normalizeVector (F.right z)
  weight_prob := ⟨fun z => div_nonneg (mul_nonneg
    (Finset.sum_nonneg (fun i _ => F.left_nonneg z i))
    (Finset.sum_nonneg (fun j _ => F.right_nonneg z j))) hmass.le,
    by rw [← Finset.sum_div, factor_mass F, div_self hmass.ne']⟩
  left_prob z := normalizeVector_probability (F.left_nonneg z)
  right_prob z := normalizeVector_probability (F.right_nonneg z)
  reconstruct i j := by
    simp only [normalize, F.reconstruct, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro z _
    have hl := sum_mul_normalizeVector (F.left_nonneg z) i
    have hr := sum_mul_normalizeVector (F.right_nonneg z) j
    rw [← hl, ← hr]
    ring

end Lemmata.CommonInformationHsb
