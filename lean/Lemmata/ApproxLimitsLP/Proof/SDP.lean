module

public import Lemmata.ApproxLimitsLP.Proof.Clique

@[expose] public section

/-!
# Polyhedral approximations of a spectrahedron

Between the correlation polytope and its relaxation lies a set with a semidefinite extension of
size `n + 1`. Its neighbourhoods in the entrywise `ℓ₁`-norm lie in the dilates of the relaxation,
so every polyhedron that approximates it well has exponential extension complexity.
-/

namespace Lemmata.ApproxLimitsLP

open Lemmata.ExtendedFormulations
open scoped Pointwise

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
/-- The left side of an inequality of the relaxation, with coefficients `1` on the diagonal and
`-1` off the diagonal. -/
theorem corForm_eq (a : Finset α) (y : Matrix α α ℝ) :
    2 * ∑ i ∈ a, y i i - ∑ i ∈ a, ∑ j ∈ a, y i j =
      ∑ i ∈ a, ∑ j ∈ a, (if i = j then (1 : ℝ) else -1) * y i j := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.add_sum_erase a _ hi,
    ← Finset.add_sum_erase a (fun j => (if i = j then (1 : ℝ) else -1) * y i j) hi]
  have e : ∑ j ∈ a.erase i, (if i = j then (1 : ℝ) else -1) * y i j =
      -∑ j ∈ a.erase i, y i j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [(Finset.ne_of_mem_erase hj).symm, ↓reduceIte]
    ring
  rw [e]
  simp only [↓reduceIte, one_mul]
  ring

/-- The `ℓ₁`-neighbourhood of radius `ρ - 1` of a subset of the relaxation lies in the dilate by
`ρ` of the relaxation. -/
theorem l1Neighbourhood_subset {S : Set (Matrix α α ℝ)} (hS : S ⊆ corRelaxation α) {ρ : ℝ}
    (hρ : 1 ≤ ρ) : l1Neighbourhood S (ρ - 1) ⊆ ρ • corRelaxation α := by
  rw [smul_corRelaxation_eq (by linarith)]
  rintro x ⟨x₀, hx₀, hdist⟩ a
  rw [corSlackDilate_apply, sub_nonneg]
  have h0 : 2 * ∑ i ∈ a, x₀ i i - ∑ i ∈ a, ∑ j ∈ a, x₀ i j ≤ 1 := hS hx₀ a
  rw [corForm_eq] at h0 ⊢
  have hterm : ∀ i j, (if i = j then (1 : ℝ) else -1) * x i j ≤
      (if i = j then (1 : ℝ) else -1) * x₀ i j + |x i j - x₀ i j| := by
    intro i j
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, one_mul]
      linarith [le_abs_self (x j j - x₀ j j)]
    · simp only [hij, ↓reduceIte]
      linarith [neg_le_abs (x i j - x₀ i j)]
  have h1 : ∑ i ∈ a, ∑ j ∈ a, (if i = j then (1 : ℝ) else -1) * x i j ≤
      ∑ i ∈ a, ∑ j ∈ a, (if i = j then (1 : ℝ) else -1) * x₀ i j +
        ∑ i ∈ a, ∑ j ∈ a, |x i j - x₀ i j| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hterm i j
  have h2 : ∑ i ∈ a, ∑ j ∈ a, |x i j - x₀ i j| ≤ ∑ i, ∑ j, |x i j - x₀ i j| :=
    (Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ a) fun j _ _ => abs_nonneg _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ a)
        fun i _ _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
  linarith

namespace Proof

/-- **A spectrahedron between the correlation polytope and its relaxation.** There is a set
between the correlation polytope of an `n`-element set and its relaxation with a semidefinite
extension of size `n + 1`. -/
theorem exists_spectrahedron :
    ∃ S : Set (Matrix α α ℝ), corPolytope α ⊆ S ∧ S ⊆ corRelaxation α ∧
      xcPSD S ≤ Fintype.card α + 1 := by
  have h := ExtendedFormulations.Proof.xcPSDPair_cor (α := α)
  by_contra hno
  push Not at hno
  have h1 : ((Fintype.card α + 1 : ℕ) : ℕ∞) + 1 ≤
      xcPSDPair (corPolytope α) (corRelaxation α) :=
    le_iInf₂ fun K hK => Order.add_one_le_of_lt (by
      have := hno K hK.1 hK.2
      exact_mod_cast this)
  have h2 := h1.trans h
  have h3 : Fintype.card α + 1 + 1 ≤ Fintype.card α + 1 := by exact_mod_cast h2
  omega

/-- **Polyhedral approximations of a spectrahedron.** There is a set `S` between the correlation
polytope and its relaxation, with a semidefinite extension of size `n + 1`, such that for every
`ρ ≥ 1` every polyhedron `K` with `S ⊆ K ⊆ S^{ρ - 1}` has extension complexity at least
`2 ^ (n / (8 ρ)) - 1`. -/
theorem sdp_inapprox :
    ∃ S : Set (Matrix α α ℝ), corPolytope α ⊆ S ∧ S ⊆ corRelaxation α ∧
      xcPSD S ≤ Fintype.card α + 1 ∧
      ∀ ρ : ℝ, 1 ≤ ρ → ∀ K : Set (Matrix α α ℝ), S ⊆ K → K ⊆ l1Neighbourhood S (ρ - 1) →
        ∀ r : ℕ, xc K ≤ r → (2 : ℝ) ^ ((Fintype.card α : ℝ) / (8 * ρ)) ≤ r + 1 := by
  obtain ⟨S, h1, h2, h3⟩ := exists_spectrahedron (α := α)
  refine ⟨S, h1, h2, h3, fun ρ hρ K hSK hK r hr => ?_⟩
  exact xcPair_cor_dilate ρ hρ r
    ((xcPair_le_xc (h1.trans hSK) (hK.trans (l1Neighbourhood_subset h2 hρ))).trans hr)

end Proof

end Lemmata.ApproxLimitsLP
