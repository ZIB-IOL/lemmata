module

public import Lemmata.CommonInfoUDISJ.Proof.Removal

@[expose] public section

/-!
# Approximations of the correlation polytope with fewer vertices and inequalities

Let `ℬ` be a family of sets, standing for vertices of the correlation polytope, and `𝒜` a family
of sets, standing for inequalities of its relaxation. The slack matrix of the vertices of `ℬ` in
the dilate by `ρ` of the relaxation by the inequalities of `𝒜` is the submatrix of shifted unique
disjointness with the rows `𝒜` and the columns `ℬ`. So every polyhedron between the two sets has
at least `p · 2 ^ (n / (8 ρ)) - 1` inequalities in every extension, where `p` is the mass of the
two families (Corollaries 5.11 to 5.13 of the paper).
-/

namespace Lemmata.CommonInfoUDISJ

open Real Lemmata.ExtendedFormulations
open scoped Pointwise

variable {α : Type*} [DecidableEq α]

/-- The dilate of the relaxation by a family is the set where the shifted slacks of the family
are nonnegative. -/
theorem smul_corRelaxationOn_eq {ρ : ℝ} (hρ : 0 < ρ) (𝒜 : Finset (Finset α)) :
    ρ • corRelaxationOn 𝒜 = {x | ∀ a : 𝒜, 0 ≤ corSlackDilate ρ a.1 x} := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hρ.ne']
  simp only [corRelaxationOn, Set.mem_ofPred_eq, corSlackDilate_apply, sub_nonneg,
    Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, Subtype.forall]
  refine forall_congr' fun a => forall_congr' fun _ => ?_
  rw [show 2 * (ρ⁻¹ * ∑ i ∈ a, x i i) - ρ⁻¹ * ∑ i ∈ a, ∑ j ∈ a, x i j =
    ρ⁻¹ * (2 * ∑ i ∈ a, x i i - ∑ i ∈ a, ∑ j ∈ a, x i j) by ring, inv_mul_le_iff₀ hρ, mul_one]

/-- For the family of all sets the two sets are the correlation polytope and its relaxation. -/
theorem corOn_univ_aux [Fintype α] :
    corPolytopeOn (Finset.univ : Finset (Finset α)) = corPolytope α ∧
      corRelaxationOn (Finset.univ : Finset (Finset α)) = corRelaxation α := by
  constructor
  · rw [corPolytopeOn, corPolytope, Finset.coe_univ, Set.image_univ]
  · ext x
    simp [corRelaxationOn, corRelaxation]

theorem corPolytopeOn_eq (ℬ : Finset (Finset α)) :
    corPolytopeOn ℬ = convexHull ℝ (Set.range fun b : ℬ => corPoint b.1) := by
  rw [corPolytopeOn, Set.image_eq_range]
  rfl

variable [Fintype α]

/-- The extension complexity of the pair of two families is the LP rank of the submatrix of
shifted unique disjointness. -/
theorem xcPair_corOn_eq {ρ : ℝ} (hρ : 0 < ρ) (𝒜 ℬ : Finset (Finset α)) :
    xcPair (corPolytopeOn ℬ) (ρ • corRelaxationOn 𝒜) =
      lpRank (fun (a : 𝒜) (b : ℬ) => udisjMatrix α a.1 b.1 + (ρ - 1) : Matrix 𝒜 ℬ ℝ) := by
  rw [smul_corRelaxationOn_eq hρ, corPolytopeOn_eq, Proof.sandwich]
  congr 1
  ext a b
  change corSlackDilate ρ a.1 (corPoint b.1) = _
  simp only [corSlackDilate, AffineMap.coe_add, Pi.add_apply, corSlack_corPoint,
    AffineMap.const_apply]

namespace Proof

/-- **Between the correlation polytope of a family and the dilate of the relaxation by a
family.** For `ρ ≥ 1` the extension complexity of the pair is at least
`p · 2 ^ (n / (8 ρ)) - 1`, where `p` is the mass of the two families. -/
theorem xcPair_cor_families (𝒜 ℬ : Finset (Finset α)) (ρ : ℝ) (hρ : 1 ≤ ρ) (r : ℕ)
    (h : xcPair (corPolytopeOn ℬ) (ρ • corRelaxationOn 𝒜) ≤ r) :
    udisjMass 𝒜 ℬ * 2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) ≤ r + 1 := by
  have hρ0 : 0 < ρ := by linarith
  rw [xcPair_corOn_eq hρ0] at h
  have h2 : nonnegRank (fun (a : 𝒜) (b : ℬ) => udisjMatrix α a.1 b.1 + (ρ - 1) :
      Matrix 𝒜 ℬ ℝ) ≤ ((r + 1 : ℕ) : ℕ∞) :=
    ((lpRank_bounds _).2).trans (by
      push_cast
      exact add_le_add_left h 1)
  have h3 := nonnegRank_submatrix 𝒜 ℬ _ ρ hρ
    (fun a b => add_nonneg (udisjMatrix_nonneg a.1 b.1) (by linarith))
    (fun a b hab => by rw [udisjMatrix_of_disjoint hab]; ring)
    (fun a b hab => by
      unfold udisjMatrix
      rw [hab]
      simp)
    (r + 1) h2
  exact_mod_cast h3

/-- The same, as a statement on the natural numbers below the bound. -/
theorem xc_cor_families (𝒜 ℬ : Finset (Finset α)) (ρ : ℝ) (hρ : 1 ≤ ρ) (k : ℕ)
    (hk : (k : ℝ) + 1 < udisjMass 𝒜 ℬ * 2 ^ ((Fintype.card α : ℝ) / (8 * ρ))) :
    (k : ℕ∞) < xcPair (corPolytopeOn ℬ) (ρ • corRelaxationOn 𝒜) :=
  natCast_lt_of_forall_le
    (fun r hr => sub_le_iff_le_add.mpr (xcPair_cor_families 𝒜 ℬ ρ hρ r hr)) k
    (lt_sub_iff_add_lt.mpr hk)

/-- A lower bound on the mass gives a lower bound on the extension complexity of the pair. -/
theorem xc_cor_families_of_le (𝒜 ℬ : Finset (Finset α)) (ρ : ℝ) (hρ : 1 ≤ ρ) {m : ℝ}
    (hm : m ≤ udisjMass 𝒜 ℬ) (k : ℕ)
    (hk : (k : ℝ) + 1 < m * 2 ^ ((Fintype.card α : ℝ) / (8 * ρ))) :
    (k : ℕ∞) < xcPair (corPolytopeOn ℬ) (ρ • corRelaxationOn 𝒜) :=
  xc_cor_families 𝒜 ℬ ρ hρ k
    (hk.trans_le (mul_le_mul_of_nonneg_right hm (rpow_nonneg zero_le_two _)))

end Proof

end Lemmata.CommonInfoUDISJ
