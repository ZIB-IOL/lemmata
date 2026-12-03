module

public import Lemmata.AlgebraicSymmetricEF.Proof.MatchingPolynomial
public import Lemmata.AlgebraicSymmetricEF.Proof.MatchingVectors
public import Lemmata.MatchingSymmetricSDP.Main

@[expose] public section

/-!
# The coefficients of the certificate for the matching polytope

Two perfect matchings of a set `U` in which the vertices of a small set `W` have the same
partners are conjugate by an even permutation that fixes `W` pointwise; this is the lemma on even
permutations of the entry `matching-symmetric-sdp`, applied to the vertices of `U`. The
coefficients of the certificate depend only on the number of crossing edges of a perfect
matching of `A ∪ B`. Sums of such coefficients over the perfect matchings with prescribed
partners are sums over the nodes, weighted with the numbers of matchings.
-/

namespace Lemmata.AlgebraicSymmetricEF.Proof

open Lemmata.ExtendedFormulations Equiv Polynomial

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Even permutations between perfect matchings of a set.** Two perfect matchings of `U` in
which every vertex of `W` has the same partner, where `2 |W| < |U|`, are conjugate by an even
permutation that fixes `W` pointwise. -/
theorem exists_even_perm_of_eqOn {U W : Finset V} {μ₁ μ₂ : V → V}
    (h₁ : IsPerfectMatchingOn U μ₁) (h₂ : IsPerfectMatchingOn U μ₂) (hW : 2 * W.card < U.card)
    (hagree : ∀ w ∈ W, μ₁ w = μ₂ w) :
    ∃ σ : Perm V, Perm.sign σ = 1 ∧ (∀ w ∈ W, σ w = w) ∧ conjMap σ μ₁ = μ₂ := by
  let ν₁ : {x // x ∈ U} → {x // x ∈ U} := fun x => ⟨μ₁ x, (h₁.2.1 x x.2).1⟩
  let ν₂ : {x // x ∈ U} → {x // x ∈ U} := fun x => ⟨μ₂ x, (h₂.2.1 x x.2).1⟩
  have hν₁ : IsPerfectMatching ν₁ :=
    ⟨fun x => Subtype.ext (h₁.1 x), fun x e => (h₁.2.1 x x.2).2 (congrArg Subtype.val e)⟩
  have hν₂ : IsPerfectMatching ν₂ :=
    ⟨fun x => Subtype.ext (h₂.1 x), fun x e => (h₂.2.1 x x.2).2 (congrArg Subtype.val e)⟩
  have hW' : 2 * (W.subtype (· ∈ U)).card < Fintype.card {x // x ∈ U} := by
    rw [Fintype.card_coe]
    have : (W.subtype (· ∈ U)).card ≤ W.card := by
      rw [Finset.card_subtype]
      exact Finset.card_filter_le _ _
    omega
  have hag : MatchingSymmetricSDP.AgreeOn (W.subtype (· ∈ U)) ν₁ ν₂ := fun v hv _ =>
    Subtype.ext (hagree v (Finset.mem_subtype.mp hv))
  obtain ⟨σ', hσ', hfix, hconj⟩ :=
    MatchingSymmetricSDP.even_permutation (W.subtype (· ∈ U)) ν₁ ν₂ hν₁ hν₂ hW' hag
  have hsymm : ∀ x : V, (Perm.ofSubtype σ').symm x = Perm.ofSubtype σ'⁻¹ x := fun x => by
    rw [← Perm.inv_def, ← map_inv]
  refine ⟨Perm.ofSubtype σ', ?_, fun w hw => ?_, ?_⟩
  · rw [Perm.sign_ofSubtype]
    exact Perm.mem_alternatingGroup.mp hσ'
  · by_cases hwU : w ∈ U
    · rw [Perm.ofSubtype_apply_of_mem σ' hwU, hfix ⟨w, hwU⟩ (Finset.mem_subtype.mpr hw)]
    · exact Perm.ofSubtype_apply_of_not_mem σ' hwU
  · funext x
    rw [conjMap_apply, hsymm]
    by_cases hx : x ∈ U
    · rw [Perm.ofSubtype_apply_of_mem σ'⁻¹ hx]
      have h3 : μ₁ (σ'⁻¹ ⟨x, hx⟩ : V) ∈ U := (h₁.2.1 _ (σ'⁻¹ ⟨x, hx⟩).2).1
      rw [Perm.ofSubtype_apply_of_mem σ' h3]
      exact congrArg Subtype.val (hconj ⟨x, hx⟩)
    · rw [Perm.ofSubtype_apply_of_not_mem σ'⁻¹ hx, h₁.2.2 x hx,
        Perm.ofSubtype_apply_of_not_mem σ' hx, h₂.2.2 x hx]

/-! ### Sums over the perfect matchings -/

/-- The perfect matchings of `A ∪ B` in which every vertex `w` of `W` has the partner `φ w`. -/
noncomputable def pmAll (A B W : Finset V) (φ : V → V) : Finset (V → V) := by
  classical
  exact Finset.univ.filter fun μ => IsPerfectMatchingOn (A ∪ B) μ ∧ ∀ w ∈ W, μ w = φ w

theorem mem_pmAll {A B W : Finset V} {φ : V → V} {μ : V → V} :
    μ ∈ pmAll A B W φ ↔ IsPerfectMatchingOn (A ∪ B) μ ∧ ∀ w ∈ W, μ w = φ w := by
  classical
  simp only [pmAll, Finset.mem_filter, Finset.mem_univ, true_and]

theorem pm_eq_filter (A B W : Finset V) (φ : V → V) (i : ℕ) :
    pm A B W φ i = (pmAll A B W φ).filter fun μ => crossing μ A = i := by
  ext μ
  rw [mem_pm, Finset.mem_filter, mem_pmAll]
  tauto

/-- The value of the coefficient at a perfect matching: the coefficient `a j` of the node
`2 j + 1` that is its number of crossing edges, and zero if this number is not a node. -/
noncomputable def cval (A : Finset V) {k : ℕ} (a : Fin (k + 1) → ℝ) (μ : V → V) : ℝ :=
  ∑ j : Fin (k + 1), if crossing μ A = 2 * (j : ℕ) + 1 then a j else 0

/-- **Sums over matchings as sums over nodes.** -/
theorem sum_cval (A B W : Finset V) (φ : V → V) {k : ℕ} (a : Fin (k + 1) → ℝ) (g : ℕ → ℝ) :
    ∑ μ ∈ pmAll A B W φ, cval A a μ * g (crossing μ A) =
      ∑ j : Fin (k + 1), a j * g (2 * (j : ℕ) + 1) *
        ((pm A B W φ (2 * (j : ℕ) + 1)).card : ℝ) := by
  have hterm : ∀ μ ∈ pmAll A B W φ, cval A a μ * g (crossing μ A) =
      ∑ j : Fin (k + 1),
        if crossing μ A = 2 * (j : ℕ) + 1 then a j * g (2 * (j : ℕ) + 1) else 0 := by
    intro μ _
    rw [cval, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : crossing μ A = 2 * (j : ℕ) + 1
    · rw [ite_eq_left h, ite_eq_left h, h]
    · rw [ite_eq_right h, ite_eq_right h, zero_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, pm_eq_filter, mul_comm]

end Lemmata.AlgebraicSymmetricEF.Proof
