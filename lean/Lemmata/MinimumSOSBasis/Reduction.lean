module

public import Lemmata.MinimumSOSBasis.Construction
public import Lemmata.MinimumSOSBasis.ClusterDeletion
public import Mathlib.Algebra.Ring.SumsOfSquares

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open Finset Finsupp
open scoped BigOperators Matrix

noncomputable section
namespace Lemmata.MinimumSOSBasis
attribute [local instance] Classical.propDecidable
variable {n : ℕ}

def SparseGramDecision (G : SimpleGraph (Fin n)) (t : ℕ) : Prop :=
  ∃ Q : Gram n, Feasible G Q ∧ (diagonalSupport Q).card ≤ t

/-- The many-one reduction's exact mathematical correctness statement. -/
theorem reduction_correct (G : SimpleGraph (Fin n)) (k : ℕ) :
    ClusterDeletion G k ↔ SparseGramDecision G (n + k) := by
  constructor
  · rintro ⟨C, hC, hk⟩
    obtain ⟨hQ, hs⟩ := partition_gram hC
    exact ⟨partitionGram G C, hQ, by omega⟩
  · rintro ⟨Q, hQ, hk⟩
    obtain ⟨C, hC, hs⟩ := partition_lower_bound hQ
    exact ⟨C, hC, by omega⟩

theorem edge_deletion_reduction_correct (G : SimpleGraph (Fin n)) (k : ℕ) :
    EdgeClusterDeletion G k ↔ SparseGramDecision G (n + k) := by
  rw [← clusterDeletion_iff_edgeDeletion]
  exact reduction_correct G k

theorem singleton_isClique (G : SimpleGraph (Fin n)) : IsCliquePartition G ⊥ := by
  intro i j hij hc
  exact (hij hc).elim

theorem cluster_exists (G : SimpleGraph (Fin n)) : ∃ k, ClusterDeletion G k :=
  ⟨(crossing G ⊥).card, ⊥, singleton_isClique G, le_rfl⟩

theorem gram_exists (G : SimpleGraph (Fin n)) : ∃ t, SparseGramDecision G t := by
  obtain ⟨k, hk⟩ := cluster_exists G
  exact ⟨n+k, (reduction_correct G k).mp hk⟩

def clusterOptimum (G : SimpleGraph (Fin n)) : ℕ := Nat.find (cluster_exists G)
def gramOptimum (G : SimpleGraph (Fin n)) : ℕ := Nat.find (gram_exists G)

/-- `γ₂(p_G) = n + cd(G)`, with minima defined over the actual feasible sets. -/
theorem optimum_identity (G : SimpleGraph (Fin n)) :
    gramOptimum G = n + clusterOptimum G := by
  apply le_antisymm
  · apply Nat.find_min' (gram_exists G)
    exact (reduction_correct G _).mp (Nat.find_spec (cluster_exists G))
  · obtain ⟨Q, hQ, hsize⟩ := Nat.find_spec (gram_exists G)
    obtain ⟨C, hC, hc⟩ := partition_lower_bound hQ
    have hmin : clusterOptimum G ≤ (crossing G C).card :=
      Nat.find_min' (cluster_exists G) ⟨C, hC, le_rfl⟩
    change (diagonalSupport Q).card ≤ gramOptimum G at hsize
    omega

/-- The optimum is attained, rather than merely an infimum over real matrices. -/
theorem optimum_attained (G : SimpleGraph (Fin n)) :
    ∃ Q, Feasible G Q ∧ (diagonalSupport Q).card = n + clusterOptimum G := by
  obtain ⟨C, hC, hc⟩ := Nat.find_spec (cluster_exists G)
  change (crossing G C).card ≤ clusterOptimum G at hc
  obtain ⟨hQ, hs⟩ := partition_gram hC
  have hmin : clusterOptimum G ≤ (crossing G C).card :=
    Nat.find_min' (cluster_exists G) ⟨C, hC, le_rfl⟩
  exact ⟨partitionGram G C, hQ, by omega⟩

/-- The promised explicit SOS uses only monomials with coefficient one. -/
theorem graphPolynomial_sos_formula (G : SimpleGraph (Fin n)) :
    graphPolynomial G =
      (∑ i, (MvPolynomial.monomial (Finsupp.single i 2) (1 : ℝ)) ^ 2) +
      ∑ (p : Pair n), if G.Adj p.val.1 p.val.2 then
        (MvPolynomial.monomial (Finsupp.single p.val.1 1 + Finsupp.single p.val.2 1) (1 : ℝ)) ^ 2 +
        (MvPolynomial.monomial (Finsupp.single p.val.1 1 + Finsupp.single p.val.2 1) (1 : ℝ)) ^ 2
      else 0 := by
  unfold graphPolynomial
  congr 1
  · apply sum_congr rfl; intro i _
    simp [pow_two, ← Finsupp.single_add]
  · apply sum_congr rfl; intro p _
    by_cases hp : G.Adj p.val.1 p.val.2
    · norm_num [hp, pow_two, add_add_add_comm, ← Finsupp.single_add, ← map_add]
    · simp [hp]

theorem graphPolynomial_isSumSq (G : SimpleGraph (Fin n)) : IsSumSq (graphPolynomial G) := by
  rw [graphPolynomial_sos_formula]
  apply IsSumSq.add
  · exact IsSumSq.sum_sq _ _
  · apply IsSumSq.sum
    intro p _
    split_ifs
    · simpa only [pow_two] using (IsSumSq.mul_self _).add (IsSumSq.mul_self _)
    · exact IsSumSq.zero

theorem pair_count_bound (n : ℕ) : Fintype.card (Pair n) ≤ n * n := by
  have h := Fintype.card_le_of_injective (fun p : Pair n => p.val) Subtype.val_injective
  simpa using h

theorem graphPolynomial_support_card (G : SimpleGraph (Fin n)) :
    (graphPolynomial G).support.card ≤ n + n * n := by
  classical
  let S : Finset (Exponent n) :=
    univ.image (fun i : Fin n => Finsupp.single i 4) ∪
    univ.image (fun p : Pair n => Finsupp.single p.val.1 2 + Finsupp.single p.val.2 2)
  have hsub : (graphPolynomial G).support ⊆ S := by
    intro d hd
    by_contra hn
    have h₁ : ∀ i : Fin n, Finsupp.single i 4 ≠ d := by
      intro i hi
      exact hn (mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, hi⟩))
    have h₂ : ∀ p : Pair n, Finsupp.single p.val.1 2 + Finsupp.single p.val.2 2 ≠ d := by
      intro p hp
      exact hn (mem_union_right _ (mem_image.mpr ⟨p, mem_univ _, hp⟩))
    have hc : coefficient d (graphPolynomial G) = 0 := by
      simp [coefficient, graphPolynomial, h₁, h₂]
    exact (MvPolynomial.mem_support_iff.mp hd) hc
  apply (card_le_card hsub).trans
  apply (card_union_le _ _).trans
  have h₁ := card_image_le (s := (univ : Finset (Fin n))) (f := fun i => Finsupp.single i 4)
  have h₂ := card_image_le (s := (univ : Finset (Pair n)))
    (f := fun p => Finsupp.single p.val.1 2 + Finsupp.single p.val.2 2)
  have hp := pair_count_bound n
  simp only [card_univ, Fintype.card_fin] at h₁ h₂
  omega

end Lemmata.MinimumSOSBasis
