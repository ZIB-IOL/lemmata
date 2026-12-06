module

public import Lemmata.MinimumSOSBasis.Coefficients

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open Finset Finsupp
open scoped BigOperators Matrix

noncomputable section
namespace Lemmata.MinimumSOSBasis
attribute [local instance] Classical.propDecidable
variable {n : ℕ}

/-- Clique partitions are the partition formulation of Cluster Deletion. -/
def IsCliquePartition (G : SimpleGraph (Fin n)) (C : Setoid (Fin n)) : Prop :=
  ∀ i j, i ≠ j → C.r i j → G.Adj i j

def crossing (G : SimpleGraph (Fin n)) (C : Setoid (Fin n)) : Finset (Pair n) :=
  by classical exact univ.filter (fun p => G.Adj p.val.1 p.val.2 ∧ ¬C.r p.val.1 p.val.2)

def ClusterDeletion (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ C, IsCliquePartition G C ∧ (crossing G C).card ≤ k

lemma mixed_comm (i j : Fin n) : mixed i j = mixed j i := by
  apply Subtype.ext; exact add_comm _ _

lemma feasible_pair_equation' {G : SimpleGraph (Fin n)} {Q : Gram n}
    (hQ : Feasible G Q) (i j : Fin n) (hij : i ≠ j) :
    2 * Q (square i) (square j) + Q (mixed i j) (mixed i j) =
      if G.Adj i j then 2 else 0 := by
  classical
  rcases lt_or_gt_of_ne hij with h | h
  · exact feasible_pair_equation hQ ⟨(i,j), h⟩
  · simpa only [← symmetric hQ.1 (square i) (square j), mixed_comm j i,
      G.adj_comm] using feasible_pair_equation hQ ⟨(j,i), h⟩

/-- PSD equality case, proved without choosing a Gram factorization. -/
theorem equal_columns_of_entry_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (a b : ι)
    (ha : Q a a = 1) (hb : Q b b = 1) (hab : Q a b = 1) :
    (fun t => Q t a) = (fun t => Q t b) := by
  have hba : Q b a = 1 := by
    have hs := congr_fun (congr_fun hQ.isHermitian.eq a) b
    simpa [hab] using hs
  let x : ι → ℝ := Pi.single a 1 - Pi.single b 1
  have hx : star x ⬝ᵥ (Q *ᵥ x) = 0 := by
    simp [x, Matrix.mulVec_sub, sub_dotProduct,
      ha, hb, hab, hba]
  have hz := hQ.dotProduct_mulVec_zero_iff.mp hx
  funext t
  have ht := congr_fun hz t
  simp [x, Matrix.mulVec_sub] at ht
  exact sub_eq_zero.mp ht

def columnPartition (Q : Gram n) : Setoid (Fin n) :=
  Setoid.ker (fun i => fun a => Q a (square i))

theorem columnPartition_isClique {G : SimpleGraph (Fin n)} {Q : Gram n}
    (hQ : Feasible G Q) : IsCliquePartition G (columnPartition Q) := by
  classical
  intro i j hij hc
  have hc' : (fun a => Q a (square i)) = (fun a => Q a (square j)) := hc
  have he := congr_fun hc' (square i)
  rw [feasible_square_diagonal hQ] at he
  have hp := feasible_pair_equation' hQ i j hij
  have hd : 0 ≤ Q (mixed i j) (mixed i j) := hQ.1.diag_nonneg
  by_contra hn
  rw [ite_eq_right hn, ← he] at hp
  linarith

theorem crossing_has_active_mixed {G : SimpleGraph (Fin n)} {Q : Gram n}
    (hQ : Feasible G Q) (p : Pair n) (hp : p ∈ crossing G (columnPartition Q)) :
    Q (mixed p.val.1 p.val.2) (mixed p.val.1 p.val.2) ≠ 0 := by
  classical
  obtain ⟨hedge, hcross⟩ := (mem_filter.mp hp).2
  intro hz
  have he := feasible_pair_equation hQ p
  rw [ite_eq_left hedge, hz] at he
  have hentry : Q (square p.val.1) (square p.val.2) = 1 := by linarith
  exact hcross (equal_columns_of_entry_one hQ.1 _ _
    (feasible_square_diagonal hQ _) (feasible_square_diagonal hQ _) hentry)

/-- Every real feasible Gram matrix gives a partition with no greater excess support. -/
theorem partition_lower_bound {G : SimpleGraph (Fin n)} {Q : Gram n}
    (hQ : Feasible G Q) :
    ∃ C, IsCliquePartition G C ∧ n + (crossing G C).card ≤ (diagonalSupport Q).card := by
  classical
  refine ⟨columnPartition Q, columnPartition_isClique hQ, ?_⟩
  let X := crossing G (columnPartition Q)
  let f : Fin n ⊕ {p // p ∈ X} → Basis n :=
    Sum.elim square (fun p => mixed p.val.val.1 p.val.val.2)
  have hf : Function.Injective f := by
    intro a b hab
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (square_injective hab)
      | inr p => exact (square_ne_mixed i p.val hab).elim
    | inr p =>
      cases b with
      | inl i => exact (square_ne_mixed i p.val hab.symm).elim
      | inr q => exact congrArg Sum.inr (Subtype.ext (mixed_injective hab))
  have hmem : ∀ a, f a ∈ diagonalSupport Q := by
    intro a
    cases a with
    | inl i => simp [f, diagonalSupport, feasible_square_diagonal hQ]
    | inr p =>
      exact mem_filter.mpr ⟨mem_univ _, crossing_has_active_mixed hQ p.val p.property⟩
  let g : Fin n ⊕ {p // p ∈ X} → {a // a ∈ diagonalSupport Q} :=
    fun a => ⟨f a, hmem a⟩
  have hg : Function.Injective g := fun a b h => hf (congrArg Subtype.val h)
  simpa [X] using Fintype.card_le_of_injective g hg

end Lemmata.MinimumSOSBasis
