module

public import Lemmata.MatchingSymmetricSDP.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Symmetric functions on tours are juntas

The even permutations of the vertices act on the functions on tours. A function in a small
invariant set has a stabilizer of small index, which by the theorem on subgroups of small index
contains all even permutations that fix a small set `W` of vertices pointwise. Two tours of the
same parity in which the vertices of `W` have the same positions differ by such a permutation
(Proposition 4.2 of the paper).
-/

namespace Lemmata.MatchingSymmetricSDP.Tour

open Equiv MulAction

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- **Proposition 4.2.** Every function of an invariant set of fewer than `C(N, k)` functions on
the tours of `N ≥ 10` vertices, where `4k ≤ N`, depends only on the positions of fewer than `k`
vertices and on the parity of the tour. -/
theorem isTourJunta_of_invariant (k : ℕ) (H : Set ((V ≃ Fin n) → ℝ))
    (hn : 10 ≤ Fintype.card V) (hk : 4 * k ≤ Fintype.card V) (hfin : H.Finite)
    (hcard : H.ncard < (Fintype.card V).choose k)
    (hinv : ∀ g : alternatingGroup V, ∀ h ∈ H, (fun σ => h ((g : Perm V).trans σ)) ∈ H) :
    ∀ h ∈ H, IsTourJunta k h := by
  intro h hh
  let _ : MulAction (alternatingGroup V) ((V ≃ Fin n) → ℝ) :=
    { smul := fun g f σ => f ((g : Perm V).trans σ)
      one_smul := fun f => rfl
      mul_smul := fun g g' f => rfl }
  have hsmul : ∀ (g : alternatingGroup V) (f : (V ≃ Fin n) → ℝ) (σ : V ≃ Fin n),
      (g • f) σ = f ((g : Perm V).trans σ) := fun _ _ _ => rfl
  set S := stabilizer (alternatingGroup V) h with hS
  have hidx : S.index < (Fintype.card V).choose k := by
    have h1 : S.index = (orbit (alternatingGroup V) h).ncard := index_stabilizer _ h
    have h2 : orbit (alternatingGroup V) h ⊆ H := by
      rintro _ ⟨g, rfl⟩
      exact hinv g h hh
    rw [h1]
    exact (Set.ncard_le_ncard h2 hfin).trans_lt hcard
  obtain ⟨W, hW, -, hmem⟩ := SmallIndex.small_index_alternating S k hn hk hidx
  refine ⟨W, hW, fun σ₁ σ₂ hagree hsign => ?_⟩
  have hg : (⟨σ₁.trans σ₂.symm, Perm.mem_alternatingGroup.mpr hsign⟩ : alternatingGroup V) ∈ S :=
    hmem _ fun x hx => by
      change σ₂.symm (σ₁ x) = x
      rw [hagree x hx, Equiv.symm_apply_apply]
  have h3 := congrFun (mem_stabilizer_iff.mp hg) σ₂
  rw [hsmul] at h3
  have e : (σ₁.trans σ₂.symm).trans σ₂ = σ₁ := by
    ext v
    simp
  rw [← h3]
  exact congrArg h e.symm

end Lemmata.MatchingSymmetricSDP.Tour
