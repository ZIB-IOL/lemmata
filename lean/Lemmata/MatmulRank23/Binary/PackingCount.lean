module

public import Lemmata.MatmulRank23.Binary.Eights

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Finset

variable {V : Type} [AddCommGroup V] [Module F₂ V]
    {f : V →ₗ[F₂] Word} {F : Positions} {t : ℕ}

def level (f : V →ₗ[F₂] Word) (u : Finset V) (w : ℕ) :=
  u.filter fun x => wt (f x) = w

@[simp] theorem mem_level {x : V} {u : Finset V} {w : ℕ} :
    x ∈ level f u w ↔ x ∈ u ∧ wt (f x) = w := mem_filter

namespace Packing

variable (h : Packing f F t)
include h

theorem six_count (u : Finset V) : (level f u 6).card ≤ 1 :=
  card_le_one.mpr fun _ hx _ hy => h.unique_six (mem_level.mp hx).2 (mem_level.mp hy).2

theorem deficit (u : Finset V) (hu : 0 ∈ u) :
    10 * u.card ≤ (∑ x ∈ u, wt (f x)) + 10 +
      4 * (level f u 6).card + 2 * (level f u 8).card := by
  classical
  have hb (x : V) (_ : x ∈ u) : 10 ≤ wt (f x) + (if x = 0 then 10 else 0) +
      (if wt (f x) = 6 then 4 else 0) + (if wt (f x) = 8 then 2 else 0) := by
    by_cases hz : x = 0
    · simp [hz]
    have := h.weights x hz
    split_ifs <;> omega
  have hh := sum_le_sum hb
  simp only [sum_add_distrib, sum_ite_eq', ite_eq_left hu, ← sum_filter, sum_const, smul_eq_mul] at hh
  simpa [level, Nat.mul_comm] using hh

/-- Among eights agreeing at one position of the six, the portions outside
F are disjoint. Each uses at least four positions there. -/
theorem exterior_count {z : V} (hz : wt (f z) = 6)
    (s : Positions) (hs : ∀ x, supp (f x) ⊆ s)
    (u : Finset V) (hu : ∀ x ∈ u, wt (f x) = 8)
    {i : Fin 22} (hi : i ∈ supp (f z)) (he : ∀ x ∈ u, ∀ y ∈ u, f x i = f y i) :
    (11 - (F ∩ s).card) * u.card + (F ∩ s).card ≤ s.card := by
  classical
  let g := fun x => supp (f x) \ F
  have hd : (↑u : Set V).PairwiseDisjoint g := by
    intro x hx y hy hne
    apply disjoint_left.mpr
    intro j hj hk
    obtain ⟨jx, jo⟩ := mem_sdiff.mp hj
    have h6 := h.shared_six (hu x hx) (hu y hy) jx (mem_sdiff.mp hk).1 jo hne
    have hz' := h.unique_six hz h6
    apply mem_supp.mp hi
    rw [hz', map_add, Pi.add_apply, he x hx y hy, ZModModule.add_self]
  have hb (x : V) (hx : x ∈ u) : 11 - (F ∩ s).card ≤ (g x).card := by
    have hh : supp (f z) ∪ supp (f x) ⊆ g x ∪ (F ∩ s) := by
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · exact mem_union_right _ (mem_inter.mpr ⟨h.six z hz hj, hs z hj⟩)
      by_cases hjf : j ∈ F
      · exact mem_union_right _ (mem_inter.mpr ⟨hjf, hs x hj⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨hj, hjf⟩)
    have hl := (card_le_card hh).trans (card_union_le _ _)
    rw [(h.with_six hz (hu x hx)).1] at hl
    omega
  have hext : u.biUnion g ⊆ s \ (F ∩ s) := by
    intro j hj
    obtain ⟨x, _, hj⟩ := mem_biUnion.mp hj
    obtain ⟨hj, ho⟩ := mem_sdiff.mp hj
    exact mem_sdiff.mpr ⟨hs x hj, fun hi => ho (mem_inter.mp hi).1⟩
  have hl := sum_le_sum hb
  rw [← card_biUnion hd, sum_const, smul_eq_mul, Nat.mul_comm] at hl
  have hh := hl.trans (card_le_card hext)
  rw [card_sdiff_of_subset inter_subset_right] at hh
  have := card_le_card (inter_subset_right (s₁ := F) (s₂ := s))
  omega

end Packing
end Lemmata.MatmulRank23.Binary
