module

public import Lemmata.MatmulRank23.Binary.Words

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Finset

variable {V : Type} [AddCommGroup V] [Module F₂ V]

/-- Conditions on an even family in a block. F records the physical positions,
and t bounds the size of one extension of the physical space. -/
structure Packing (f : V →ₗ[F₂] Word) (F : Positions) (t : ℕ) : Prop where
  size : F.card ≤ 7
  limit : t ≤ 11
  weights : ∀ x, x ≠ 0 → wt (f x) = 6 ∨ wt (f x) = 8 ∨ 10 ≤ wt (f x)
  six : ∀ x, wt (f x) = 6 → supp (f x) ⊆ F
  eight : ∀ x, wt (f x) = 8 → (F ∪ supp (f x)).card ≤ t
  shared : ∀ x y, wt (f x) = 8 → wt (f y) = 8 →
    ∀ i ∈ supp (f x), i ∈ supp (f y) → i ∉ F →
      (supp (f x) ∪ supp (f y)).card ≤ t

namespace Packing

variable {f : V →ₗ[F₂] Word} {F : Positions} {t : ℕ} (h : Packing f F t)
include h

theorem unique_six {x y : V} (hx : wt (f x) = 6) (hy : wt (f y) = 6) : x = y := by
  by_contra he
  have hn : x + y ≠ 0 := by
    intro hz
    exact he (add_left_cancel (hz.trans (ZModModule.add_self x).symm) |>.symm)
  have hc := (card_le_card (union_subset (h.six x hx) (h.six y hy))).trans h.size
  have hu := union_weight (f x) (f y)
  rw [← map_add] at hu
  have hw := h.weights _ hn
  omega

theorem with_six {x y : V} (hx : wt (f x) = 6) (hy : wt (f y) = 8) :
    (supp (f x) ∪ supp (f y)).card = 11 ∧ 11 ≤ t := by
  have hn : x + y ≠ 0 := by
    intro hz
    have he : y = x := add_left_cancel (hz.trans (ZModModule.add_self x).symm)
    rw [he] at hy
    omega
  have hne : wt (f (x + y)) ≠ 6 := by
    intro h6
    have he : y = 0 := add_left_cancel ((h.unique_six h6 hx).trans (add_zero x).symm)
    simp [he] at hy
  have hu := union_weight (f x) (f y)
  rw [← map_add] at hu
  have hw := h.weights _ hn
  have hc := (card_le_card (union_subset_union (h.six x hx) (Subset.refl _))).trans (h.eight y hy)
  have := h.limit
  omega

theorem shared_six {x y : V} (hx : wt (f x) = 8) (hy : wt (f y) = 8)
    {i : Fin 22} (hix : i ∈ supp (f x)) (hiy : i ∈ supp (f y)) (hi : i ∉ F)
    (hne : x ≠ y) : wt (f (x + y)) = 6 := by
  have hn : x + y ≠ 0 := by
    intro hz
    exact hne (add_left_cancel (hz.trans (ZModModule.add_self x).symm) |>.symm)
  have hu := union_weight (f x) (f y)
  rw [← map_add] at hu
  have hw := h.weights _ hn
  have hc := (h.shared x y hx hy i hix hiy hi).trans h.limit
  omega

theorem few_eights [Module.Finite F₂ V] (s : Finset V)
    (hs : ∀ x ∈ s, wt (f x) = 8) (hn : ∀ x, wt (f x) ≠ 6) :
    s.card ≤ Module.finrank F₂ V := by
  apply private_bound f
  intro x hx
  have he : ¬ supp (f x) ⊆ F := by
    intro he
    have hu := (card_le_card he).trans h.size
    exact absurd (hs x hx) (by unfold wt; omega)
  obtain ⟨i, hi, ho⟩ := not_subset.mp he
  exact ⟨i, hi, fun y hy hj => by
    by_contra hne
    exact hn _ (h.shared_six (hs x hx) (hs y hy) hi hj ho hne)⟩

end Packing
end Lemmata.MatmulRank23.Binary
