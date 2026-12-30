module

public import Lemmata.MatmulRank23.Binary.Distinct
public import Lemmata.MatmulRank23.Binary.JetPencil

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type}

def inputs (b : PlaneRows F₂ I) (q : Axis → I → F₂) := Sum.elim (flat b) q

def five (g : Grid I) (e : I → F₂) (p : Option (Fin 2 × Fin 2)) : I → F₂ :=
  p.elim e (Function.uncurry g)

def lit [Fintype I] (q : Axis → I → F₂) := univ.filter (fun j => ∃ i, q i j ≠ 0)

/-- Data on the undeleted positions of a point cut, optimized by flips. -/
structure ArrayData {A : Type} [Fintype I] [DecidableEq I] (g : Grid I) (b : PlaneRows F₂ I)
    (n : A → I → F₂) (q : Axis → I → F₂) (u : ShortIndex → A) (e : I → F₂) (k : ℕ) :
    Prop extends Lifted g b n q u e where
  range : k = 1 ∨ k = 2
  dim : finrank F₂ (rows n) = 9
  extra : finrank F₂ (rows q) = k
  many : 3 + 2*k ≤ (lit q).card
  split : SplitBy g (baseCode g b n)
  first : Covers n
  second : Covers (inputs b q)
  small : ∀ s : Finset I, (∀ i ∈ s, ∀ j ∈ s, cell g i = cell g j ∧ e i = e j) → s.card ≤ 2
  diff : ∀ x ≠ 0, DistinctOn (inputs b q) (patch g x)
  diffN : ∀ x ≠ 0, DistinctOn n (patch g x)
  flags : ∀ i ∈ lit q, ∀ j ∈ lit q, point q i = point q j → (∀ l, n l i = n l j) → i = j

variable {A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
include h

omit [Fintype A] in
theorem ArrayData.length_eq : Fintype.card I = 14 + k := by
  rw [← h.length,h.dim,h.extra]

theorem ArrayData.lit_grid : lit q ⊆ gridSet g := by
  intro i hi
  by_contra hn
  obtain ⟨l,hl⟩ := (mem_filter.mp hi).2
  exact hl (h.zero_off hn (row_mem q l))

omit [Fintype A] in
theorem ArrayData.base : finrank F₂ (baseCode g b n) = 3 := by
  have := h.base_dim
  rw [h.dim] at this
  omega

omit [Fintype A] in
theorem ArrayData.covers : Covers (five g e) := by
  intro i
  by_cases hi : i ∈ gridSet g
  · obtain ⟨r,hr⟩ := Function.ne_iff.mp (mem_filter.mp hi).2
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hr
    exact ⟨some (r,j),hj⟩
  · exact ⟨none,(h.side i hi).trans_ne one_ne_zero⟩

end Lemmata.MatmulRank23.Binary.Code
