module

public import Lemmata.MatmulRank23.Binary.AffineCount
public import Lemmata.MatmulRank23.Binary.ArrayData

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] {n : A → I → F₂}

omit [Fintype I] in
theorem narrow_constant {s : Finset I} (hn : Covers n) (hw : width (rows n) s ≤ 1)
    {i j : I} (hi : i ∈ s) (hj : j ∈ s) (l : A) : n l i = n l j := by
  have hc (z : s) : ∃ w ∈ puncture (rows n) s, w z ≠ 0 := by
    obtain ⟨l,hl⟩ := hn z
    exact ⟨_,⟨_,row_mem n l,rfl⟩,hl⟩
  exact constant_entry hw (hc ⟨i,hi⟩) (hc ⟨j,hj⟩) ⟨_,row_mem n l,rfl⟩

theorem width_orthogonal {C D : Code F₂ I} {s : Finset I}
    (ho : ∀ x ∈ C, ∀ y ∈ D, ∑ i ∈ s, y i * x i = 0) :
    width C s + width D s ≤ s.card := by
  have hh : puncture C s ≤ perp (puncture D s) := by
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_perp]
    rintro _ ⟨y,hy,rfl⟩
    rw [restricted_dot]
    exact ho x hx y hy
  exact (Nat.add_le_add_right (Submodule.finrank_mono hh) _).trans_eq
    ((perp_dim _).trans (Fintype.card_coe _))

theorem support_width {C D : Code F₂ I} {w : I → F₂} (hw : w ∈ perp (C * D)) :
    width C (support w) + width D (support w) ≤ (support w).card := by
  apply width_orthogonal
  intro x hx y hy
  have hh := mem_perp.mp hw _ (Submodule.mul_mem_mul hx hy)
  rw [support_dot] at hh
  simpa [mul_comm] using hh

theorem support_lit {q : Axis → I → F₂} {w : I → F₂} (hw : w ∈ rows q) :
    support w ⊆ lit q := by
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra! h
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hw
  exact mem_support.mp hi (by simp [Finset.sum_apply,h])

variable [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
include h


omit [Fintype A] in
theorem ArrayData.five_orth {w : I → F₂} (hw : w ∈ rows q) :
    w ∈ perp (rows (five g e) * rows n) := by
  rw [vanishes_rows]
  rintro (_|⟨r,i⟩) p
  · have hh := mem_perp.mp (h.orth w hw) _ (row_mem n p)
    simpa [dotProduct,five,mul_comm,mul_left_comm,mul_assoc] using hh
  · exact vanishes_rows.mp (h.le_relations hw) (r,i) p

end Lemmata.MatmulRank23.Binary.Code
