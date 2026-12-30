module

public import Lemmata.MatmulRank23.Binary.BinarySection
public import Lemmata.MatmulRank23.Binary.Separation

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module

variable {I A : Type} [Fintype I] [Fintype A]

theorem descend {q : A → I → F₂} {x : I → F₂}
    (hx : extend x ∈ rows (extend ∘ q)) : x ∈ rows q := by
  let f : Option A → I → F₂ := fun i => i.elim x q
  have he : rows q ≤ rows f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact row_mem f (some i)
  have hl : rows (extend ∘ f) ≤ rows (extend ∘ q) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    cases i with
    | none => exact hx
    | some i => exact row_mem (extend ∘ q) i
  have hh := Submodule.finrank_mono hl
  rw [extend_dim,extend_dim] at hh
  exact (Submodule.eq_of_le_of_finrank_le he hh).ge (row_mem f none)

namespace Binary

variable {a b : PlaneRows F₂ I} {n : Axis × Axis → I → F₂} {q : A → I → F₂}
    (h : Binary a b n q) (he : Fintype.card I = 15 + finrank F₂ (rows q))

include h he

theorem stable (r : Fin 2) (i : Axis) {x : I → F₂} (hx : x ∈ rows q) :
    a r i * x ∈ rows q := by
  obtain ⟨t,ht⟩ := exists_parameter
  have hd : Fintype.card I = 15 + finrank Ext (rows (extend ∘ q)) := by
    rw [extend_dim, he]
  have hl : extend x ∈ rows (extend ∘ q) := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      exact row_mem (extend ∘ q) j
    | zero => rw [show extend (0 : I → F₂) = 0 by ext; simp [extend]]; exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      have hh : extend (x+y) = extend x + extend y := by ext; simp [extend]
      rw [hh]
      exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      have hh : extend (r • x) = algebraMap F₂ Ext r • extend x := by ext; simp [extend]
      rw [hh]
      exact Submodule.smul_mem _ _ hx
  apply descend
  have hh : extend (a r i * x) = (extend ∘ a r) i * extend x := by ext; simp [extend]
  rw [hh]
  exact h.full.stable h.seen_ext hd ht r i hl

end Binary
end Lemmata.MatmulRank23.Binary.Code
