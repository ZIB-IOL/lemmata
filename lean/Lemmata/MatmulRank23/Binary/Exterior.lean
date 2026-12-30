module

public import Lemmata.MatmulRank23.Binary.OnlyGroup

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q z : Axis → I → F₂} {o : Finset I}

structure Exterior (q : Axis → I → F₂) (o : Finset I) : Prop where
  cover : Covers (onSet q o)
  off : ∀ j ∉ o, ∀ i, q i j = 0

namespace Exterior

variable (e : Exterior q o) (h : Slice a b n q) (hp : Pivot z q n)

include e h

omit [DecidableEq I] in
theorem orthogonal :
    rows (onSet q o) * puncture (plane a) o ≤ perp (rows (onSet n o)) := by
  apply mul_rows_le
  rintro i _ ⟨x,hx,rfl⟩
  rw [rows_onSet]
  rintro _ ⟨y,hy,rfl⟩
  change restrict F₂ o y ⬝ᵥ (restrict F₂ o (q i) * restrict F₂ o x) = 0
  rw [dotProduct_comm,restricted_triple (fun j hj => e.off j hj i),mul_comm,dotProduct_comm]
  exact h.orthogonal (Submodule.mul_mem_mul hx (row_mem q i)) y hy

include hp

omit [DecidableEq I] in
theorem cost :
    width (plane a) o + 9 ≤ finrank F₂ (rows (onSet q o) * puncture (plane a) o) + 9 ∧
    finrank F₂ (rows (onSet q o) * puncture (plane a) o) + 9 ≤ o.card := by
  have hh := perp_dim (rows (onSet n o))
  rw [(hp.restrict_to e.off).dim,Fintype.card_coe] at hh
  exact ⟨Nat.add_le_add_right (e.cover.product _) _,
    (Nat.add_le_add_right (Submodule.finrank_mono (e.orthogonal h)) _).trans_eq hh⟩

omit [DecidableEq I] in
theorem tight (he : o.card ≤ width (plane a) o + 9) :
    Stable (onSet q o) (puncture (plane a) o) ∧
    puncture (plane a) o = perp (rows (onSet n o)) ∧ Stable (onSet q o) (rows (onSet n o)) := by
  have hh := (e.cost h hp).2.trans he
  have hd := Nat.le_of_add_le_add_right hh
  have hst : Stable (onSet q o) (puncture (plane a) o) := fun i _ hx => e.cover.split hd i hx
  have eq : puncture (plane a) o = perp (rows (onSet n o)) := by
    have hl := e.orthogonal h
    rw [e.cover.equal hd] at hl
    apply Submodule.eq_of_le_of_finrank_le hl
    have hu := perp_dim (rows (onSet n o))
    rw [(hp.restrict_to e.off).dim,Fintype.card_coe] at hu
    unfold width at he
    omega
  refine ⟨hst,eq,?_⟩
  rw [eq] at hst
  simpa only [perp_perp] using hst.perp_stable

end Exterior
end Lemmata.MatmulRank23.Binary.Code
