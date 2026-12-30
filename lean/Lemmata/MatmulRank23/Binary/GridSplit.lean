module

public import Lemmata.MatmulRank23.Binary.TurnBand

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A B : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : B → I → F₂} {u : ShortIndex → A}
    {t : Ext} (h : Square g b n q u) (hg : NonzeroGrid g) (ht : Regular t)
    (hr : GridRigid g b n q t) {w : I → F₂} (hw : w ∈ baseCode g b n)

include h hg ht hr hw

theorem GridRigid.pieces (k : Kind) : piece g w k ∈ baseCode g b n := by
  have hh := recover_binary ht (GridRigid.change h hg ht hr hw)
  have hu := GridRigid.units h hg ht hr hw
  have h2 : piece g w .both ∈ rows n := by
    simpa using Submodule.sub_mem _ hh.2 hh.1
  have h1 : piece g w .first ∈ rows n := by
    have he : piece g w .first = w - piece g w .unit - (piece g w .second + piece g w .both) := by
      funext j
      cases hk : kind (cell g j) <;> simp [piece,mask,band,hk]
    rw [he]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ hw.1 hu.1) hh.2
  by_cases hk : k = .unit
  · subst k; exact hu
  have hc : piece g w k ∈ rows n := by
    cases k <;> first | assumption | exact hh.1 | contradiction
  exact h.band_bottom hc hk (by intro j hj; simp [piece,mask,hj])

omit hw in
theorem GridRigid.split : SplitBy g (baseCode g b n) := by
  intro x w hw
  have hh := GridRigid.same h hg ht hr (GridRigid.pieces h hg ht hr hw (kind x)) x
    (Or.inr (by intro j hj; simp [piece,mask,hj]))
  have he : mask (patch g x) (piece g w (kind x)) = mask (patch g x) w := by
    funext j
    by_cases hj : cell g j = x <;> simp [patch,mask,piece,band,hj]
  rwa [he] at hh

omit ht hr hw in
/-- The two-square splitting alternative. -/
theorem Square.split [Fintype B]
    (he : finrank F₂ (rows n) + 5 + finrank F₂ (rows q) = Fintype.card I) :
    SplitBy g (rows q) ∨ SplitBy g (baseCode g b n) := by
  by_cases hs : SplitBy g (rows q)
  · exact Or.inl hs
  obtain ⟨t,ht⟩ := regular_exists
  exact Or.inr (GridRigid.split h hg ht (h.rigid hg he hs ht))

end Lemmata.MatmulRank23.Binary.Code
