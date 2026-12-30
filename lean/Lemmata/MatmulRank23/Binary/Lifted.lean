module

public import Lemmata.MatmulRank23.Binary.FullKernel
public import Lemmata.MatmulRank23.Binary.GridRelations

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

/-- A square with an extra separating coordinate. Positions where all
four square coefficients vanish still have a nonzero extra bit. -/
structure Lifted {I A B : Type} [Fintype I] (g : Grid I) (b : PlaneRows F₂ I)
    (n : A → I → F₂) (q : B → I → F₂) (u : ShortIndex → A) (e : I → F₂)
    : Prop extends Square g b n q u where
  length : finrank F₂ (rows n) + 5 + finrank F₂ (rows q) = Fintype.card I
  exactQ : width (rows q) (gridSet g) = finrank F₂ (rows q)
  side : ∀ i ∉ gridSet g, e i = 1
  orth : ∀ w ∈ rows q, e * w ∈ perp (rows n)

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B] [DecidableEq I]
    {g : Grid I} {b : PlaneRows F₂ I} {n : A → I → F₂} {q : B → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} (h : Lifted g b n q u e)
namespace Lifted
include h

omit [DecidableEq I] in
theorem exact_width :
    width (rows n) (gridSet g) + 5 + width (rows q) (gridSet g) = (gridSet g).card := by
  classical
  have hh := width_deficit (rows n) (subset_univ (gridSet g))
  rw [card_univ,width_univ] at hh
  have := h.length
  have := h.exactQ
  exact le_antisymm h.toSquare.limit (by omega)

theorem kernel_in : LinearMap.ker (restrict F₂ (gridSet g)) ≤ rows n := by
  apply contains_kernel
  have := h.exact_width
  have := h.length
  have := h.exactQ
  omega

theorem zero_off {i : I} (hi : i ∉ gridSet g) {w : I → F₂} (hw : w ∈ rows q) :
    w i = 0 := by
  have hh : Pi.single i 1 ∈ rows n := by
    apply h.kernel_in
    apply LinearMap.mem_ker.mpr
    funext j
    have hn : j.val ≠ i := fun he => hi (he ▸ j.property)
    simp [restrict,hn]
  have he := h.orth _ hw _ hh
  change Pi.single i (1 : F₂) ⬝ᵥ (e * w) = 0 at he
  simpa [h.side i hi] using he

omit [DecidableEq I] in
theorem sharp :
    let s := gridSet g
    finrank F₂ (rows (onSet n s)) + 5 + finrank F₂ (rows (onSet q s)) = Fintype.card ↥s := by
  intro s
  rw [rows_onSet,rows_onSet,Fintype.card_coe]
  exact h.exact_width

theorem recover {w : I → F₂} (hz : ∀ i ∉ gridSet g, w i = 0) (hw : w ∈ relations g n) :
    w ∈ rows q := by
  let s := gridSet g
  have he : restrict F₂ s w ∈ rows (onSet q s) := by
    rw [h.toSquare.gridSet.exact_relations (grid_nonzero _) h.sharp,mem_relations]
    intro r i p
    have hh (j) (hj : j ∉ s) : g r i j = 0 := by
      have hh' : cell g j = 0 := Classical.byContradiction fun hn => hj (mem_filter.mpr ⟨mem_univ _,hn⟩)
      exact congrFun (congrFun hh' r) i
    exact (restricted_triple hh _ _).trans (mem_relations.mp hw r i p)
  rw [rows_onSet] at he
  obtain ⟨v,hv,he⟩ := he
  have hvw : v = w := by
    funext i
    by_cases hi : i ∈ s
    · exact congrFun he ⟨i,hi⟩
    · exact (h.zero_off hi hv).trans (hz _ hi).symm
  rwa [← hvw]

end Lifted

end Lemmata.MatmulRank23.Binary.Code
