module

public import Lemmata.MatmulRank23.Binary.SymmetricKernel

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Finset Module

abbrev Pair := Fin 2 → F₂
abbrev Cell := Fin 2 → Pair
abbrev Grid (I : Type) := Fin 2 → Fin 2 → I → F₂

variable {I A B : Type} [Fintype I]

def cell (g : Grid I) (j : I) : Cell := fun r i => g r i j

def patch (g : Grid I) (x : Cell) := univ.filter (fun j => cell g j = x)

omit [Fintype I] in
def NonzeroGrid (g : Grid I) : Prop := ∀ j, cell g j ≠ 0

def SplitBy (g : Grid I) [DecidableEq I] (C : Code F₂ I) : Prop :=
  ∀ x, ∀ w ∈ C, mask (patch g x) w ∈ C

/-- A two-by-two section, with the six physical coordinates embedded
in the first family and additional relations on the second side. -/
structure Square (g : Grid I) (b : PlaneRows F₂ I) (n : A → I → F₂)
    (q : B → I → F₂) (u : ShortIndex → A) : Prop where
  balanced : ∀ r s i j p, (g r i * b s j) ⬝ᵥ n p =
    if r = s then (g 0 i * b 0 j) ⬝ᵥ n p else 0
  rel : ∀ r i j p, (g r i * q j) ⬝ᵥ n p = 0
  right : ∀ i j p, (g 0 i * b 0 j) ⬝ᵥ n (u p) = if (i,j) = p then 1 else 0

def baseCode (g : Grid I) (b : PlaneRows F₂ I) (n : A → I → F₂) : Code F₂ I :=
  rows n ⊓ LinearMap.ker (readout (g 0) (b 0))

noncomputable def slide (g : Grid I) (t : Ext) (i : Fin 2) :=
  extend (g 0 i) + t • extend (g 1 i)

noncomputable def turn (b : PlaneRows F₂ I) (t : Ext) (j : Axis) :=
  t • extend (b 0 j) + extend (b 1 j)

variable {g : Grid I} {b : PlaneRows F₂ I} {n : A → I → F₂}
    {q : B → I → F₂} {u : ShortIndex → A}

omit [Fintype I] in
theorem NonzeroGrid.covers (hg : NonzeroGrid g) {t : Ext} (ht : Regular t) : Covers (slide g t) := by
  intro j
  by_contra! h
  apply hg j
  funext r i
  have he := ht.separate (x := g 0 i j) (y := g 1 i j) (h i)
  fin_cases r
  · exact he.1
  · exact he.2

namespace Square

variable (h : Square g b n q u)
include h

theorem read [Fintype A] {w : I → F₂} (hw : w ∈ rows n) (r s i j) :
    (g r i * b s j) ⬝ᵥ w = if r = s then (g 0 i * b 0 j) ⬝ᵥ w else 0 := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hw
  by_cases hr : r = s
  · subst r
    simp [dotProduct_sum,dotProduct_smul,h.balanced s s]
  · simp [dotProduct_sum,dotProduct_smul,h.balanced r s,hr]

theorem bottom [Fintype A] {w : I → F₂} (hw : w ∈ baseCode g b n) (r s i j) :
    (g r i * b s j) ⬝ᵥ w = 0 := by
  have hz : readout (g 0) (b 0) w = 0 := hw.2
  rw [h.read hw.1]
  split
  · exact congrFun (congrFun hz i) j
  · rfl

theorem base_dim :
    finrank F₂ (baseCode g b n) + 6 = finrank F₂ (rows n) := by
  have he : (rows n).map (readout (g 0) (b 0)) = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro w
    refine ⟨∑ p : ShortIndex, w p.1 p.2 • n (u p),Submodule.sum_mem _
      (fun p _ => Submodule.smul_mem _ _ (row_mem n _)),?_⟩
    funext i j
    change (g 0 i * b 0 j) ⬝ᵥ (∑ p : ShortIndex, w p.1 p.2 • n (u p)) = w i j
    simp [dotProduct_sum,dotProduct_smul,h.right]
  have hh := map_dim (rows n) (readout (g 0) (b 0))
  rw [he,finrank_top,finrank_pi_fintype,add_comm] at hh
  simp at hh
  exact hh

end Square
end Lemmata.MatmulRank23.Binary.Code
