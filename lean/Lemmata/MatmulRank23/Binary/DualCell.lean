module

public import Lemmata.MatmulRank23.Binary.Inactive

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂} {u : ShortIndex → A}

def slot (g : Grid I) (x : Cell) := patch (transposeGrid g) x

def blockSpace (g : Grid I) (b : PlaneRows F₂ I) (q : Axis → I → F₂) (x : Cell) :=
  beams (transposeGrid g) (inputs b q) (slot g x)

def rest (g : Grid I) (x : Cell) :=
  cells (transposeGrid g) ((univ.erase 0).erase x)

def part (g : Grid I) (b : PlaneRows F₂ I) (q : Axis → I → F₂) (n : A → I → F₂)
    (u : ShortIndex → A) (s : Finset I) (X : SplitIndex → F₂) :=
  ∑ p, X p • component g b q n u s p

omit [Fintype I] in
theorem part_mem (s : Finset I) (X : SplitIndex → F₂) :
    part g b q n u s X ∈ beams (transposeGrid g) (inputs b q) s :=
  Submodule.sum_mem _ (fun p _ => Submodule.smul_mem _ _ (component_mem s p))

theorem part_add [DecidableEq I] (h : Square g b n q u) {x : Cell} (hx : x ≠ 0)
    (X : SplitIndex → F₂) :
    part g b q n u (slot g x) X + part g b q n u (rest g x) X = physical X := by
  have hd : Disjoint (slot g x) (rest g x) := patch_disjoint _ (notMem_erase _ _)
  have he : slot g x ∪ rest g x = gridSet (transposeGrid g) := by
    ext i
    simp [slot,rest,gridSet]
    grind
  have hm (p : SplitIndex) : component g b q n u (slot g x) p + component g b q n u (rest g x) p =
      physical (Pi.single p 1) := by
    rw [← h.component]
    unfold component
    rw [← sum_union hd,he]
    apply sum_subset (subset_univ _)
    intro i _ hi
    have hz : cell (transposeGrid g) i = 0 := by simpa [gridSet] using hi
    rw [hz,show ray 0 p.2.1 = 0 by rfl,beam_zero,smul_zero]
  have hv : (∑ p, X p • Pi.single p 1) = X := by ext; simp [Pi.single_apply]
  unfold part
  rw [← sum_add_distrib]
  simp_rw [← smul_add,hm,← map_smul,← map_sum,hv]

end Lemmata.MatmulRank23.Binary.Code
