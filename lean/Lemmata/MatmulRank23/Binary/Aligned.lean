module

public import Lemmata.MatmulRank23.Binary.GridBottom

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A B : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : B → I → F₂} {u : ShortIndex → A}
    {t : Ext} (h : Square g b n q u) (hg : NonzeroGrid g) (ht : Regular t)
    (hr : GridRigid g b n q t) {w : I → F₂} (hw : w ∈ baseCode g b n)

noncomputable def sampleCell (x : Cell) (t : Ext) (i : Fin 2) := inc (x 0 i) + t * inc (x 1 i)

noncomputable def crossTest (g : Grid I) (x : Cell) (t : Ext) :=
  sampleCell x t 0 • slide g t 1 + sampleCell x t 1 • slide g t 0

omit [Fintype I] [DecidableEq I] in
theorem aligned_test (x : Cell) (j : I) (ht : Regular t) :
    crossTest g x t j = 0 ↔ aligned x (cell g j) := by
  let y := cell g j
  have he : crossTest g x t j = inc (detPair (x 0) (y 0)) +
      t * inc (detPair (x 0) (y 1) + detPair (x 1) (y 0)) + t*t * inc (detPair (x 1) (y 1)) := by
    simp only [crossTest,slide,sampleCell,detPair,y,cell,map_mul,map_add,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,extend,Function.comp_apply,inc]
    ring
  rw [he]
  refine ⟨ht.triple,?_⟩
  rintro ⟨h0,h1,h2⟩
  simp [y,h0,h1,h2]

instance alignedDec (x y : Cell) : Decidable (aligned x y) := by unfold aligned; infer_instance

include h hw ht hg hr

theorem GridRigid.local (x : Cell) :
    mask (univ.filter fun j => aligned x (cell g j)) w ∈ rows n := by
  have hz : readout (slide g t) (extend ∘ b 0) (extend w) = 0 := by
    funext i j
    change (slide g t i * extend (b 0 j)) ⬝ᵥ extend w = 0
    simp [slide,add_mul,add_dotProduct,smul_dotProduct,extend_mul_dot,h.bottom hw]
  apply descend
  rw [extend_mask]
  exact Rigid.zero_set hr (hg.covers ht) (f := crossTest g x t)
    (Submodule.add_mem _ (Submodule.smul_mem _ _ (row_mem _ _))
      (Submodule.smul_mem _ _ (row_mem _ _)))
    (by intro i; simp [aligned_test x i ht]) (extend_mem hw.1) hz

end Lemmata.MatmulRank23.Binary.Code
