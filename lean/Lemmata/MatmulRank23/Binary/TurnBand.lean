module

public import Lemmata.MatmulRank23.Binary.UnitBand

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A B : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : B → I → F₂} {u : ShortIndex → A}
    {t : Ext} (h : Square g b n q u) (hg : NonzeroGrid g) (ht : Regular t)
    (hr : GridRigid g b n q t) {w : I → F₂} (hw : w ∈ baseCode g b n)

def piece (g : Grid I) (w : I → F₂) (k : Kind) := mask (band g k) w

noncomputable def changeColumn (g : Grid I) (t : Ext) (w : I → F₂) :=
  extend (piece g w .second) + t • extend (piece g w .second + piece g w .both)

omit [Fintype A] in
theorem slide_change (i : Fin 2) :
    slide g t i * changeColumn g t w =
      (t*(t+1)) • (extend (g 1 i) * extend (w - piece g w .unit)) := by
  funext j
  have hh (k) : piece g w k j = if kind (cell g j) = k then w j else 0 := by
    simp [piece,mask,band]
  simp only [slide,changeColumn,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    extend,Function.comp_apply,Pi.sub_apply,hh]
  unfold kind
  by_cases h1 : cell g j 1 = 0
  · simp [h1,show g 1 i j = 0 from congrFun h1 i]
  by_cases h0 : cell g j 0 = 0
  · simp [h0,h1,show g 0 i j = 0 from congrFun h0 i]; ring
  by_cases he : cell g j 0 = cell g j 1
  · simp [h1,he,show g 0 i j = g 1 i j from congrFun he i]; ring
  · simp [h0,h1,he]

include h hw

omit [DecidableEq I] in
theorem Square.deriv_orth (t : Ext) (i : Fin 2) :
    extend (g 1 i) * extend w ∈ perp (rows (turn b t) ⊔ rows (extend ∘ q)) := by
  have he (v : I → Ext) : v ⬝ᵥ (extend (g 1 i) * extend w) = (extend (g 1 i) * v) ⬝ᵥ extend w := by
    simp [dotProduct,mul_left_comm,mul_assoc]
  rintro _ hv
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
  change (x + y) ⬝ᵥ _ = 0
  rw [add_dotProduct,he y]
  have hh := (h.section_at t).tangent.fixed _ (extend_mem hw.1) i y hy
  rw [Function.comp_apply] at hh
  rw [hh,add_zero,dotProduct_comm]
  apply dot_zero_rows _ hx
  intro j
  rw [dotProduct_comm,he]
  simp [turn,mul_add,add_dotProduct,smul_dotProduct,extend_mul_dot,h.bottom hw]

include hr hg ht

theorem GridRigid.change : changeColumn g t w ∈ rows (extend ∘ n) := by
  have hd : w - piece g w .unit ∈ baseCode g b n :=
    Submodule.sub_mem _ hw (GridRigid.units h hg ht hr hw)
  rw [← perp_perp (rows (extend ∘ n)),← hr.2.2,vanishes]
  intro i v hv
  have he : (slide g t i * v) ⬝ᵥ changeColumn g t w =
      v ⬝ᵥ (slide g t i * changeColumn g t w) := by simp [dotProduct,mul_left_comm,mul_assoc]
  rw [he,slide_change,dotProduct_smul]
  exact smul_eq_zero_of_right _ (h.deriv_orth hd t i _ hv)

end Lemmata.MatmulRank23.Binary.Code
