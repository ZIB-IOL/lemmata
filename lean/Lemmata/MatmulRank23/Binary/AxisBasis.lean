module

public import Lemmata.MatmulRank23.Binary.Parameter
public import Lemmata.MatmulRank23.Binary.Pencils

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

abbrev Frame := Basis Axis F₂ Vec

def Planar (x : Label) : Prop := x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ x 0 ≠ x 1

theorem Planar.independent {x : Label} (hx : Planar x) : LinearIndependent F₂ x := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  rw [Fin.sum_univ_two] at hg
  rcases bits (g 0) with h0|h0 <;> rcases bits (g 1) with h1|h1 <;> simp [h0,h1] at hg
  · intro i
    fin_cases i <;> assumption
  · exact absurd hg hx.2.1
  · exact absurd hg hx.1
  · exact absurd (add_left_cancel (hg.trans (ZModModule.add_self (x 0)).symm)).symm hx.2.2

theorem Planar.frame {x : Label} (hx : Planar x) : ∃ e : Frame, e 0 = x 1 ∧ e 1 = x 0 := by
  let v : Label := ![x 1,x 0]
  have hi : LinearIndependent F₂ v := Planar.independent ⟨hx.2.1,hx.1,hx.2.2.symm⟩
  obtain ⟨z,hz⟩ := Submodule.exists_of_finrank_lt (rows v)
    (by rw [rows,finrank_span_eq_card hi]; simp [Axis])
  have hz' : z ∉ rows v := by simpa using hz 1 one_ne_zero
  have hh := hi.finSnoc hz'
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hh (by simp [Vec,Axis]),?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  exact ⟨rfl,rfl⟩

noncomputable def covec (e : Frame) (i : Axis) : Vec :=
  fun l => e.coord i (Pi.single l 1)

theorem covec_dot (e : Frame) (i : Axis) (v : Vec) : covec e i ⬝ᵥ v = e.coord i v := by
  have he := (Pi.basisFun F₂ Axis).sum_repr v
  simpa [dotProduct,covec,mul_comm] using congrArg (e.coord i) he

theorem covec_pair (e : Frame) (i l : Axis) :
    covec e i ⬝ᵥ e l = if i = l then 1 else 0 := by
  simp [covec_dot,Basis.coord_apply,Finsupp.single_apply,eq_comm]

end Lemmata.MatmulRank23.Binary.Code
