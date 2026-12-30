module

public import Lemmata.MatmulRank23.Binary.TopBound

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [DecidableEq I] {a : Axis → I → F₂}
    {f : Fin 2 → I → F₂} {b : PlaneRows F₂ I} {n : Axis × Axis → I → F₂}
    {q : A → I → F₂}

omit [Fintype I] [DecidableEq I] in
theorem two_values (t : Ext) (b : PlaneRows F₂ I) (q : A → I → F₂) :
    over (plane b ⊔ rows q) ≤ second b q t ⊔ second b q (t+1) := by
  let D := second b q t ⊔ second b q (t+1)
  have he (j) : extend (b 1 j) ∈ D ∧ extend (b 0 j) ∈ D := by
    apply recover_columns (t := t)
    · rw [add_comm]
      exact Submodule.mem_sup_left (Submodule.mem_sup_left (row_mem _ j))
    · rw [add_comm]
      exact Submodule.mem_sup_right (Submodule.mem_sup_left (row_mem _ j))
  have hl : rows (extend ∘ flat b) ≤ D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨r,j⟩,rfl⟩
    fin_cases r
    · exact (he j).2
    · exact (he j).1
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨_,hx0⟩,rfl⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hx0
  change extend (x+y) ∈ D
  rw [show extend (x+y) = extend x + extend y by ext; simp [extend]]
  exact D.add_mem (hl (extend_mem hx)) (Submodule.mem_sup_left (Submodule.mem_sup_right (extend_mem hy)))

omit [Fintype I] [DecidableEq I] in
theorem width_two_values (t : Ext) (b : PlaneRows F₂ I) (q : A → I → F₂) (s : Finset I) :
    width (plane b ⊔ rows q) s + width (rows q) s ≤
      width (second b q t) s + width (second b q (t+1)) s := by
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (puncture (second b q t) s)
      (puncture (second b q (t+1)) s)
  have hl := Submodule.map_mono (f := restrict Ext s) (two_values t b q)
  rw [Submodule.map_sup] at hl
  have hm : over (rows q) ≤ second b q t ⊓ second b q (t+1) := by
    rw [over_rows]
    exact le_inf le_sup_right le_sup_right
  have hu : puncture (over (rows q)) s ≤ puncture (second b q t) s ⊓
      puncture (second b q (t+1)) s :=
    le_inf (Submodule.map_mono (hm.trans inf_le_left)) (Submodule.map_mono (hm.trans inf_le_right))
  rw [← over_width,← over_width (rows q)]
  exact (Nat.add_le_add (Submodule.finrank_mono hl) (Submodule.finrank_mono hu)).trans_eq hh

end Lemmata.MatmulRank23.Binary.Code
