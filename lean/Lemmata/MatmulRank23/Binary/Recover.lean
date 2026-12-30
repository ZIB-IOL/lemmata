module

public import Lemmata.MatmulRank23.Binary.Levels
public import Lemmata.MatmulRank23.Binary.Parameter

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I]

omit [Fintype I] in
theorem extend_mem {m : A → I → F₂} {x : I → F₂} (hx : x ∈ rows m) :
    extend x ∈ rows (extend ∘ m) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    exact row_mem (extend ∘ m) j
  | zero => simp [show extend (0 : I → F₂) = 0 by ext; simp [extend]]
  | add x y _ _ hx hy =>
    have hh : extend (x+y) = extend x + extend y := by ext; simp [extend]
    rw [hh]
    exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have hh : extend (r • x) = inc r • extend x := by ext; simp [extend,inc]
    rw [hh]
    exact Submodule.smul_mem _ _ hx

theorem extended_dot (x y : I → F₂) :
    extend x ⬝ᵥ extend y = inc (x ⬝ᵥ y) := by
  simp [dotProduct,extend]

theorem Regular.separate {t : Ext} (ht : Regular t) {x y : F₂}
    (h : inc x + t * inc y = 0) : x = 0 ∧ y = 0 := by
  have hh := ht.middle x y 0 (by simpa using h)
  simp [hh] at h
  exact ⟨h,by simpa using hh⟩

theorem recover_binary {n : A → I → F₂} {x y : I → F₂} {t : Ext} (ht : Regular t)
    (h : extend x + t • extend y ∈ rows (extend ∘ n)) : x ∈ rows n ∧ y ∈ rows n := by
  have hh (w : I → F₂) (hw : w ∈ perp (rows n)) :
      x ⬝ᵥ w = 0 ∧ y ⬝ᵥ w = 0 := by
    have hz : (extend x + t • extend y) ⬝ᵥ extend w = 0 := by
      rw [dotProduct_comm]
      apply dot_zero_rows _ h
      intro i
      rw [dotProduct_comm,Function.comp_apply,extended_dot]
      exact (congrArg inc (show n i ⬝ᵥ w = 0 from hw _ (row_mem n i))).trans (map_zero _)
    rw [add_dotProduct,smul_dotProduct,smul_eq_mul,extended_dot,extended_dot] at hz
    exact ht.separate hz
  rw [← perp_perp (rows n)]
  exact ⟨fun w hw => (dotProduct_comm _ _).trans (hh w hw).1,
    fun w hw => (dotProduct_comm _ _).trans (hh w hw).2⟩

end Lemmata.MatmulRank23.Binary.Code
