module

public import Lemmata.MatmulRank23.Binary.GridTests

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A B : Type} [Fintype I] [Fintype A] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : B → I → F₂} {u : ShortIndex → A}
    {s : Finset I} {x y : Cell}
    (h : Square g b n q u)
    {v w : Pair} {z : Fin 2 → Pair} (hj : Jet x y v w z)
    (hy : ∀ i ∉ s, test g y i = 0)
include h hj hy

omit [Fintype A] in
theorem Square.jet_dim :
    finrank F₂ (rows (onSet (probe b v) s) ⊔ puncture (rows q) s : Code F₂ s) =
      3 + width (rows q) s := by
  obtain ⟨i,hi⟩ := hj.pivot
  let L (j : Axis) := restrict F₂ s (test g y * n (u (i,j)))
  have he (j) (f : I → F₂) :
      L j ⬝ᵥ restrict F₂ s f = (test g y * f) ⬝ᵥ n (u (i,j)) := by
    change (restrict F₂ s (test g y) * restrict F₂ s (n (u (i,j)))) ⬝ᵥ _ = _
    rw [restricted_triple hy]
    simp [dotProduct,mul_right_comm]
  have hd (j k) : L j ⬝ᵥ onSet (probe b v) s k = if j = k then 1 else 0 := by
    rw [onSet,Function.comp_apply,he,h.test_right,hi]
    simp [eq_comm]
  have hq (j) : ∀ f ∈ puncture (rows q) s, L j ⬝ᵥ f = 0 := by
    rintro _ ⟨f,hf,rfl⟩
    rw [he,dotProduct_comm]
    exact h.test_extra y hf _ (row_mem n _)
  rw [dual_extra hd hq,Fintype.card_fin]

theorem Square.jet_first :
    6 + width (baseCode g b n) s ≤ width (rows n) s := by
  let L (p : ShortIndex) := restrict F₂ s (test g y * probe b (z p.1) p.2)
  let m (p : ShortIndex) := restrict F₂ s (n (u p))
  have he (p : ShortIndex) (f : I → F₂) :
      L p ⬝ᵥ restrict F₂ s f = (test g y * probe b (z p.1) p.2) ⬝ᵥ f := restricted_triple hy _ _
  have hd (p d) : L p ⬝ᵥ m d = if p = d then 1 else 0 := by
    unfold m
    rw [he,h.test_right,hj.full]
    by_cases hp : p.2 = d.2 <;> simp [Prod.ext_iff,hp]
  have hb (p) : ∀ f ∈ puncture (baseCode g b n) s, L p ⬝ᵥ f = 0 := by
    rintro _ ⟨f,hf,rfl⟩
    rw [he,h.test_eval hf.1]
    simp [h.bottom hf]
  have hl : rows m ⊔ puncture (baseCode g b n) s ≤ puncture (rows n) s := by
    refine sup_le (Submodule.span_le.mpr ?_) (Submodule.map_mono inf_le_left)
    rintro _ ⟨p,rfl⟩
    exact ⟨_,row_mem n _,rfl⟩
  have hh := Submodule.finrank_mono hl
  rw [dual_extra hd hb,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hh
  exact hh

end Lemmata.MatmulRank23.Binary.Code
