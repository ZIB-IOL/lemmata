module

public import Lemmata.MatmulRank23.Binary.ZoneWidth

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {x : Label}
    {l : Vec} {p : Axis} {y : Pair} {s : Finset I}
    (h : Slice a b n q)
include h

omit [DecidableEq I] in
theorem Slice.square (hn : Narrow a s l p) :
    Square (gridOn (grid a l p) s) (planeOn b s) (onSet n s) (onSet q s) (dropIndex p) := by
  have he (r t i j v) :
      (gridOn (grid a l p) s r i * planeOn b s t j) ⬝ᵥ onSet n s v =
      (crossRow a l p r i * b t j) ⬝ᵥ n v :=
    restricted_triple (hn.cross r i) _ _
  constructor
  · intro r t i j v
    rw [he,he]
    by_cases hr : r = t <;> simp [crossRow,add_mul,add_dotProduct,smul_dotProduct,h.pairing,hr]
  · intro r i j v
    rw [gridOn,grid,onSet,onSet,onSet,Function.comp_apply,Function.comp_apply,Function.comp_apply,
      restricted_triple (hn.cross r i)]
    simp [crossRow,add_mul,add_dotProduct,smul_dotProduct,h.rel]
  · intro i j v
    exact h.square_dual hn (i,j) v

omit [DecidableEq I] in
theorem Slice.side_pair (p : Axis) (y : Pair) (r j v) :
    (side a p y * b r j) ⬝ᵥ n v =
      if (p,j) = v then (if r = 0 then y 1 else y 0) else 0 := by
  have hh : side a p y = y 0 • a 1 p + y 1 • a 0 p := rfl
  rw [hh]
  fin_cases r <;> simp [add_mul,add_dotProduct,smul_dotProduct,h.pairing]

theorem Slice.side_orth (ha : DyadAxis x l p y) :
    let o := (zone a x)ᶜ
    ∀ w ∈ rows (onSet q o), restrict F₂ o (side a p y) * w ∈ perp (rows (onSet n o)) := by
  intro o w hw z hz
  change z ⬝ᵥ _ = 0
  rw [dotProduct_comm]
  apply dot_zero_rows _ hz
  intro v
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hw
  have he (j) : (restrict F₂ o (side a p y) * onSet q o j) ⬝ᵥ onSet n o v = 0 := by
    have hh (i) (hi : i ∉ o) : side a p y i = 0 :=
      ((ha.zone i).mp (not_not.mp (mt mem_compl.mpr hi))).2
    rw [onSet,onSet,Function.comp_apply,Function.comp_apply,restricted_triple hh]
    have hs : side a p y = y 0 • a 1 p + y 1 • a 0 p := rfl
    simp [hs,add_mul,add_dotProduct,smul_dotProduct,h.rel]
  simp [Finset.mul_sum,sum_dotProduct,smul_dotProduct,he]

end Lemmata.MatmulRank23.Binary.Code
