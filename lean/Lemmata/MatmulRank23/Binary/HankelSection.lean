module

public import Lemmata.MatmulRank23.Binary.Hankel

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code.Hankel

open Module Finset

variable {k I : Type} [Field k] [CharP k 2] [Fintype I] {a : Axis → I → k}
    {f : Fin 2 → I → k} {b : PlaneRows k I}
    {n : Axis × Axis → I → k} {Q : Code k I} (h : Hankel a f b n Q)
include h

theorem section_at (t : k) :
    ShortSection (pencil a f t) (tangentRow a f) (vanishing b t) (b 0) n Q anchor := by
  constructor
  · intro i j p
    rw [vanishing,mul_add,add_dotProduct,mul_smul_comm,smul_dotProduct,h.read_next,
      smul_eq_mul,CharTwo.add_self_eq_zero]
  · exact h.rel t
  · intro i j p
    obtain ⟨r,u⟩ := p
    fin_cases i
    · fin_cases r <;> simp [tangentRow,vanishing,mul_add,add_dotProduct,smul_dotProduct,h.top,edge,h.read_top]
    · simp [tangentRow,vanishing,mul_add,add_dotProduct,smul_dotProduct,h.last,h.read_free]
  · intro i q hq p
    fin_cases i <;> simp [tangentRow,h.atop _ q hq,h.alast _ q hq]
  · intro i j p
    obtain ⟨u,v⟩ := p
    fin_cases i <;> fin_cases u <;> simp [h.read_top,h.read_free,anchor]

theorem square_at {t : k} (ht : t*t ≠ t)
    (he : squared (pencil a f t) = pencil a f (t*t)) :
    SquarePair (pencil a f t) (vanishing b t) n Q anchor (t+t*t) := by
  constructor
  · exact CharTwo.add_eq_zero.not.mpr ht.symm
  · rw [he]
    intro q hq
    apply mem_rows_div.mpr
    intro i y hy
    change y ⬝ᵥ _ = 0
    rw [dotProduct_comm]
    exact dot_zero_rows (h.rel _ _ q hq) hy
  · intro i j p
    rw [he,vanishing,mul_add,mul_smul_comm,add_dotProduct,smul_dotProduct,h.read_next,
      (h.section_at (t*t)).right,smul_eq_mul]
    split <;> simp

end Lemmata.MatmulRank23.Binary.Code.Hankel
