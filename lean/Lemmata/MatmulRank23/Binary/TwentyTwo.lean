module

public import Lemmata.MatmulRank23.Binary.Fourteen
public import Lemmata.MatmulRank23.Binary.Independence

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open TensorRank Finset

/-- No sum of twenty-one arbitrary simple tensors gives this tensor. -/
theorem rank_at_least_twenty_two : 22 ≤ Tensor.rank (matmulTensor 3) := by
  by_contra! h
  obtain ⟨a,b,c,hd⟩ := (rankLE_iff_decomposes 3 21).mp
    ((Tensor.rank_le_iff _ _).mp (by omega))
  let pad (a : Fin 21 → Test) : Labels := Fin.cons 0 a
  have hh : Padded 0 (pad a) (pad b) (pad c) := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro i j k
    rw [Fin.sum_univ_succ]
    simpa [pad] using hd i j k
  exact hh.impossible

namespace Decomposes

variable {a b c : Labels} (h : Decomposes 3 22 a b c)
include h

theorem nonzero (i : Fin 22) : a i ≠ 0 := by
  intro hi
  let trim (b : Labels) := fun j => if j = i then 0 else b j
  have hh : Padded i a (trim b) (trim c) := by
    refine ⟨?_,hi,by simp [trim],by simp [trim]⟩
    intro v w x
    rw [← h v w x]
    apply sum_congr rfl
    intro j _
    by_cases hj : j = i <;> simp [trim,hj,hi]
  exact hh.impossible

theorem live_all : live a = univ := eq_univ_of_forall (fun i => mem_live.mpr (h.nonzero i))

theorem minimal : Minimal a b c :=
  ⟨h,h.live_all.trans h.rotate.live_all.symm,h.live_all.trans h.rotate.rotate.live_all.symm,
    fun _ _ _ h' => by rw [h.live_all,h'.live_all]⟩

end Decomposes
end Lemmata.MatmulRank23.Binary
