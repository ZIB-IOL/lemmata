module

public import Lemmata.MatmulRank23.Binary.Closing

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Matrix Finset

/-- Capacity in dimension j through a ruling, expressed on the annihilator. -/
def Capacity (a : Labels) (j m : ℕ) : Prop :=
  ∀ (d : Bool) (x : Test), rk x = 1 → ∀ s : Positions, K a s ≤ block d x →
    (rowsOn a s).rank ≤ j → s.card ≤ m

def ThreeCaps (a : Labels) : Prop :=
  Capacity a 3 3 ∧ Capacity a 4 5 ∧ Capacity a 5 7

theorem line_block {d : Bool} {u v : Vec} (hv : v ≠ 0) {z : Test} :
    z ∈ block d (lineMap d u v) ↔ ∀ k, ∑ j, u j * view d z j k = 0 := by
  rw [mem_block, view_lineMap]
  constructor
  · intro h k
    obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
    have hh := congrFun (congrFun h i) k
    simp only [mul_apply, vecMulVec_apply, mul_assoc, ← Finset.mul_sum, Matrix.zero_apply] at hh
    exact (mul_eq_zero.mp hh).resolve_left hi
  · intro h
    ext i k
    simp only [mul_apply, vecMulVec_apply, mul_assoc, ← Finset.mul_sum, h, mul_zero,
      Matrix.zero_apply]

theorem Ruling.common_block {R : Space} (hr : Ruling R) :
    ∃ d, ∀ x ∈ R, x ≠ 0 → ∀ y ∈ R, y ≠ 0 → block d x = block d y := by
  obtain ⟨d,u,_,rfl⟩ := hr
  refine ⟨d, ?_⟩
  rintro _ ⟨v,rfl⟩ hv _ ⟨w,rfl⟩ hw
  have h1 : v ≠ 0 := fun h => hv (by rw [h,map_zero])
  have h2 : w ≠ 0 := fun h => hw (by rw [h,map_zero])
  ext z
  rw [line_block h1, line_block h2]

theorem K_union (a : Labels) (s t : Positions) : K a (s ∪ t) = K a s ⊓ K a t := by
  ext x
  simp only [mem_K, mem_union, Submodule.mem_inf, or_imp, forall_and]

theorem combined_rank {a b : Labels} {d : Bool} (h : Adjacent d a b)
    {x y : Test} (hx : rk x = 1) (he : block d x = block d y) :
    (rowsOn b (active a x ∪ active a y)).rank + 3 ≤
      (rowsOn b (active a x)).rank + (rowsOn b (active a y)).rank := by
  let S := K b (active a x)
  let T := K b (active a y)
  have hl : dim (S ⊔ T) ≤ dim (block d x) :=
    Submodule.finrank_mono (sup_le (h x) ((h y).trans he.ge))
  have hs : dim (S ⊔ T) + dim (S ⊓ T) = dim S + dim T :=
    Submodule.finrank_sup_add_finrank_inf_eq _ _
  have hu := K_dim b (active a x ∪ active a y)
  rw [K_union] at hu
  have := block_dim d x
  have := K_dim b (active a x)
  have := K_dim b (active a y)
  unfold S T at hl hs
  omega

end Lemmata.MatmulRank23.Binary
