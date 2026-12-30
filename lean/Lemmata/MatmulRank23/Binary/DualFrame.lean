module

public import Lemmata.MatmulRank23.Binary.Groups

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] {z q : Axis → I → F₂} {n : Axis × Axis → I → F₂}

theorem Pivot.restrict_to (h : Pivot z q n) {o : Finset I}
    (ho : ∀ j ∉ o, ∀ i, q i j = 0) : Pivot (onSet z o) (onSet q o) (onSet n o) := by
  intro i j k
  rw [onSet,onSet,onSet,Function.comp_apply,Function.comp_apply,Function.comp_apply,mul_comm,
    restricted_triple (fun u hu => ho u hu j),mul_comm]
  exact h _ _ _

theorem Pivot.dim (h : Pivot z q n) : finrank F₂ (rows n) = 9 := by
  have hd (p u : Axis × Axis) : (z p.1 * q p.2) ⬝ᵥ n u = if p = u then 1 else 0 := h p.1 p.2 u
  rw [dual_dim (l := fun p : Axis × Axis => z p.1 * q p.2) hd,
    Fintype.card_prod,Fintype.card_fin]

theorem Pivot.detect (h : Pivot z q n) {v : I → F₂} (hv : v ∈ rows n)
    (hz : ∀ i j, (z i * q j) ⬝ᵥ v = 0) : v = 0 := by
  have hd (p u : Axis × Axis) : (z p.1 * q p.2) ⬝ᵥ n u = if p = u then 1 else 0 := h p.1 p.2 u
  exact dual_zero (l := fun p : Axis × Axis => z p.1 * q p.2) hd hv (fun p => hz p.1 p.2)

def rectangle (n : Axis × Axis → I → F₂) (l x : Vec) : I → F₂ :=
  ∑ j, x j • column n l j

omit [Fintype I] in
theorem rectangle_mem (l x : Vec) : rectangle n l x ∈ rows n :=
  Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
    (Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (row_mem n (i,j)))))

theorem Pivot.rectangle_pair (h : Pivot z q n) (l x : Vec) (i j) :
    (z i * q j) ⬝ᵥ rectangle n l x = x j * l i := by
  simp [rectangle,column,dotProduct_sum,dotProduct_smul,h _ _ _,ite_and]

theorem Pivot.reconstruct (h : Pivot z q n) {x : Vec} {v : I → F₂} (hv : v ∈ rows n)
    (hz : ∀ j ∉ group q x, v j = 0) :
    v = rectangle n (fun i => z i ⬝ᵥ v) x := by
  apply sub_eq_zero.mp
  apply h.detect (Submodule.sub_mem _ hv (rectangle_mem _ _))
  intro i j
  rw [dotProduct_sub,h.rectangle_pair]
  have he : (z i * q j) ⬝ᵥ v = z i ⬝ᵥ (q j * v) := by simp [dotProduct,mul_assoc]
  rw [he,constant_product hz,dotProduct_smul,smul_eq_mul,sub_self]

end Lemmata.MatmulRank23.Binary.Code
