module

public import Lemmata.MatmulRank23.Binary.Initial
public import Lemmata.MatmulRank23.Binary.Paired

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Finset Module

variable {a b c : Labels} {d : Bool} {u : Vec}

theorem line_eval (d : Bool) (b : Labels) (u v : Vec) :
    encode b (lineMap d u v) = ∑ j, v j • lost d b u j := by
  funext l
  change (∑ p : Coord, b l p * lineMap d u v p) = _
  rw [← Equiv.sum_comp (axes d), Fintype.sum_prod_type]
  simp [lost, coord,view,lineMap,Finset.sum_apply, Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]

theorem line_code (d : Bool) (b : Labels) (u : Vec) :
    (LinearMap.range (lineMap d u)).map (encode b) = rows (lost d b u) := by
  apply le_antisymm
  · rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
    rw [line_eval]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (row_mem _ _))
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    refine ⟨_,⟨Pi.single j 1,rfl⟩,?_⟩
    simp [line_eval, Pi.single_apply,ite_smul]

theorem line_width (d : Bool) (b : Labels) {u : Vec} (hu : u ≠ 0) (s : Positions) :
    width (rows (lost d b u)) s + dim (LinearMap.range (lineMap d u) ⊓ K b s) = 3 := by
  let R := LinearMap.range (lineMap d u)
  have he : LinearMap.ker ((Code.restrict F₂ s).comp (encode b)) = K b s := by
    ext x
    rw [LinearMap.mem_ker, mem_K]
    exact ⟨fun h j hj => congrFun h ⟨j,hj⟩,fun h => funext fun j => h j j.property⟩
  have hd : finrank F₂ R = 3 := Ruling.dimension ⟨d,u,hu,rfl⟩
  have hm := map_dim R ((Code.restrict F₂ s).comp (encode b))
  rw [Submodule.map_comp,he,hd] at hm
  rw [← line_code]
  exact hm

theorem Oriented.relation (h : Oriented d a b c) {p : Axis} (hp : u p = 1)
    (r i) (x : Test) (hx : x ∈ LinearMap.range (lineMap d u)) :
    projected d a u p r i * encode b x ∈ perp (rows (table d c)) := by
  obtain ⟨v,rfl⟩ := hx
  intro w hw
  change w ⬝ᵥ _ = 0
  rw [dotProduct_comm]
  apply dot_zero_rows _ hw
  intro k
  rw [line_eval,Finset.mul_sum,sum_dotProduct]
  apply sum_eq_zero
  intro j _
  rw [mul_smul_comm,smul_dotProduct]
  simp only [projected,add_mul,smul_mul_assoc,add_dotProduct,smul_dotProduct,h.lost_pair,hp,smul_eq_mul]
  split <;> simp [CharTwo.add_self_eq_zero]

end Lemmata.MatmulRank23.Binary
