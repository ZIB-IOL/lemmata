module

public import Lemmata.MatmulRank23.Binary.Blocks

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Matrix

def lineMap (d : Bool) (u : Vec) : Vec →ₗ[F₂] Test where
  toFun v p := v ((axes d).symm p).1 * u ((axes d).symm p).2
  map_add' v w := by ext; simp [add_mul]
  map_smul' t v := by ext; simp [mul_assoc]

theorem view_lineMap (d : Bool) (u v : Vec) :
    view d (lineMap d u v) = vecMulVec v u := by
  ext i j
  simp [view, lineMap, vecMulVec_apply]

theorem lineMap_injective (d : Bool) {u : Vec} (hu : u ≠ 0) :
    Function.Injective (lineMap d u) := by
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := Function.ne_iff.mp hu
  intro v w he
  funext i
  have hh := congrArg (fun x => view d x i j) he
  simp only [view_lineMap, vecMulVec_apply] at hh
  exact mul_right_cancel₀ hj hh

def Ruling (R : Space) : Prop := ∃ d u, u ≠ 0 ∧ R = LinearMap.range (lineMap d u)

theorem Ruling.dimension {R : Space} (hr : Ruling R) : dim R = 3 := by
  obtain ⟨d,u,hu,rfl⟩ := hr
  rw [dim, LinearMap.finrank_range_of_inj (lineMap_injective d hu), Module.finrank_pi,
    Fintype.card_fin]

theorem Ruling.rank_le {R : Space} (hr : Ruling R) {x : Test} (hx : x ∈ R) :
    rk x ≤ 1 := by
  obtain ⟨d,u,_,rfl⟩ := hr
  obtain ⟨v,rfl⟩ := hx
  rw [← view_rank d, view_lineMap]
  exact rank_vecMulVec_le _ _

/-- All rank-two tests in a fixed block have the same ruling as annihilator. -/
theorem common_ruling (d : Bool) {x : Test} (hx : x ≠ 0) :
    ∃ R, Ruling R ∧ ∀ z ∈ block d x, rk z = 2 → block (!d) z = R := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (view_ne d hx)
  let u := view d x i
  refine ⟨LinearMap.range (lineMap d u), ⟨d,u,hi,rfl⟩, ?_⟩
  intro z hz hr
  have hdim := Ruling.dimension (R := LinearMap.range (lineMap d u)) ⟨d,u,hi,rfl⟩
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v,rfl⟩
    rw [← block_swap, mem_block, view_lineMap]
    rw [mem_block] at hz
    ext j k
    have hh := congrFun (congrFun hz i) k
    simp only [mul_apply, Matrix.zero_apply] at hh
    simp only [mul_apply, vecMulVec_apply, mul_assoc, ← Finset.mul_sum, Matrix.zero_apply]
    change v j * (∑ l, view d x i l * view d z l k) = 0
    rw [hh, mul_zero]
  · have := block_dim (!d) z
    change dim _ = dim _
    omega

theorem rank_two_ruling (d : Bool) {z : Test} (hz : rk z = 2) :
    Ruling (block d z) := by
  have hd := block_dim d z
  have hn : block d z ≠ ⊥ := by
    intro he
    have h0 : dim (block d z) = 0 := Submodule.finrank_eq_zero.mpr he
    omega
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨R, hr, he⟩ := common_ruling (!d) hne
  have hh := he z ((block_swap d z x).mp hx) hz
  rw [Bool.not_not] at hh
  exact hh.symm ▸ hr

end Lemmata.MatmulRank23.Binary
