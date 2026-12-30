module

public import Lemmata.MatmulRank23.Binary.GridPuncture

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {k I : Type} [Field k] [Fintype I]

/-- A cost bound for a tangent pencil. On the coordinates where x is
nonzero we see D through multiplication by x. On the remaining coordinates
we see D through multiplication by y, without the correction term. -/
theorem jet_cost {x y : I → k} {D N : Code k I}
    (hc : ∀ i, x i ≠ 0 ∨ y i ≠ 0)
    (hx : ∀ w ∈ D, x * w ∈ perp N)
    (hy : ∀ w ∈ D, ∃ v, y * w + x * v ∈ perp N) :
    finrank k N + finrank k D ≤ Fintype.card I := by
  classical
  let s := univ.filter (fun i => x i = 0)
  let L := LinearMap.mulLeft k x
  let R := restrict k s
  have he : D.map L ≤ perp N ⊓ LinearMap.ker R := by
    rintro _ ⟨w,hw,rfl⟩
    refine ⟨hx w hw,LinearMap.mem_ker.mpr ?_⟩
    funext j
    exact mul_eq_zero_of_left (mem_filter.mp j.property).2 _
  let M := R.comp (LinearMap.mulLeft k y)
  let U := D ⊓ LinearMap.ker L
  have hl : U.map M ≤ (perp N).map R := by
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨v,hv⟩ := hy w hw.1
    refine ⟨_,hv,?_⟩
    funext j
    change y j.val * w j.val + x j.val * v j.val = y j.val * w j.val
    rw [(mem_filter.mp j.property).2,zero_mul,add_zero]
  have hz : U ⊓ LinearMap.ker M = ⊥ := by
    rw [← disjoint_iff,Submodule.disjoint_def]
    intro w hw hm
    funext i
    by_cases hi : x i = 0
    · exact (mul_eq_zero.mp (show y i * w i = 0 from congrFun (LinearMap.mem_ker.mp hm)
        ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)).resolve_left ((hc i).resolve_left (not_not.mpr hi))
    · exact (mul_eq_zero.mp (show x i * w i = 0 from congrFun (LinearMap.mem_ker.mp hw.2) i)).resolve_left hi
  have hd := map_dim U M
  rw [hz,finrank_bot,Nat.add_zero] at hd
  have := Submodule.finrank_mono hl
  have := Submodule.finrank_mono he
  have := map_dim D L
  have := map_dim (perp N) R
  have := perp_dim N
  unfold U at *
  omega

end Lemmata.MatmulRank23.Binary.Code
