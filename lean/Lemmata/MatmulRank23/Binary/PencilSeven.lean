module

public import Lemmata.MatmulRank23.Binary.EightPencil

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}

theorem shared_block {a b : Labels} {d : Bool} (h : Adjacent d a b)
    (hx : rk x = 2) (hy : rk y = 2) (hs : (active a x ∪ active a y).card ≤ 8) :
    block d x = block d y := by
  let s := active a x ∪ active a y
  have hh : (rowsOn b s).rank ≤ 8 := (Matrix.rank_le_card_height _).trans
    ((Fintype.card_coe _).le.trans hs)
  obtain ⟨v,hv,hv'⟩ := nonzero_of_dim (S := K b s) (by have := K_dim b s;omega)
  unfold s at hv
  rw [K_union] at hv
  obtain ⟨R,_,hr⟩ := common_ruling (!d) hv'
  rw [Bool.not_not] at hr
  exact (hr x ((block_swap d _ _).mp (h x hv.1)) hx).trans
    (hr y ((block_swap d _ _).mp (h y hv.2)) hy).symm

open Matrix

def pinColumn (v : Vec) : Test := fun ij => v ij.1

theorem mem_pin {v : Vec} : pinColumn v ∈ block true x ↔ testMatrix x *ᵥ v = 0 := by
  rw [mem_block]
  exact ⟨fun h => funext fun i => congrFun (congrFun h i) 0,
    fun h => Matrix.ext (fun i _ => congrFun h i)⟩

/-- A rank one update between two maps with the same kernel.
On any vector sent by the first map into the image of the update,
the update must vanish, since the base field has two elements. -/
theorem binary_update (hx : rk x = 1) (he : block true y = block true (y+x))
    {u v : Vec} (hv : testMatrix y *ᵥ u = testMatrix x *ᵥ v) :
    testMatrix x *ᵥ u = 0 := by
  have hh : testMatrix (y+x) *ᵥ u = testMatrix y *ᵥ u + testMatrix x *ᵥ u :=
    add_mulVec _ _ _
  have hk := show testMatrix y *ᵥ u = 0 ↔ testMatrix (y+x) *ᵥ u = 0 by
    rw [← mem_pin,he,mem_pin]
  rw [hh] at hk
  by_contra hn
  have hy : testMatrix y *ᵥ u ≠ 0 := fun h0 => hn (by simpa [h0] using hk.mp h0)
  rw [hv] at hy hk
  have hu : testMatrix x *ᵥ u = testMatrix x *ᵥ v :=
    unique_word (C := LinearMap.range (testMatrix x).mulVecLin) hx.le
      (LinearMap.mem_range_self _ u) (LinearMap.mem_range_self _ v) hn hy
  exact hy (hk.mpr (by rw [hu,ZModModule.add_self]))

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
open Matrix
namespace Decomposes

variable (h : Decomposes 3 22 a b c)
include h

theorem isolate (he : rk x * 3 = weight a x) {i : Fin 22} (hi : i ∈ active a x) :
    ∃ v : Test, eval (b i) v = 1 ∧ testMatrix x * testMatrix v = (testMatrix (c i))ᵀ := by
  let S := active a x
  have hs : Function.Surjective (rowsOn b S).mulVecLin := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_pi,Fintype.card_coe]
    have hl := h.forward.rank_le x
    have hu := (rowsOn b S).rank_le_card_height
    rw [Fintype.card_coe] at hu
    change (rowsOn b S).rank = S.card
    change 3 * rk x ≤ (rowsOn b S).rank at hl
    change rk x * 3 = S.card at he
    omega
  obtain ⟨v,hv⟩ := hs (Pi.single (⟨i,hi⟩ : S) 1)
  have he (j) (hj : j ∈ S) : eval (b j) v = if j = i then 1 else 0 := by
    change (rowsOn b S).mulVecLin v ⟨j,hj⟩ = _
    simp [hv,Pi.single_apply]
  refine ⟨v,(he i hi).trans (ite_eq_left rfl),?_⟩
  ext j k
  change (∑ l, x (j,l) * v (l,k)) = c i (k,j)
  rw [← h.contract_two _ _ (k,j),sum_eq_single i]
  · have hh : eval (a i) x = 1 := (bits _).resolve_left (mem_filter.mp hi).2
    simp [hh,he i hi]
  · intro l _ hl
    by_cases hw : eval (a l) x = 0
    · simp [hw]
    simp [he l (mem_filter.mpr ⟨mem_univ _,hw⟩),hl]
  simp

theorem atom_avoids (hx : rk x = 1) (hy : rk y = 2)
    (hw : weight a x = 3) (hu : weight a y = 6)
    (he : block true y = block true (y+x)) :
    Disjoint (active a x) (active a y) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨u,hb,hc⟩ := h.isolate (x := y) (by omega) hj
  obtain ⟨v,_,hd⟩ := h.isolate (x := x) (by omega) hi
  have h0 : u ∈ block true x := by
    rw [mem_block]
    have hz (k : Axis) : testMatrix x *ᵥ (fun l => u (l,k)) = 0 :=
      binary_update hx he (v := fun l => v (l,k))
        (funext fun j => congrFun (congrFun (hc.trans hd.symm) j) k)
    -- The common term is killed by the update.
    have hi' : testMatrix x * testMatrix u = 0 := Matrix.ext fun j k => congrFun (hz k) j
    exact hi'
  have ht := h.forward x
  have heq : block true x = K b (active a x) := by
    symm
    apply Submodule.eq_of_le_of_finrank_le ht
    have := K_dim b (active a x)
    have := block_dim true x
    have := (rowsOn b (active a x)).rank_le_card_height
    rw [Fintype.card_coe] at this
    unfold weight at hw;change dim _ ≤ dim _;omega
  rw [heq] at h0
  exact one_ne_zero (hb.symm.trans (mem_K.mp h0 i hi))
end Decomposes

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}

theorem active_union_add (a : Labels) (x y : Test) :
    active a x ∪ active a y = active a x ∪ active a (x+y) := by
  ext i
  simp only [active,mem_union,mem_filter,mem_univ,true_and,eval_add]
  by_cases h : eval (a i) x = 0 <;> simp [h]

theorem active_weight (a : Labels) (x y : Test) :
    2 * (active a x ∪ active a y).card = weight a x + weight a y + weight a (x+y) := by
  have hh := union_weight (encode a x) (encode a y)
  rw [← map_add] at hh
  exact hh

namespace Decomposes
variable (h : Decomposes 3 22 a b c)
include h

theorem no_seven_pair (he : EvenDyads a 8) (hx : rk x = 2) (hw : weight a x = 7)
    (hy : y ≠ 0) (hz : z ≠ 0) (heq : y+z = x)
    (hc : (active a y ∪ active a z).card ≤ 8) : False := by
  have h1 := active_weight a y z
  rw [heq] at h1
  have h2 : rk y * 3 ≤ weight a y := h.weight_ge y
  have h3 : rk z * 3 ≤ weight a z := h.weight_ge z
  have := rk_pos hy
  have := rk_pos hz
  have hl := he y
  have hr := he z
  have hn {v w : Test} (hv : rk v = 1) (hv' : weight a v = 3)
      (ht : rk w = 2) (ht' : weight a w = 6) (hu : v+w = x)
      (hc : (active a v ∪ active a w).card ≤ 8) : False := by
    have hu' : w+v = x := (add_comm _ _).trans hu
    have hh := h.atom_avoids hv ht hv' ht' (shared_block h.forward ht (hu'.symm ▸ hx)
      (by rw [← active_union_add,union_comm];exact hc))
    rw [card_union_of_disjoint hh] at hc
    unfold weight at *;omega
  by_cases hlt : weight a y < weight a z
  · exact hn (by omega) (by omega) (by omega) (by omega) heq hc
  exact hn (v := z) (w := y) (by omega) (by omega) (by omega) (by omega)
    ((add_comm _ _).trans heq) (by rw [union_comm];exact hc)

theorem no_seven_inside (hm : Globally Middle) (hx : rk x = 2)
    {d : Bool} {b' c'} (H : Oriented d a b' c') (hu : u ≠ 0)
    (hsub : active a x ⊆ silent b' (rulingSpace d u))
    (h8 : (silent b' (rulingSpace d u)).card = 8) :
    weight a x ≠ 7 := by
  intro hw
  obtain ⟨y,hy,hy',hz⟩ := third_point (H.interior_pencil hu hm h8) x
  have hh := active_compl hy
  rw [compl_compl] at hh
  refine h.no_seven_pair (h.middle_local (hm h.rotate) (hm h.rotate.rotate)).1 hx hw hy' hz
    (show y+(x+y)=x by rw [← add_assoc,add_comm y x,add_assoc,ZModModule.add_self,add_zero]) ?_
  rw [add_comm x,← active_union_add]
  exact (card_le_card (union_subset hh hsub)).trans_eq h8

end Decomposes
end Lemmata.MatmulRank23.Binary
