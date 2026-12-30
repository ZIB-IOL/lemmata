module

public import Lemmata.MatmulRank23.Binary.MovingCost

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {k I : Type} [Field k] [CharP k 2] [Fintype I] {a b : PlaneRows k I}
    {n : Axis × Axis → I → k} {Q : Code k I} (h : Full a b n Q)

include h in
theorem Full.single_cost {t : k} (ht : t*t ≠ t) {m : I → k} (hm : m ∈ rows (moving a t))
    (hne : m ≠ 0) {s : Finset I} (hs : ∀ j, j ∈ s ↔ m j ≠ 0) :
    width (rows n) s + 3 + width Q s ≤ s.card := by
  let W := rows (vanishing b t) ⊔ Q
  let L := LinearMap.mulLeft k m
  have hw : W ⊓ LinearMap.ker L ≤ Q ⊓ LinearMap.ker (restrict k s) := by
    intro w hw
    have hz : m * w = 0 := hw.2
    refine ⟨h.single_kernel ht hm hne hw.1 hz,LinearMap.mem_ker.mpr ?_⟩
    funext j
    exact (mul_eq_zero.mp (show m j.val * w j.val = 0 from congrFun hz j.val)).resolve_left
      ((hs _).mp j.property)
  have he : width (W.map L) s = finrank k (W.map L) := by
    apply width_exact
    rintro _ ⟨w,_,rfl⟩ hz
    funext j
    by_cases hj : j ∈ s
    · exact hz j hj
    · have h0 := not_not.mp (mt (hs j).mpr hj)
      exact mul_eq_zero_of_left h0 _
  have ho : puncture (W.map L) s ≤ perp (puncture (rows n) s) := by
    rintro _ ⟨_,⟨w,hw',rfl⟩,rfl⟩ _ ⟨x,hx,rfl⟩
    change restrict k s x ⬝ᵥ restrict k s (m * w) = 0
    rw [restricted_dot,sum_subset (subset_univ s) (by
      intro j _ hj
      simp [not_not.mp (mt (hs j).mpr hj)])]
    change x ⬝ᵥ (m * w) = 0
    rw [dotProduct_comm]
    exact h.orthogonal t hx _ (Submodule.mul_mem_mul hm hw')
  have := Submodule.finrank_mono hw
  have := Submodule.finrank_mono ho
  have hd := perp_dim (puncture (rows n) s)
  rw [Fintype.card_coe] at hd
  have := map_dim W L
  have := map_dim Q (restrict k s)
  have : finrank k W = 3 + finrank k Q := h.second_dim t
  unfold width puncture at *
  omega

end Lemmata.MatmulRank23.Binary.Code
