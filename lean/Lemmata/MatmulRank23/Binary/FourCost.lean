module

public import Lemmata.MatmulRank23.Binary.Single

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} (h : Slice a b n q)

omit [Fintype I] [DecidableEq I] in
theorem moving_le (a : PlaneRows F₂ I) (t : Ext) :
    rows (moving (fun r => extend ∘ a r) t) ≤ rows (extend ∘ flat a) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.add_mem _ (row_mem (extend ∘ flat a) (0,i))
    (Submodule.smul_mem _ t (row_mem (extend ∘ flat a) (1,i)))

def Covered (C : Code F₂ I) (s : Finset I) : Prop :=
  ∀ j ∈ s, ∃ w ∈ shorten C sᶜ, w j ≠ 0

include h

theorem Slice.four_find {s : Finset I} (hs : width (plane a) sᶜ ≤ 2) :
    ∃ v ⊆ s, width (rows n) v + 3 + width (rows q) v ≤ v.card := by
  classical
  obtain ⟨t,ht⟩ := exists_parameter
  let M := rows (moving (fun r => extend ∘ a r) t)
  have he : width M sᶜ ≤ 2 := by
    refine le_trans (Submodule.finrank_mono (Submodule.map_mono (moving_le a t))) ?_
    rwa [puncture_dim]
  have hk : M ⊓ LinearMap.ker (restrict Ext sᶜ) ≠ ⊥ := by
    intro hz
    have hh := map_dim M (restrict Ext sᶜ)
    rw [hz,finrank_bot,Nat.add_zero] at hh
    have hm : finrank Ext M = 3 := h.full.moving_dim t
    change width M sᶜ = _ at hh
    omega
  obtain ⟨m,hm,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  let v := univ.filter (fun j => m j ≠ 0)
  refine ⟨v,?_,?_⟩
  · intro j hj
    by_contra hn
    exact (mem_filter.mp hj).2
      (congrFun (show restrict Ext sᶜ m = 0 from hm.2) ⟨j,mem_compl.mpr hn⟩)
  · rw [← puncture_dim,← puncture_dim]
    exact h.full.single_cost ht hm.1 hne (by simp [v])

theorem Slice.local_cost {s : Finset I} {k : ℕ}
    (hc : Covered (plane a) s)
    (hs : ∃ v ⊆ s, width (rows n) v + k + width (rows q) v ≤ v.card) :
    width (rows n) s + k + width (rows q) s ≤ s.card := by
  classical
  obtain ⟨v,hv,hd⟩ := hs
  let D := shorten (plane a) sᶜ
  let _ := Fintype.ofFinite D
  let m : D → I → F₂ := Subtype.val
  have hm (i : D) (j) (hj : j ∉ s) : m i j = 0 :=
    (mem_shorten.mp i.property).2 j (mem_compl.mpr hj)
  have he (j) (hj : j ∈ s) : ∃ i, m i j ≠ 0 := by
    obtain ⟨w,hw,hj'⟩ := hc j hj
    exact ⟨⟨w,hw⟩,hj'⟩
  have ho (i : D) (x) (hx : x ∈ rows n) : m i * x ∈ perp (rows q) := by
    intro y hy
    have hh := h.orthogonal (Submodule.mul_mem_mul i.property.1 hy) _ hx
    change x ⬝ᵥ (m i * y) = 0 at hh
    change y ⬝ᵥ (m i * x) = 0
    simpa [dotProduct,mul_comm,mul_left_comm,mul_assoc] using hh
  have := enlarge hv hm he ho
  omega

theorem Slice.four_cost {s : Finset I} (hs : width (plane a) sᶜ ≤ 2)
    (hc : Covered (plane a) s) :
    width (rows n) s + 3 + width (rows q) s ≤ s.card :=
  h.local_cost hc (h.four_find hs)

end Lemmata.MatmulRank23.Binary.Code
