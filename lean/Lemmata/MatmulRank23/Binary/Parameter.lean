module

public import Lemmata.MatmulRank23.Binary.Fibers

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Finset

/-- The parameter need only avoid the roots of the two binary quadratics. -/
structure Regular (t : Ext) : Prop where
  first : t*t ≠ t
  second : t*t + t ≠ 1

theorem regular_exists : ∃ t, Regular t := by
  classical
  obtain ⟨t,ht⟩ := exists_parameter
  by_cases h : t*t+t = 1
  · obtain ⟨u,hu⟩ := Infinite.exists_notMem_finset ({0,1,t,t+1} : Finset Ext)
    simp only [mem_insert, mem_singleton, not_or] at hu
    refine ⟨u,fun he => hu.2.1 (mul_left_cancel₀ hu.1 (he.trans (mul_one u).symm)),?_⟩
    intro he
    have hh : (u+t)*(u+t) = u+t := by
      rw [← pow_two,CharTwo.add_sq,pow_two,pow_two]
      have h' : u*u+t*t+(u+t) = 0 := by
        rw [add_add_add_comm, he,h,CharTwo.add_self_eq_zero]
      exact CharTwo.add_eq_zero.mp h'
    have hne : u+t ≠ 0 := CharTwo.add_eq_zero.not.mpr hu.2.2.1
    have h1 := mul_left_cancel₀ hne (hh.trans (mul_one _).symm)
    apply hu.2.2.2
    rw [← h1, add_left_comm, CharTwo.add_self_eq_zero, add_zero]
  · exact ⟨t,ht,h⟩

noncomputable abbrev inc := algebraMap F₂ Ext

theorem bits (x : F₂) : x = 0 ∨ x = 1 := by revert x; decide

theorem Regular.middle {t : Ext} (ht : Regular t) (u v w : F₂)
    (h : inc u + t * inc v + t*t * inc w = 0) : inc v = 0 := by
  have ht0 : t ≠ 0 := fun h => ht.first (by rw [h,zero_mul])
  have ht1 : t ≠ 1 := fun h => ht.first (by rw [h,one_mul])
  rcases bits v with hv|hv
  · simp [hv]
  exfalso
  rcases bits u with hu|hu <;> rcases bits w with hw|hw <;>
    simp only [hv,hu,hw,map_one,map_zero,mul_zero,mul_one,zero_add,add_zero] at h
  · exact ht0 h
  · exact ht.first (CharTwo.add_eq_zero.mp h).symm
  · exact ht1 (CharTwo.add_eq_zero.mp h).symm
  · apply ht.second
    rw [← CharTwo.add_eq_zero]
    rw [add_comm, add_comm (t*t), ← add_assoc]
    exact h

noncomputable def sample (x : Label) (t : Ext) (i : Axis) := inc (x 0 i) + t * inc (x 1 i)

theorem sample_ne {t : Ext} (ht : Regular t) {x : Label} (hx : x ≠ 0) :
    ∃ i, sample x t i ≠ 0 := by
  by_contra! h
  apply hx
  funext r i
  have hz : inc (x 1 i) = 0 := ht.middle (x 0 i) (x 1 i) 0 (by simpa [sample] using h i)
  have hz' := h i
  simp [sample,hz] at hz'
  fin_cases r
  · exact hz'
  · simpa using hz

theorem Regular.cross {t : Ext} (ht : Regular t) {x y : Label} {p i : Axis}
    (h : sample x t p * sample y t i + sample x t i * sample y t p = 0) :
    inc (x 1 p) * sample y t i + sample x t p * inc (y 1 i) +
      (inc (x 1 i) * sample y t p + sample x t i * inc (y 1 p)) = 0 := by
  let c (r s : Fin 2) := x r p * y s i + x r i * y s p
  have he : inc (c 0 0) + t * inc (c 1 0 + c 0 1) + t*t * inc (c 1 1) = 0 := by
    rw [← h]
    simp only [sample,c,map_mul,map_add]
    ring
  have hm := ht.middle _ _ _ he
  have h2 : (2 : Ext) = 0 := by rw [one_add_one_eq_two.symm]; exact CharTwo.add_self_eq_zero (1 : Ext)
  simp only [c,map_mul,map_add] at hm
  unfold sample
  calc
    _ = inc (x 1 p) * inc (y 0 i) + inc (x 1 i) * inc (y 0 p) +
        (inc (x 0 p) * inc (y 1 i) + inc (x 0 i) * inc (y 1 p)) +
        2*t*(inc (x 1 p)*inc (y 1 i)+inc (x 1 i)*inc (y 1 p)) := by ring
    _ = 0 := by rw [hm,h2]; simp

end Lemmata.MatmulRank23.Binary.Code
