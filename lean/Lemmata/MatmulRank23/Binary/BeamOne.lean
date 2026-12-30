module

public import Lemmata.MatmulRank23.Binary.SplitCount

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

theorem beam_ne {A : Type} {v : Pair} {z : A → F₂} (hv : v ≠ 0) (hz : z ≠ 0) :
    beam v z ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
  exact fun he => mul_ne_zero hi hj (congrFun he (i,j))

theorem beam_inj {A : Type} {v w : Pair} {x y : A → F₂} (hv : v ≠ 0) (hx : x ≠ 0)
    (he : beam v x = beam w y) : v = w ∧ x = y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  have ha := (bits _).resolve_left (show v i ≠ 0 from hi)
  have hb := (bits _).resolve_left (show x j ≠ 0 from hj)
  have h (r l) : v r * x l = w r * y l := congrFun he (r,l)
  have hn : w i * y j ≠ 0 := by rw [← h,ha,hb]; simp
  have hc := (bits _).resolve_left (left_ne_zero_of_mul hn)
  have hd := (bits _).resolve_left (right_ne_zero_of_mul hn)
  exact ⟨funext fun r => by simpa [hb,hd] using h r j,
    funext fun l => by simpa [ha,hc] using h i l⟩

theorem ray_exists {x : Cell} (hx : x ≠ 0) : ∃ t, ray x t ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  obtain ⟨t,ht⟩ := Function.ne_iff.mp hi
  exact ⟨t,fun he => ht (congrFun he i)⟩

theorem kind_of_rays (x : Cell) (i : Axis) (hx : x ≠ 0)
    (he : ∀ t, ray x t ≠ 0 → ray x t = dir i) : kind x = rowKind i := by
  revert he hx i x; decide

variable {I : Type} [Fintype I] {g : Grid I} {q : Axis → I → F₂}

theorem lit_iff {j} : j ∈ lit q ↔ atPos q j ≠ 0 :=
  (mem_filter.trans (and_iff_right (mem_univ _))).trans Function.ne_iff.symm

theorem single_row (hc : ∀ i ∈ lit q, cell g i ≠ 0) (hn : (lit q).Nonempty)
    (hd : finrank F₂ (beams g q univ) ≤ 1) :
    ∃ r : Axis, ∃ v, ∀ i ∈ lit q, kind (cell g i) = rowKind r ∧ atPos q i = v := by
  obtain ⟨j,hj⟩ := hn
  obtain ⟨t,ht⟩ := ray_exists (hc j hj)
  obtain ⟨r,hr⟩ := dirs _ ht
  refine ⟨r,atPos q j,?_⟩
  intro i hi
  have he (l) (hl : ray (cell g i) l ≠ 0) :
      ray (cell g i) l = dir r ∧ atPos q i = atPos q j := by
    rw [hr]
    exact beam_inj hl (lit_iff.mp hi)
      (unique_word hd (beam_mem g q (mem_univ i) l) (beam_mem g q (mem_univ j) t)
        (beam_ne hl (lit_iff.mp hi)) (beam_ne ht (lit_iff.mp hj)))
  obtain ⟨l,hl⟩ := ray_exists (hc i hi)
  exact ⟨kind_of_rays _ _ (hc i hi) (fun a ha => (he a ha).1),(he l hl).2⟩

end Lemmata.MatmulRank23.Binary.Code
