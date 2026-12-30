module

public import Lemmata.MatmulRank23.Binary.Unconfined

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I]

noncomputable def charge (C : Code F₂ I) (s : Finset I) := s.card - width C s

theorem charge_union [DecidableEq I] (C : Code F₂ I) {s t : Finset I} (hd : Disjoint s t) :
    charge C s + charge C t ≤ charge C (s ∪ t) := by
  unfold charge
  rw [card_union_of_disjoint hd]
  have := width_union C s t
  have := width_le_card C s
  have := width_le_card C t
  omega

theorem charge_mono (C : Code F₂ I) {s t : Finset I} (hst : s ⊆ t) :
    charge C s ≤ charge C t := by
  classical
  have hh := charge_union C (show Disjoint s (t \ s) from disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi)
  rw [union_sdiff_of_subset hst] at hh
  omega

omit [Fintype I] in
theorem rows_sub_inputs (b : PlaneRows F₂ I) (q : Axis → I → F₂) :
    rows q ≤ rows (inputs b q) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact row_mem _ (Sum.inr j)

variable {A : Type} [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
include h


theorem ArrayData.patch_cost {x : Cell} (hx : x ≠ 0) :
    width (rows (inputs b q)) (patch g x) ≤ charge (baseCode g b n) (patch g x) := by
  apply Nat.le_sub_of_add_le
  apply width_orthogonal
  intro z hz y hy
  let s := patch g x
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hx
  obtain ⟨t,ht⟩ := Function.ne_iff.mp hr
  have h1 : x r t = 1 := (bits _).resolve_left ht
  have hm := h.split x _ hy
  have he : g r t * mask s y = mask s y := by
    funext j
    by_cases hj : j ∈ s
    · have h2 : g r t j = 1 := (congrFun (congrFun (mem_filter.mp hj).2 r) t).trans h1
      simp [h2]
    · simp [mask,hj]
  have hh : mask s y ⬝ᵥ z = 0 := by
    rw [← he]
    apply dot_zero_rows _ hz
    rintro (⟨a,j⟩|j)
    · change (g r t * mask s y) ⬝ᵥ b a j = 0
      simpa [dotProduct,mul_right_comm] using h.bottom hm r a t j
    · exact mem_perp.mp (h.le_relations (row_mem q j)) _
        (Submodule.mul_mem_mul (row_mem _ (r,t)) hm.1)
  rw [dotProduct,← sum_subset (subset_univ s) (by intro j _ hj; simp [mask,hj])] at hh
  exact (sum_congr rfl fun j hj => by simp [mask,s,hj]).trans hh

end Lemmata.MatmulRank23.Binary.Code
