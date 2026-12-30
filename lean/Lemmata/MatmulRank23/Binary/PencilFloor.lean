module

public import Lemmata.MatmulRank23.Binary.SevenCut

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {T : Space}

theorem Oriented.pencil_width (h : Oriented d a b c) (hp : u p = 1)
    (ht : T ≤ LinearMap.range (lineMap d u)) :
    let s := (silent b T)ᶜ
    width (plane (projected d a u p)) s + width (rows (table d c)) s ≤ s.card := by
  classical
  intro s
  let f (x : T) := encode b x
  let m := flat (projected d a u p)
  let N := rows (table d c)
  have hc : Covers (onSet f s) := by
    intro i
    have hh := mem_compl.mp i.property
    rw [mem_silent] at hh
    push Not at hh
    obtain ⟨x,hx,he⟩ := hh
    exact ⟨⟨x,hx⟩,he⟩
  have he : rows (onSet m s) * rows (onSet f s) ≤ perp (puncture N s) := by
    rw [rows_product]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨⟨r,i⟩,x⟩,rfl⟩ _ ⟨w,hw,rfl⟩
    change Code.restrict F₂ s w ⬝ᵥ Code.restrict F₂ s (projected d a u p r i * f x) = 0
    rw [restricted_dot,sum_subset (subset_univ s) (by
      intro j _ hj
      have hh : j ∈ silent b T := not_not.mp (mt mem_compl.mpr hj)
      have hz : f x j = 0 := mem_silent.mp hh _ x.property
      simp [hz])]
    exact mem_perp.mp (h.relation hp r i x (ht x.property)) _ hw
  rw [mul_comm,rows_onSet m] at he
  let _ := Fintype.ofFinite T
  have hh := (hc.product (puncture (rows m) s)).trans (Submodule.finrank_mono he)
  have ht := perp_dim (puncture N s)
  rw [Fintype.card_coe] at ht
  exact (Nat.add_le_add_right hh _).trans_eq ht

theorem Oriented.pencil_eight (h : Oriented d a b c) (hu : u ≠ 0)
    (ht : T ≤ LinearMap.range (lineMap d u)) (hd : 2 ≤ dim T) :
    (silent b T).card + 8 ≤ 22 := by
  by_contra! hlt
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hu
  have hp := (bits _).resolve_left hp
  let s := (silent b T)ᶜ
  have hc : s.card = 7 := by
    have := h.pencil hu ht hd
    rw [show s = _ from rfl,card_compl,Fintype.card_fin]; omega
  have hh : 3 * dim T ≤ width (rows (table d c)) s := h.varying hu ht
  have hl := h.pencil_width hp ht
  dsimp only at hl
  have hw : width (plane (projected d a u p)) s ≤ 1 := by unfold s at *; omega
  unfold width at hw
  rw [← h.plane_testing hp hu] at hw
  obtain ⟨x,hx,hs⟩ := Oriented.in_zone hp hu hw
  have := card_le_card hs
  exact PointCut.no_one ⟨h,hp,hx,by omega⟩

theorem Decomposes.pencil_eight (h : Decomposes 3 22 a b c) : PencilBound a 8 := by
  rintro _ ⟨d,u,hu,rfl⟩ T ht hd
  cases d
  · exact h.rotate.rotate.backward.pencil_eight hu ht hd
  · exact h.rotate.orient.pencil_eight hu ht hd

end Lemmata.MatmulRank23.Binary
