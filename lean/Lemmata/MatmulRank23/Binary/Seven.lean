module

public import Lemmata.MatmulRank23.Binary.LineCode

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Finset Module

variable {a b c : Labels} {d : Bool} {u : Vec}

theorem Code.full_detect {C : Code F₂ (Fin 22)} {s : Positions} (h : width C s = s.card)
    {w : Word} (hw : w ∈ perp C) (hs : ∀ j ∉ s, w j = 0) : w = 0 := by
  have he : puncture C s = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa [width,finrank_pi] using h
  have hz : Code.restrict F₂ s w ∈ perp (puncture C s) := by
    rintro _ ⟨x,hx,rfl⟩
    change Code.restrict F₂ s x ⬝ᵥ Code.restrict F₂ s w = 0
    rw [restricted_dot, sum_subset (subset_univ s) (by intro j _ hj; simp [hs j hj])]
    exact hw x hx
  funext j
  by_cases hj : j ∈ s
  · have hh := hz (Pi.single (⟨j,hj⟩ : s) 1) (by rw [he]; trivial)
    simpa [dotProduct,Pi.single_apply,Code.restrict] using hh
  · exact hs j hj

theorem silent_le_K (b : Labels) (T : Space) : T ≤ K b (silent b T) :=
  fun x hx => mem_K.mpr fun _ hj => mem_silent.mp hj x hx

theorem Oriented.varying (h : Oriented d a b c) (hu : u ≠ 0) {T : Space}
    (ht : T ≤ LinearMap.range (lineMap d u)) :
    3 * dim T ≤ width (rows (table d c)) (silent b T)ᶜ := by
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hu
  have hl := (h.pivot ((bits _).resolve_left hp)).paired (silent b T)
  have := line_width d b hu (silent b T)
  have : dim T ≤ dim (LinearMap.range (lineMap d u) ⊓ K b (silent b T)) :=
    Submodule.finrank_mono (le_inf ht (silent_le_K b T))
  omega

theorem Oriented.pencil (h : Oriented d a b c) (hu : u ≠ 0) {T : Space}
    (ht : T ≤ LinearMap.range (lineMap d u)) (hd : 2 ≤ dim T) :
    (silent b T).card + 7 ≤ 22 := by
  by_contra! hlt
  let s := (silent b T)ᶜ
  have hc : s.card ≤ 6 := by rw [show s = _ from rfl,card_compl,Fintype.card_fin]; omega
  have hh : 3 * dim T ≤ width (rows (table d c)) s := h.varying hu ht
  have := width_le_card (rows (table d c)) s
  have he : width (rows (table d c)) s = s.card := by omega
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hu
  have hp' : u p = 1 := (bits _).resolve_left hp
  have hs : s ⊆ (exterior d a u p)ᶜ := by
    intro l hl
    have hn := mem_compl.mp hl
    rw [mem_silent] at hn
    push Not at hn
    obtain ⟨x,hx,hxl⟩ := hn
    apply mem_compl.mpr
    intro ho
    obtain ⟨r,i,hi⟩ := (mem_filter.mp ho).2
    have hz := Code.full_detect he (h.relation hp' r i x (ht hx)) (by
      intro j hj
      have hj' : j ∈ silent b T := not_not.mp (mt mem_compl.mpr hj)
      exact mul_eq_zero_of_right _ (mem_silent.mp hj' x hx))
    exact mul_ne_zero hi hxl (congrFun hz l)
  have := (card_le_card hs).trans (h.delete hp').2
  omega

theorem Decomposes.pencil_seven (h : Decomposes 3 22 a b c) : PencilBound a 7 := by
  rintro _ ⟨d,u,hu,rfl⟩ T ht hd
  cases d
  · exact h.rotate.rotate.backward.pencil hu ht hd
  · exact h.rotate.orient.pencil hu ht hd

end Lemmata.MatmulRank23.Binary
