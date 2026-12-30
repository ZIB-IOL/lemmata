module

public import Lemmata.MatmulRank23.Binary.Eleven

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Finset Module

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}

def rulingSpace (d : Bool) (u : Vec) : Space := LinearMap.range (lineMap d u)

theorem ruling_exterior (d : Bool) (u : Vec) (b : Labels) :
    Exterior (lost d b u) (silent b (rulingSpace d u))ᶜ := by
  constructor
  · intro j
    by_contra! h
    apply mem_compl.mp j.property
    apply mem_silent.mpr
    rintro _ ⟨v,rfl⟩
    change encode b (lineMap d u v) j.val = 0
    rw [line_eval,Finset.sum_apply]
    apply sum_eq_zero
    intro i _
    exact mul_eq_zero_of_right _ (h i)
  · intro j hj i
    have hh : j ∈ silent b (rulingSpace d u) := by simpa using hj
    have hw : lost d b u i ∈ (rulingSpace d u).map (encode b) := by
      rw [rulingSpace,line_code]
      exact row_mem _ i
    obtain ⟨x,hx,he⟩ := hw
    rw [← he]
    exact mem_silent.mp hh _ hx

theorem PencilBound.shortening {m : ℕ} (h : PencilBound b m) (hu : u ≠ 0)
    (hs : width (rows (lost d b u)) s ≤ 1) : s.card + m ≤ 22 := by
  have he := line_width d b hu s
  have hh := h _ ⟨d,u,hu,rfl⟩ _ inf_le_left (show 2 ≤ dim (rulingSpace d u ⊓ K b s) by
    unfold rulingSpace; omega)
  have hc : s ⊆ silent b (rulingSpace d u ⊓ K b s) :=
    (subset_silent _ _).trans (silent_anti inf_le_right)
  exact (Nat.add_le_add_right (card_le_card hc) _).trans hh

theorem PencilBound.group_size {m : ℕ} (h : PencilBound b m) (hu : u ≠ 0)
    (e : Exterior (lost d b u) s) (x : Vec) :
    (group (onSet (lost d b u) s) x).card + m ≤ s.card := by
  let q := lost d b u
  let g := group (onSet q s) x
  let t := g.image Subtype.val
  let v : (sᶜ ∪ t : Positions) → F₂ := fun i => if i.val ∈ s then 1 else 0
  have hl : puncture (rows q) (sᶜ ∪ t) ≤ Submodule.span F₂ {v} := by
    rw [← rows_onSet]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have he : onSet q (sᶜ ∪ t) i = x i • v := by
      funext j
      change q i j.val = x i * v j
      by_cases hj : j.val ∈ s
      · have ht := (mem_union.mp j.property).resolve_left (fun hm => mem_compl.mp hm hj)
        obtain ⟨k,hk,hk'⟩ := mem_image.mp ht
        simp only [v,k.property,ite_true,mul_one,← hk']
        exact congrFun (mem_group.mp hk) i
      · simp [v,hj,q,e.off _ hj]
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hw : width (rows q) (sᶜ ∪ t) ≤ 1 :=
    (Submodule.finrank_mono hl).trans (by
      by_cases hv : v = 0
      · rw [hv,Submodule.span_zero_singleton,finrank_bot]; decide
      · exact (finrank_span_singleton hv).le)
  have hh := h.shortening hu hw
  have hd : Disjoint sᶜ t := by
    apply disjoint_left.mpr
    intro j hj hj'
    obtain ⟨k,_,rfl⟩ := mem_image.mp hj'
    exact mem_compl.mp hj k.property
  have he : t.card = g.card := card_image_of_injective g Subtype.val_injective
  rw [card_union_of_disjoint hd,he] at hh
  have := card_compl_add_card s
  rw [Fintype.card_fin] at this
  change g.card + m ≤ _
  omega

end Lemmata.MatmulRank23.Binary
