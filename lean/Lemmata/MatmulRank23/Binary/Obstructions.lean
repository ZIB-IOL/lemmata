module

public import Lemmata.MatmulRank23.Binary.SecondTriangle

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space} {v W : Positions}


theorem FirstTriangle.eight (h : FirstTriangle d a b c u p T s v x z) :
    (silent b (rulingSpace d u)).card = 8 := by
  have hh := h.three
  rw [moving_eq,← sdiff_eq_inter_compl] at hh
  have := card_sdiff_add_card_inter v (silent b (rulingSpace d u))
  have := card_le_card (inter_subset_right (s₁ := v) (s₂ := silent b (rulingSpace d u)))
  have := h.size
  have := h.exactBlock.inside_size
  omega

theorem exact_of_failure {m : ℕ} (hm : Globally (fun a => BlockFloor a 4 m))
    (hf : ¬Globally (fun a => BlockFloor a 4 (m+1))) :
    ∃ d a b c u p T s, ExactBlock d a b c u p T s m := by
  unfold Globally BlockFloor at hf
  push Not at hf
  obtain ⟨a,b,c,h,d,x,hx,T,ht,hd,hs⟩ := hf
  have hl := hm h d x hx T ht hd
  obtain ⟨u,v,p,hp,hv,he⟩ := block_line d hx
  have hu : u ≠ 0 := fun e => one_ne_zero (hp.symm.trans (congrFun e p))
  rw [he] at ht
  have hi : T ≤ block d (lineMap d u u) := fun _ hy =>
    (line_block hu).mpr ((line_block hv).mp (ht hy))
  have hc : (silent a T)ᶜ.card = m := by rw [card_compl,Fintype.card_fin];omega
  cases d
  · exact ⟨_,_,_,_,_,_,_,_,h.backward,hp,hm,hi,hd,rfl,hc⟩
  exact ⟨_,_,_,_,_,_,_,_,h.orient,hp,hm,hi,hd,rfl,hc⟩

open TensorRank

theorem rank_iff_cases :
    Tensor.rank (matmulTensor 3) ≤ 22 ↔
      (∃ d a b c u p T s, ExactBlock d a b c u p T s 13) ∨
      (∃ d a b c u p T s v x z, FirstTriangle d a b c u p T s v x z ∧
        (silent b (rulingSpace d u)).card = 8 ∧ (v ∩ movingSet d b u).card = 3) := by
  constructor
  · intro hr
    by_cases hf : Globally (fun a => BlockFloor a 4 14)
    · have hh : ¬Globally (fun a => BlockFloor a 4 (14+1)) :=
        fun h => (show ¬23 ≤ Tensor.rank (matmulTensor 3) by omega) (rank_of_fifteen h)
      obtain ⟨d,a,b,c,u,p,T,s,H⟩ := exact_of_failure hf hh
      obtain ⟨a',b',v,x,z,h⟩ := H.first
      exact Or.inr ⟨_,_,_,_,_,_,_,_,_,_,_,h,h.eight,h.three⟩
    exact Or.inl (exact_of_failure (m := 13) (fun h => h.block_thirteen) hf)
  have he {d a b c} (h : Oriented d a b c) : Tensor.rank (matmulTensor 3) ≤ 22 := by
    apply (Tensor.rank_le_iff _ _).mpr
    apply (rankLE_iff_decomposes 3 22).mpr
    cases d
    · exact ⟨_,_,_,h.reverse⟩
    exact ⟨_,_,_,h.direct⟩
  rintro (⟨_,_,_,_,_,_,_,_,h⟩ | ⟨_,_,_,_,_,_,_,_,_,_,_,h,_⟩)
  · exact he h.scheme
  exact he h.exactBlock.scheme

theorem rank_iff_pencil_physical :
    23 ≤ Tensor.rank (matmulTensor 3) ↔
      Globally (fun a => PencilBound a 10) ∧ Globally (fun a => PhysicalBound a 7) := by
  constructor
  · intro h
    have he {P} : Globally P := by
      intro a b c H
      have := (Tensor.rank_le_iff _ _).mpr ((rankLE_iff_decomposes 3 22).mpr ⟨_,_,_,H⟩)
      omega
    exact ⟨he (P := fun a => PencilBound a 10),he (P := fun a => PhysicalBound a 7)⟩
  rintro ⟨hp,hf⟩
  by_contra! h
  rcases rank_iff_cases.mp (by omega) with ⟨d,a,b,c,u,p,T,s,H⟩ | ⟨d,a,b,c,u,p,T,s,v,x,z,H,he,_⟩
  · have := H.scheme.global (pencil_iff_fourteen.mp hp) d _ (line_rank d H.unit H.unit) T H.inside H.many
    have hh := H.size
    rw [H.used,card_compl,Fintype.card_fin] at hh
    omega
  have hh := H.exactBlock.scheme.cycle.cycle.global hf _ ⟨d,u,H.exactBlock.unit,rfl⟩
  unfold rulingSpace at he
  omega

end Lemmata.MatmulRank23.Binary
