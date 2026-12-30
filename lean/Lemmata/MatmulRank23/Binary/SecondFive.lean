module

public import Lemmata.MatmulRank23.Binary.NineCrossing

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {l m : Vec} {o : Positions}

theorem Oriented.meet_four (h : Oriented d a b c) (hl : l ≠ 0) (hm : m ≠ 0) (hne : l ≠ m) :
    (silent c (rulingSpace (!d) l) ∩ silent c (rulingSpace (!d) m)).card ≤ 4 := by
  obtain ⟨r,hr,he⟩ := independent_rulings (d := !d) hl hm hne
  rw [Bool.not_not] at he
  refine le_trans (card_le_card ?_) (h.cycle.silent_le_four (line_rank d hr hr))
  intro i hi
  rw [← he,mem_silent]
  intro y hy
  obtain ⟨x,hx,z,hz,rfl⟩ := Submodule.mem_sup.mp hy
  rw [eval_add,mem_silent.mp (mem_inter.mp hi).1 x hx,mem_silent.mp (mem_inter.mp hi).2 z hz,add_zero]

theorem Oriented.extend_four (h : Oriented d a b c) (hp : u p = 1) (ho : o.card = 13)
    (hw : width (plane (projected d a u p)) o = 3)
    {w} (he : w ∈ puncture (plane (projected d a u p)) o) (hc : (support w).card = 4) :
    ∃ T s, ExactBlock d a b c u p T s 13 ∧ oᶜ ⊆ s ∧ (support w).image Subtype.val ⊆ s := by
  let D := puncture (plane (projected d a u p)) o
  let t := (support w)ᶜ
  have hh : w ∈ shorten D t :=
    mem_shorten.mpr ⟨he,fun j hj => by simpa [t] using hj⟩
  have hl := Submodule.finrank_eq_zero.not.mpr (show shorten D t ≠ ⊥ by
    intro hz; have : w = 0 := by simpa [hz] using hh
    simp [this,support] at hc)
  have hu : width D t + finrank F₂ (shorten D t) = 3 := (map_dim _ _).trans hw
  let s := (t.image Subtype.val)ᶜ
  refine ⟨_,s,h.thirteen_support hp ?_ ?_,compl_subset_compl.mpr ?_,?_⟩
  · rw [show s = _ from rfl,card_compl,Fintype.card_fin,card_image_of_injective _ Subtype.val_injective]
    rw [show t = _ from rfl,card_compl,Fintype.card_coe,ho,hc]
  · rw [show s = _ from rfl,compl_compl]
    exact (width_image _ o t).trans (show width D t ≤ 2 by omega)
  · rintro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact j.property
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  apply mem_compl.mpr
  intro hh
  obtain ⟨k,hk,hkj⟩ := mem_image.mp hh
  exact mem_compl.mp hk ((Subtype.ext hkj : k = j).symm ▸ hj)

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {T : Space} {l : Vec} {r : Axis}
namespace NinePair
variable (h : NinePair d a b c u p T s l r)
include h

theorem four_gives_wide {w} (hw : w ∈ puncture (plane (projected d a u p)) (movingSet d b u))
    (hc : (support w).card = 4) (hv : 3 ≤ width (rows (lost (!d) c l)) ((support w).image Subtype.val)) :
    WideThirteen := by
  obtain ⟨T',s',H,hh,ht⟩ := h.scheme.scheme.extend_four h.scheme.pivot h.outside h.width_three hw hc
  rcases (H.thirteen rfl).2 with he | ⟨hn,m,j,hm,hq⟩
  · exact ⟨_,_,_,_,_,_,_,_,H,he⟩
  have hm' : m ≠ 0 := fun e => one_ne_zero (hm.pivot.symm.trans (congrFun e j))
  obtain ⟨he,h9,hs⟩ := H.nine_pair hn hm hq
    (H.scheme.cycle.cycle.global h.bound) (H.scheme.cycle.global h.bound)
  rw [moving_eq,compl_compl] at hh
  have hc : l = m := by
    by_contra ht
    have := h.scheme.scheme.meet_four h.unit hm' ht
    rw [← h.same,← he,inter_self,h.size] at this
    omega
  subst m
  have := hv.trans (width_mono _ ht)
  omega

theorem five (hn : ¬ WideThirteen) :
    ∃ y : Vec, let g := group (onSet (lost d b u) (movingSet d b u)) y
    g.card = 5 ∧ g.image Subtype.val ⊆ sᶜ ∧
      3 ≤ width (rows (lost (!d) c l)) (g.image Subtype.val) := by
  obtain ⟨y,w,hw,ht,h1,h2,h3,h4⟩ := h.another
  have he : (support w).card = 5 := by
    by_contra hle
    exact hn (h.four_gives_wide hw (by omega) h4)
  have e : Exterior (lost d b u) (movingSet d b u) := by rw [moving_eq];exact ruling_exterior _ _ _
  have hh := (h.scheme.scheme.cycle.cycle.global (fun h => h.pencil_eight)).group_size h.scheme.unit e y
  rw [h.outside] at hh
  refine ⟨y,?_⟩
  dsimp only
  rw [← eq_of_subset_of_card_le ht (by omega)]
  exact ⟨he,h3,h4⟩
end NinePair

end Lemmata.MatmulRank23.Binary
