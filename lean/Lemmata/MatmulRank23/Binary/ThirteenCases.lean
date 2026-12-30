module

public import Lemmata.MatmulRank23.Binary.Coincidence

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {o : Positions}

theorem Oriented.thirteen_support (h : Oriented d a b c) (hp : u p = 1)
    (hs : s.card = 13) (hw : width (plane (projected d a u p)) sᶜ ≤ 2) :
    ExactBlock d a b c u p (onPositions d a u s) s 13 := by
  let L := onPositions d a u s
  have hu : u ≠ 0 := fun h => one_ne_zero (hp.symm.trans (congrFun h p))
  have hd : 4 ≤ dim L := by
    have hh := testing_dim a sᶜ (block d (lineMap d u u))
    rw [h.plane_testing hp hu] at hh
    have ht := block_dim d (lineMap d u u)
    rw [line_rank d hu hu] at ht
    unfold width at hw
    unfold L onPositions
    omega
  have he := h.global (fun H => H.block_thirteen) d _ (line_rank d hu hu) L inf_le_left hd
  refine ⟨h,hp,fun H => H.block_thirteen,inf_le_left,hd,?_,hs⟩
  symm
  apply eq_of_subset_of_card_le
  · intro k hk
    by_contra ht
    exact mem_compl.mp hk (mem_silent.mpr fun x hx => not_not.mp fun hn =>
      ht ((mem_onPositions.mp hx).2 (mem_filter.mpr ⟨mem_univ _,hn⟩)))
  rw [card_compl,Fintype.card_fin];unfold L at he;omega

theorem Oriented.extend_three (h : Oriented d a b c) (hp : u p = 1) (ho : o.card = 12)
    (hw : width (plane (projected d a u p)) o = 3)
    {w} (he : w ∈ puncture (plane (projected d a u p)) o) (hc : (support w).card = 3) :
    ∃ T s, ExactBlock d a b c u p T s 13 ∧ oᶜ ⊆ s := by
  let D := puncture (plane (projected d a u p)) o
  let t := (support w)ᶜ
  have hh : w ∈ shorten D t :=
    mem_shorten.mpr ⟨he,fun j hj => by simpa [t] using hj⟩
  have hl := Submodule.finrank_eq_zero.not.mpr (show shorten D t ≠ ⊥ by
    intro hz; have : w = 0 := by simpa [hz] using hh
    simp [this,support] at hc)
  have hu : width D t + finrank F₂ (shorten D t) = 3 := (map_dim _ _).trans hw
  let s := (t.image Subtype.val)ᶜ
  refine ⟨_,s,h.thirteen_support hp ?_ ?_,compl_subset_compl.mpr ?_⟩
  · rw [show s = _ from rfl,card_compl,Fintype.card_fin,card_image_of_injective _ Subtype.val_injective]
    rw [show t = _ from rfl,card_compl,Fintype.card_coe,ho,hc]
  · rw [show s = _ from rfl,compl_compl]
    exact (width_image _ o t).trans (show width D t ≤ 2 by omega)
  rintro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact j.property

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}

theorem Oriented.ten_support (h : Oriented d a b c) (hp : u p = 1) (hlt : (silent b (rulingSpace d u)).card = 10) :
    ∃ T s, ExactBlock d a b c u p T s 13 ∧ silent b (rulingSpace d u) ⊆ s := by
  have hf : BlockFloor a 4 13 := h.global fun H => H.block_thirteen
  let o := (silent b (rulingSpace d u))ᶜ
  have hu : u ≠ 0 := fun h => one_ne_zero (hp.symm.trans (congrFun h p))
  have hs : o.card = 12 := by
    have := (h.cycle.cycle.global (fun h => h.physical_ten)) _ ⟨d,u,hu,rfl⟩
    unfold o
    rw [card_compl,Fintype.card_fin];unfold rulingSpace at *;omega
  let m := projected d a u p
  let D := puncture (plane m) o
  have e : Exterior (lost d b u) o := ruling_exterior _ _ _
  have H := h.slice hp
  have P := h.pivot hp
  have hh : width (plane m) o = 3 := by
    have := h.width_floor hp hf (s := o) (by omega)
    have h1 := (e.cost H P).1.trans (e.cost H P).2
    unfold m;omega
  have ht : o.card ≤ width (plane m) o + 9 := by omega
  have hd : Stable (onSet (lost d b u) o) D := (e.tight H P ht).1
  by_contra! hex
  have hr : Round (onSet (lost d b u) o) D 4 := by
    apply hd.round
    · intro w hw hn
      have := h.exterior_min hp hf hh.le hw hn
      by_contra! hl
      obtain ⟨T,s,H,he⟩ := h.extend_three hp hs hh hw (by omega)
      exact hex T s H (by simpa [o] using he)
    intro x
    have := (h.cycle.cycle.global (fun h => h.pencil_eight)).group_size hu e x
    omega
  have he : finrank F₂ D = 3 := hh
  have heq := hr.eq hd (P.restrict_to e.off) (by rw [Fintype.card_coe,hs,he]) he.le
  exact h.no_rich hp (s := oᶜ) (by rw [card_compl,Fintype.card_fin,hs])
    (by rw [compl_compl]; exact hh.le) (e.rich H P ht heq)

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {l : Vec} {r : Axis}

theorem lost_zero_width : width (rows (lost d b u)) s = 0 ↔
    s ⊆ silent b (rulingSpace d u) := by
  rw [width,← rows_onSet,Submodule.finrank_eq_zero]
  have he (j) : j ∈ silent b (rulingSpace d u) ↔ ∀ i, lost d b u i j = 0 := by
    rw [← compl_compl (silent _ _),← moving_eq,movingSet,compl_compl,mem_group]
    exact ⟨fun h i => congrFun h i,fun h => funext h⟩
  constructor
  · intro h j hj
    apply (he j).mpr
    intro i
    have hh := row_mem (onSet (lost d b u) s) i
    rw [h,Submodule.mem_bot] at hh
    exact congrFun hh ⟨j,hj⟩
  intro h;apply eq_bot_iff.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact funext fun j => (he j).mp (h j.property) i

theorem Oriented.coincident_sub (h : Oriented d a b c) (hp : u p = 1) (hl : l ≠ 0)
    (hs : 9 ≤ s.card) (hb : s ⊆ silent b (rulingSpace d u))
    (hc : s ⊆ silent c (rulingSpace (!d) l)) : s.card = 9 := by
  have hu : u ≠ 0 := fun h => one_ne_zero (hp.symm.trans (congrFun h p))
  have hi := h.cycle.cycle.global (fun h => h.physical_ten) _ ⟨d,u,hu,rfl⟩
  by_contra hn
  exact hn (h.coincident hp hl hs hb hc (eq_of_subset_of_card_le hb
    (by unfold rulingSpace at *;omega))).1

theorem ExactBlock.nine_pair {T : Space} (h : ExactBlock d a b c u p T s 13)
    (hn : width (rows (table d c)) s = 7)
    (hl : Narrow (projected d a u p) s l r) (hc : width (rows (lost (!d) c l)) s = 1)
    (hb : PhysicalBound b 9) (he : PhysicalBound c 9) :
    silent b (rulingSpace d u) = silent c (rulingSpace (!d) l) ∧
      (silent b (rulingSpace d u)).card = 9 ∧ silent b (rulingSpace d u) ⊆ s := by
  obtain ⟨x,hx,t,hs,hm,ht,_,h1⟩ := h.narrow_bit hn hl hc
  have hu : l ≠ 0 := fun h => one_ne_zero (hl.pivot.symm.trans (congrFun h r))
  have h2 := hb _ ⟨d,u,h.unit,rfl⟩
  have h3 := he _ ⟨!d,l,hu,rfl⟩
  have hi : t.card ≤ 9 := h1.elim (fun h => (card_le_card h).trans h2) (fun h => (card_le_card h).trans h3)
  obtain ⟨v,hv,he,h4⟩ := (h.scheme.slice h.pivot).cell_miss hl hx
  rw [show column (table d c) l = lost (!d) c l from funext (column_lost d c l)] at h4
  have hvt : v ⊆ t := by rw [ht]; exact fun i hi => mem_filter.mpr ⟨hv hi,he i hi⟩
  have h5 := card_le_card hvt
  have h6 := eq_of_subset_of_card_le (lost_zero_width.mp (show width (rows (lost d b u)) v = 0 by omega))
    (h2.trans (by omega))
  have h7 := eq_of_subset_of_card_le (lost_zero_width.mp (show width (rows (lost (!d) c l)) v = 0 by omega))
    (h3.trans (by omega))
  rw [← h6,← h7]
  exact ⟨rfl,by omega,hv⟩

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {T : Space}

def HasTen : Prop :=
  ∃ d a b c u p T s, ExactBlock d a b c u p T s 13 ∧
    (silent b (rulingSpace d u)).card = 10 ∧ silent b (rulingSpace d u) ⊆ s

theorem no_ten (he : ¬ HasTen) : Globally (fun a => PhysicalBound a 9) := by
  rintro a b c h _ ⟨d,u,hu,rfl⟩
  have ht := h.physical_ten _ ⟨d,u,hu,rfl⟩
  by_contra! hh
  have hi : (silent a (rulingSpace d u)).card = 10 := by unfold rulingSpace;omega
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hu
  have hp := (bits _).resolve_left hp
  cases d
  · obtain ⟨T,s,H,hs⟩ := h.rotate.rotate.backward.ten_support hp hi
    exact he ⟨_,_,_,_,_,_,_,_,H,hi,hs⟩
  obtain ⟨T,s,H,hs⟩ := h.rotate.orient.ten_support hp hi
  exact he ⟨_,_,_,_,_,_,_,_,H,hi,hs⟩

theorem ExactBlock.at_ten (h : ExactBlock d a b c u p T s 13)
    (ht : (silent b (rulingSpace d u)).card = 10)
    (hs : silent b (rulingSpace d u) ⊆ s) :
    ∃ w ∈ rows (onSet (lost d b u) s), (support w).card = 3 ∧
      (∀ j : s, j ∈ support w ↔ j.val ∉ silent b (rulingSpace d u)) ∧
      (∀ i ∈ support w, ∀ j ∈ support w, ∀ x, forms a T s x i = forms a T s x j) ∧
      w ∈ perp (rows (onSet (table d c) s)) := by
  obtain ⟨_,w,hw,hc,he⟩ := h.small hs (by omega)
    (by rw [(h.thirteen rfl).1,lost_zero_width.mpr (Subset.refl _)];decide)
  exact ⟨w,hw,hc,he,h.triple hw hc⟩

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

open TensorRank

def SharedNine : Prop :=
  ∃ d a b c u p T s l r, ExactBlock d a b c u p T s 13 ∧
    Narrow (projected d a u p) s l r ∧ width (rows (table d c)) s = 7 ∧
    silent b (rulingSpace d u) = silent c (rulingSpace (!d) l) ∧
    (silent b (rulingSpace d u)).card = 9 ∧ silent b (rulingSpace d u) ⊆ s

def WideThirteen : Prop :=
  ∃ d a b c u p T s, ExactBlock d a b c u p T s 13 ∧
    width (rows (table d c)) s = 9

theorem rank_iff_three_cases :
    Tensor.rank (matmulTensor 3) ≤ 22 ↔
      HasTen ∨ (Globally (fun a => PhysicalBound a 9) ∧ (SharedNine ∨ WideThirteen)) := by
  rw [rank_iff_thirteen]
  constructor
  · rintro ⟨d,a,b,c,u,p,T,s,H⟩
    by_cases h : HasTen
    · exact .inl h
    have hp : Globally (fun a => PhysicalBound a 9) := no_ten h
    refine .inr ⟨hp,?_⟩
    rcases (H.thirteen rfl).2 with he | ⟨hn,l,r,hl,hw⟩
    · exact .inr ⟨_,_,_,_,_,_,_,_,H,he⟩
    exact .inl ⟨_,_,_,_,_,_,_,_,_,_,H,hl,hn,H.nine_pair hn hl hw
      (H.scheme.cycle.cycle.global hp) (H.scheme.cycle.global hp)⟩
  rintro (⟨_,_,_,_,_,_,_,_,H,_⟩ | ⟨_,⟨_,_,_,_,_,_,_,_,_,_,H,_⟩ | ⟨_,_,_,_,_,_,_,_,H,_⟩⟩)
  all_goals exact ⟨_,_,_,_,_,_,_,_,H⟩

end Lemmata.MatmulRank23.Binary
