module

public import Lemmata.MatmulRank23.Binary.CriticalWords

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {T : Space} {m : ℕ}

namespace ExactBlock
variable (h : ExactBlock d a b c u p T s m)
include h

theorem on_subset {x : Test} (hx : x ∈ T) : active a x ⊆ s := by
  rw [h.used];exact active_silent hx

theorem plane :
    width (Code.plane (projected d a u p)) sᶜ ≤ 2 ∧ Covered (Code.plane (projected d a u p)) s := by
  obtain ⟨hl,hr⟩ := h.scheme.block_support h.pivot h.unit h.inside
  rw [h.used,compl_compl]
  exact ⟨by have := h.many;omega,hr⟩

theorem thirteen (hm : m = 13) :
    width (rows (lost d b u)) s = 1 ∧ (width (rows (table d c)) s = 9 ∨
      width (rows (table d c)) s = 7 ∧ ∃ l r, Narrow (projected d a u p) s l r ∧
        width (rows (lost (!d) c l)) s = 1) := by
  have hh := h.size.trans hm
  have hb : PhysicalBound b 10 := h.scheme.cycle.cycle.global fun h => h.physical_ten
  have hc : PhysicalBound c 10 := h.scheme.cycle.global fun h => h.physical_ten
  have hq := h.scheme.lost_le_one h.pivot hc h.plane.1 h.plane.2 hh.le
  have he := hb.lost_positive (s := s) d h.unit (by omega)
  have H := h.scheme.slice h.pivot
  have hw := H.four_cost h.plane.1 h.plane.2
  refine ⟨by omega,or_iff_not_imp_left.mpr fun hn => ?_⟩
  obtain ⟨l,r,hl,_⟩ := H.narrow h.plane.1 (by omega)
  have hd := H.local_cost h.plane.2 (H.square_find hl)
  have hs := H.square_lower hl
  have hcol : column (table d c) l = lost (!d) c l := funext (column_lost d c l)
  rw [hcol] at hs
  have hl' : l ≠ 0 := fun e => one_ne_zero (hl.pivot.symm.trans (congrFun e r))
  have := hc.lost_positive (s := s) (!d) hl' (by omega)
  exact ⟨by omega,l,r,hl,by omega⟩

theorem middle (hm : m = 14) : Globally Middle :=
  middle_of_fourteen (hm ▸ h.bound : Globally (fun a => BlockFloor a 4 14))

theorem fourteen (hm : m = 14) :
    width (rows (lost d b u)) s = 2 ∧ width (rows (table d c)) s = 9 := by
  have hp : Globally (fun a => PencilBound a 10) :=
    pencil_iff_fourteen.mpr (hm ▸ h.bound : Globally (fun a => BlockFloor a 4 14))
  exact h.scheme.late_support h.pivot h.plane.1 h.plane.2 (h.size.trans hm)
    (h.scheme.cycle.cycle.global hp) (h.scheme.cycle.global hp)
end ExactBlock

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space}
namespace ExactBlock
variable (h : ExactBlock d a b c u p T s 14)
include h


theorem lost_small {t : Positions} (ht : t ⊆ s)
    (hw : width (rows (lost d b u)) t ≤ 1) : t.card ≤ 11 := by
  by_contra! hh
  have := h.small ht (by omega) (by rw [(h.fourteen rfl).1];omega)
  omega

theorem line_share {t v : Positions} (ht : t ⊆ s) (hv : v ⊆ s)
    (hx : width (rows (lost d b u)) t ≤ 1) (hy : width (rows (lost d b u)) v ≤ 1)
    (hc : 12 ≤ (t ∪ v).card) : t ∩ v ⊆ silent b (rulingSpace d u) := by
  let R := rulingSpace d u
  have ht' : t ⊆ silent b (R ⊓ K b t) := (subset_silent _ _).trans (silent_anti inf_le_right)
  have hv' : v ⊆ silent b (R ⊓ K b v) := (subset_silent _ _).trans (silent_anti inf_le_right)
  have hd : 2 ≤ dim (R ⊓ K b t) := by have := line_width d b h.unit t; unfold R rulingSpace;omega
  have he : 2 ≤ dim (R ⊓ K b v) := by have := line_width d b h.unit v; unfold R rulingSpace;omega
  intro i hi
  by_contra hn
  obtain ⟨hl,hr⟩ := mem_inter.mp hi
  have hh := same_pencil (show Ruling R from ⟨d,u,h.unit,rfl⟩)
    inf_le_left inf_le_left hd he hn (ht' hl) (hv' hr)
  have hb : R ⊓ K b (t ∪ v) = R ⊓ K b t := by
    rw [K_union,← inf_assoc,hh,inf_assoc,inf_idem]
  have hu := line_width d b h.unit (t ∪ v)
  change _ + dim (R ⊓ K b (t ∪ v)) = 3 at hu
  rw [hb] at hu
  have := h.lost_small (union_subset ht hv) (by omega)
  omega

theorem eight_low (hx : x ∈ T) (hr : rk x = 2) (hw : weight a x = 8) :
    width (rows (lost d b u)) (active a x) ≤ 1 := by
  have := h.scheme.eight_excess (h.middle rfl) hr hw
  have := h.scheme.block_line_eq h.unit hr (h.inside hx)
  omega

theorem separate (hx : x ∈ T) (hy : y ∈ T) (hr : rk x = 2) (ht : rk y = 2)
    (hw : weight a x = 8) (hv : weight a y = 8) (he : 8 ≤ weight a (x+y)) :
    active a x ∩ active a y ⊆ silent b (rulingSpace d u) :=
  h.line_share (h.on_subset hx) (h.on_subset hy) (h.eight_low hx hr hw)
    (h.eight_low hy ht hv) (by have := active_weight a x y;omega)

end ExactBlock

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space}
namespace ExactBlock
variable (h : ExactBlock d a b c u p T s 14)
include h


theorem inside_size : (silent b (rulingSpace d u)).card ≤ 8 :=
  h.scheme.cycle.cycle.global (middle_physical (h.middle rfl)) _ ⟨_,_,h.unit,rfl⟩

theorem three_outside (hf : (silent b (rulingSpace d u)).card = 8) (hx : x ∈ T)
    (hc : (active a x \ silent b (rulingSpace d u)).card ≤ 2) :
    active a x ⊆ silent b (rulingSpace d u) := by
  let q := lost d b u
  let n := table d c
  let t := active a x \ silent b (rulingSpace d u)
  have he (i) (hi : i ∈ t) : Code.point q i ≠ 0 :=
    mem_movingSet.mp (by rw [moving_eq];exact mem_compl.mpr (mem_sdiff.mp hi).2)
  have hn : Covers n := fun i => h.scheme.table_cover univ ⟨i,mem_univ i⟩
  have hd : DistinctOn n t := by
    intro i hi j hj hh
    by_contra hij
    have hc' : c i = c j := table_eq _ hh
    by_cases hq : Code.point q j = Code.point q i
    · have hl := moving_drop hq (he _ hj)
      have hm := (h.scheme.flip hij hc').cycle.cycle.global (middle_physical (h.middle rfl))
        _ (show Ruling (rulingSpace d u) from ⟨_,_,h.unit,rfl⟩)
      rw [moving_eq,moving_eq,card_compl,card_compl,Fintype.card_fin,hf] at hl
      omega
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hq
    have ht (l : Axis) : support (encode a x * q l) ⊆ t := by
      intro r hr
      have hh := mem_support.mp hr
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,left_ne_zero_of_mul hh⟩,?_⟩
      intro hy
      exact right_ne_zero_of_mul hh ((ruling_exterior d u b).off r (by simpa) l)
    have hu : t = {i,j} := (eq_of_subset_of_card_le (show ({i,j} : Positions) ⊆ t from insert_subset hi (singleton_subset_iff.mpr hj))
      (by change t.card ≤ 2 at hc;simpa [hij] using hc)).symm
    have hz : encode a x * q k ∈ perp (rows n) := by
      apply (h.scheme.slice h.pivot).orthogonal
      apply Submodule.mul_mem_mul _ (row_mem _ _)
      rw [← h.scheme.plane_code h.pivot h.unit]
      exact ⟨x,h.inside hx,rfl⟩
    have hb (l) := mem_perp.mp hz _ (row_mem n l)
    obtain ⟨l,hl⟩ := hn i
    have hs (r) (hr : r ∈ t) : encode a x r = 1 :=
      (bits _).resolve_left (mem_filter.mp (mem_sdiff.mp hr).1).2
    have ha := hb l
    rw [dotProduct,← sum_subset (subset_univ t) (by
      intro r _ hr;exact mul_eq_zero_of_right _ (not_not.mp fun ht' => hr (ht k (mem_support.mpr ht'))))] at ha
    rw [hu,sum_pair hij,Pi.mul_apply,Pi.mul_apply,hs i hi,hs j hj,← hh l,one_mul,one_mul] at ha
    exact hk (mul_left_cancel₀ hl (CharTwo.add_eq_zero.mp ha).symm)
  intro i hi
  by_contra hz
  obtain ⟨k,hk⟩ := Function.ne_iff.mp (he i (mem_sdiff.mpr ⟨hi,hz⟩))
  have hm : encode a x * q k ∈ perp (rows n) := by
    apply (h.scheme.slice h.pivot).orthogonal
    apply Submodule.mul_mem_mul _ (row_mem _ _)
    rw [← h.scheme.plane_code h.pivot h.unit]
    exact ⟨x,h.inside hx,rfl⟩
  have ht : support (encode a x * q k) ⊆ t := by
    intro r hr
    have hh := mem_support.mp hr
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,left_ne_zero_of_mul hh⟩,?_⟩
    intro hy
    exact right_ne_zero_of_mul hh ((ruling_exterior d u b).off r (by simpa) k)
  exact mul_ne_zero (show encode a x i ≠ 0 from (mem_filter.mp hi).2) (show q k i ≠ 0 from hk)
    (congrFun (no_tiny hn hd hm ht ((card_le_card ht).trans hc)) i)

end ExactBlock

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space}

theorem three_sets {F X Y Z : Positions} (hs : s.card = 14) (hf : F.card ≤ 8)
    (hx : X ⊆ s) (hy : Y ⊆ s) (hz : Z ⊆ s)
    (u : 12 ≤ (Y ∪ Z).card) (v : 12 ≤ (X ∪ Z).card)
    (w : 12 ≤ (X ∪ Y).card) (hxy : X ∩ Y ⊆ F) (hyz : Y ∩ Z ⊆ F) (hxz : X ∩ Z ⊆ F) :
    F.card = 8 ∧ (X \ F).card = 2 := by
  have he {A B C : Positions} (ha : A ⊆ s) (hb : B ⊆ s) (hc : C ⊆ s)
      (hu : 12 ≤ (B ∪ C).card) (hab : A ∩ B ⊆ F) (hac : A ∩ C ⊆ F) : (A \ F).card ≤ 2 := by
    have hh : A \ F ⊆ s \ (B ∪ C) := by
      intro i hi
      obtain ⟨hi,hj⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨ha hi,fun h => hj ((mem_union.mp h).elim
        (fun h => hab (mem_inter.mpr ⟨hi,h⟩)) (fun h => hac (mem_inter.mpr ⟨hi,h⟩)))⟩
    have := card_le_card hh
    rw [card_sdiff_of_subset (union_subset hb hc)] at this
    omega
  have ha := he hx hy hz u hxy hxz
  have hb := he hy hx hz v (by rwa [inter_comm]) hyz
  have hh : X ∪ Y ⊆ F ∪ (X \ F) ∪ (Y \ F) := by
    intro i hi
    simp only [mem_union,mem_sdiff] at *
    tauto
  have := (card_le_card hh).trans (card_union_le _ _)
  have := card_union_le F (X \ F)
  omega

theorem ExactBlock.no_three (h : ExactBlock d a b c u p T s 14)
    (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
    (rx : rk x = 2) (ry : rk y = 2) (rz : rk z = 2)
    (wx : weight a x = 8) (wy : weight a y = 8) (wz : weight a z = 8)
    (wxy : 8 ≤ weight a (x+y)) (wyz : 8 ≤ weight a (y+z)) (wxz : 8 ≤ weight a (x+z)) : False := by
  have hu := three_sets h.size h.inside_size (h.on_subset hx) (h.on_subset hy) (h.on_subset hz)
    (by have := active_weight a y z;omega) (by have := active_weight a x z;omega)
    (by have := active_weight a x y;omega)
    (h.separate hx hy rx ry wx wy wxy) (h.separate hy hz ry rz wy wz wyz) (h.separate hx hz rx rz wx wz wxz)
  have := h.three_outside hu.1 hx hu.2.le
  rw [sdiff_eq_empty_iff_subset.mpr this,card_empty] at hu
  omega

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space}
namespace ExactBlock
variable (h : ExactBlock d a b c u p T s 14)
include h


theorem mixed (hx : x ∈ T) (hz : z ∈ T) (rx : rk x = 2) (rz : rk z = 2)
    (wx : weight a x = 8) (wz : weight a z = 6) (hxz : 8 ≤ weight a (x+z)) :
    let t := active a x ∪ active a z
    t.card = 11 ∧ width (rows (lost d b u)) t ≤ 1 ∧
    ∃ w ∈ rows (onSet (lost d b u) s), (support w).card = 3 ∧ ∀ j : s, j ∈ support w ↔ j.val ∉ t := by
  intro t
  have hw : width (rows (lost d b u)) (active a z) = 0 := by
    have := h.scheme.block_line_eq h.unit rz (h.inside hz)
    have := (rowsOn b (active a z)).rank_le_card_height
    rw [Fintype.card_coe] at this
    unfold weight at wz;omega
  have hl : width (rows (lost d b u)) t ≤ 1 := (width_union _ _ _).trans
    (by rw [hw,add_zero];exact h.eight_low hx rx wx)
  have he : t ⊆ s := union_subset (h.on_subset hx) (h.on_subset hz)
  have hh : 11 ≤ t.card := by have := active_weight a x z;unfold t;omega
  exact ⟨le_antisymm (h.lost_small he hl) hh,hl,
    (h.small he (by omega) (by rw [(h.fourteen rfl).1];omega)).2⟩

theorem two_triples (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
    (rx : rk x = 2) (ry : rk y = 2) (rz : rk z = 2)
    (wx : weight a x = 8) (wy : weight a y = 8) (wz : weight a z = 6)
    (wxy : 8 ≤ weight a (x+y)) (wyz : 8 ≤ weight a (y+z)) (wxz : 8 ≤ weight a (x+z)) :
    (silent b (rulingSpace d u)).card = 8 ∧
    ∃ w ∈ rows (onSet (lost d b u) s), ∃ v ∈ rows (onSet (lost d b u) s),
      (support w).card = 3 ∧ (support v).card = 3 ∧ Disjoint (support w) (support v) := by
  let X := active a x ∪ active a z
  let Y := active a y ∪ active a z
  obtain ⟨hx',hxw,w,hw,hc,he⟩ := h.mixed hx hz rx rz wx wz wxz
  obtain ⟨hy',hyw,v,hv,hd,hf⟩ := h.mixed hy hz ry rz wy wz wyz
  have hxs : X ⊆ s := union_subset (h.on_subset hx) (h.on_subset hz)
  have hys : Y ⊆ s := union_subset (h.on_subset hy) (h.on_subset hz)
  have hu : 12 ≤ (X ∪ Y).card := by
    refine le_trans ?_ (card_le_card (union_subset_union
      (show active a x ⊆ X from subset_union_left) (show active a y ⊆ Y from subset_union_left)))
    have := active_weight a x y;omega
  have hb := card_le_card (h.line_share hxs hys hxw hyw hu)
  have ht := card_union_add_card_inter X Y
  have hh := union_subset hxs hys
  have hs := card_le_card hh
  have hm := h.inside_size
  have := h.size
  change X.card = 11 at hx'
  change Y.card = 11 at hy'
  have hu' := eq_of_subset_of_card_le hh (by omega)
  refine ⟨by omega,w,hw,v,hv,hc,hd,disjoint_left.mpr ?_⟩
  intro j hj hk
  have h1 := (he j).mp hj
  have h2 := (hf j).mp hk
  exact (mem_union.mp (hu'.ge j.property)).elim h1 h2

end ExactBlock

end Lemmata.MatmulRank23.Binary
