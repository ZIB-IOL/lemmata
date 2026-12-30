module

public import Lemmata.MatmulRank23.Binary.Rows

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)



omit [Fintype A] [DecidableEq I] in
theorem extra_zero {x : Cell} (hp : ∀ i ∈ slot g x, i ∉ lit q) :
    ∀ c ∈ secondSpace g b q x, extraMap c = 0 := by
  suffices hh : secondSpace g b q x ≤ LinearMap.ker extraMap from fun _ hc => hh hc
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact not_not.mp (mt lit_iff.mpr (hp i i.property))

theorem zero_off_slot {x : Cell} {C : Code F₂ I} (hs : SplitBy g C)
    (hl : ¬localized C (slot g x)) {j : I} (hj : j ∈ slot g x) {w} (hw : w ∈ C) : w j = 0 := by
  by_contra hn
  have hh : mask (slot g x) w ∈ C := by rw [slot,flip_patch]; exact hs _ _ hw
  apply hl
  refine ⟨_,hh,fun he => hn ?_,fun i hi => ?_⟩
  · simpa only [mask,ite_eq_left hj,Pi.zero_apply] using congrFun he j
  · by_contra hi'
    exact mem_support.mp hi (by simp only [mask,ite_eq_right hi'])

include h

theorem ArrayData.slot_normal {x : Cell} (hx : x ≠ 0) (hm : ¬marked g x) :
    (slot g x).card = sizes g b n x := by
  have hh : puncture (baseCode g b n) (slot g x) = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨w,hw,rfl⟩
    rw [Submodule.mem_bot]
    funext j
    exact zero_off_slot h.split (mt (h.local_iff hx).mp hm) j.property hw
  change _ = (slot g x).card - finrank F₂ (puncture (baseCode g b n) (slot g x))
  rw [hh,finrank_bot,Nat.sub_zero]

theorem ArrayData.singleton {x : Cell} (hx : x ≠ 0) (hn : sizes g b n x = 1) :
    ∃ i, slot g x = {i} := by
  apply card_eq_one.mp
  rw [h.slot_normal hx (fun hm => by have := h.mark_two hx hm; omega),hn]

theorem ArrayData.slot_ne {x : Cell} (hx : x ≠ 0) {i : I} (hi : i ∈ slot g x) :
    0 < sizes g b n x := by
  by_cases hm : marked g x
  · rw [h.mark_two hx hm]; decide
  rw [← h.slot_normal hx hm]; exact card_pos.mpr ⟨_,hi⟩

omit h [DecidableEq I] [Fintype A] in
theorem first_single {x : Cell} {i} (hi : slot g x = {i}) {l}
    (hl : inputs b q l i = 1) :
    firstAt g n u x (inputs b q l) = fun r j => n (u (r,j)) i := by
  ext r j
  simp [firstAt,hi,hl]

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

structure TwoFull {I A : Type} [Fintype I] [DecidableEq I]
    (g : Grid I) (b : PlaneRows F₂ I) (n : A → I → F₂) (q : Axis → I → F₂)
    (u : ShortIndex → A) (e : I → F₂) (R : Cell) (U B : Label) (i j : Axis)
    : Prop extends ArrayData g b n q u e 2 where
  pair : UnitPair g b n q u R U B
  count : sizes g b n R = 1
  tight_eq : 12 + finrank F₂ (beams (transposeGrid g) q univ) =
      11 + 2 + unitCount (sizes g b n)
  apart : i ≠ j
  rowI : saturatedRow g q i
  rowJ : saturatedRow g q j
  both : lit q ⊆ inRow g i ∪ inRow g j
  single : ∀ l ∈ slot g R, U = fun r s => n (u (r,s)) l

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
variable (hk : k = 2) (hf : FiveFlags q)
include h hk hf

variable {z : Pair} (hz : z ≠ 0) (hs : SpecialAxis b q e (baseCode g b n) z)
include hz hs

theorem ArrayData.case_two :
    ∃ R U B i j, TwoFull g b n q u e R U B i j := by
  subst k
  obtain ⟨i,j,hij,hi,hj,hl⟩ := h.two_rows rfl hf hz hs
  obtain ⟨R,hr,hn⟩ := unit_exists h.unit_range.1
  have he := h.one_unit rfl hf
  have hh := (unit_single he hr hn).1
  have ht := h.split_count
  have hn' := h.beam_floor
  have ht : 12 + finrank F₂ (beams (transposeGrid g) q univ) =
      11 + 2 + unitCount (sizes g b n) := by omega
  obtain ⟨l,hl'⟩ := h.singleton (unit_ne hr) hh
  have hm : l ∈ slot g R := by rw [hl']; simp
  have hp : l ∉ lit q := fun hx => h.passive_unit rfl hf hx (by rwa [in_patch.mp hm])
  let c := atPos (inputs b q) l
  have h0 : padLabel (labelMap c) = c := pad_exact (not_not.mp (mt lit_iff.mpr hp))
  obtain ⟨t,ht'⟩ := h.second l
  have hc : padLabel (labelMap c) t = 1 := by rw [h0]; exact (bits _).resolve_left ht'
  have hu := h.physical_unit ht hr (by rw [h0]; exact second_mem hm _ _) hc
  refine ⟨_,_,_,_,_,h,hu,hh,ht,hij,hi,hj,hl,?_⟩
  intro r hr
  rw [hl',mem_singleton] at hr
  subst r
  exact first_single hl' ((bits _).resolve_left ht')

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {R : Cell} {U B : Label} {i j : Axis}
    (h : TwoFull g b n q u e R U B i j)
include h

omit [Fintype A] in
theorem TwoFull.swap : TwoFull g b n q u e R U B j i :=
  ⟨h.toArrayData,h.pair,h.count,h.tight_eq,h.apart.symm,h.rowJ,h.rowI,
    by rw [union_comm]; exact h.both,h.single⟩

theorem TwoFull.two : unitCount (sizes g b n) = 1 := (h.saturated_size h.rowI).2

omit [Fintype A] in
theorem TwoFull.positive : 0 < sizes g b n R := h.count.symm ▸ Nat.zero_lt_one

theorem TwoFull.active_unit {x} (hx : x ∈ invertibles) {l} (hl : l ∈ slot g x) :
    x = R := by
  by_contra hn
  exact (h.slot_ne (unit_ne hx) hl).ne' ((unit_single h.two h.pair.unit h.positive).2 x hx hn)

variable {t s : Axis} (hi : i ≠ t) (hj : j ≠ t)
include hi hj

omit [Fintype A] in
theorem TwoFull.third_passive (s) :
    ∀ c ∈ secondSpace g b q (tile t s), extraMap c = 0 := by
  apply extra_zero
  intro l hl hh
  have ht : l ∈ inRow g t := in_cells.mpr (is_row.mpr ⟨s,in_patch.mp hl⟩)
  rcases mem_union.mp (h.both hh) with h'|h'
  · exact hi (row_unique h' ht)
  · exact hj (row_unique h' ht)

theorem TwoFull.third_inj (hs : diagonal R j ≠ dir s) {l m}
    (hl : l ∈ slot g (tile t s)) (hm : m ∈ slot g (tile t s)) : l = m := by
  have hh (a) (ha : a ∈ slot g (tile t s)) :=
    h.third_column h.tight_eq h.pair h.rowI h.rowJ h.apart hi hj hs (h.third_passive hi hj _)
      (second_mem ha b q) (by obtain ⟨v,hv⟩ := h.second a; exact fun h => hv (congrFun h v))
  have hd : DistinctOn (inputs b q) (slot g (tile t s)) := by
    rw [slot,flip_patch]
    exact h.diff _ (flip_ne.mpr (tile_ne t s))
  apply hd l hl m hm
  intro r
  have he := ((hh l hl).2 r).trans ((hh m hm).2 r).symm
  change inputs b q r l = 1 ↔ inputs b q r m = 1 at he
  rcases bits (inputs b q r l) with hv|hv <;> rcases bits (inputs b q r m) with hw|hw <;>
    simp_all only [zero_ne_one,not_true_eq_false,iff_false,iff_true]

theorem TwoFull.third_one (s : Axis) : (slot g (tile t s)).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha c hc
  by_cases hs : diagonal R j = dir s
  · have hh : diagonal R i ≠ dir s := fun he => h.apart (diagonal_inj h.pair.unit (he.trans hs.symm))
    exact h.swap.third_inj hj hi hh ha hc
  exact h.third_inj hi hj hs ha hc

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {R : Cell} {U B : Label} {i j : Axis}
    (h : TwoFull g b n q u e R U B i j)
include h
variable {z : Pair} (hz : z ≠ 0) (hs : SpecialAxis b q e (baseCode g b n) z)
include hz hs

omit hz in
theorem TwoFull.mark_other {s t : Axis} (hm : marked g (tile i s)) (ht : t ≠ s)
    (hd : sizes g b n (tile i t) = 2) : dir t ⬝ᵥ z = 0 := by
  obtain ⟨f,hf,hb⟩ := hs.member ((h.local_iff (tile_ne i s)).mpr hm)
  have he := h.double_rule h.tight_eq h.pair hd
    (h.full_adjust h.rowI h.pair.unit h.positive _) h.positive ht.symm hb
  rw [simple_apply] at he
  exact (smul_eq_zero.mp he).resolve_right hf

theorem TwoFull.mark_nonzero {s} (hm : marked g (tile i s)) : dir s ⬝ᵥ z ≠ 0 := by
  obtain ⟨f,hf,hb⟩ := hs.member ((h.local_iff (tile_ne i s)).mpr hm)
  exact h.avoid h.tight_eq hz hf hb

theorem TwoFull.mark_unique {s t} (hm : marked g (tile i s)) (hn : marked g (tile i t)) :
    s = t := by
  by_contra ht
  exact h.mark_nonzero hz hs hn
    (h.mark_other hs hm (Ne.symm ht) (h.mark_two (tile_ne _ _) hn))

theorem TwoFull.other_column {s} (hm : marked g (tile i s)) :
    ∃ t, dir t ⬝ᵥ z = 0 ∧ sizes g b n (tile i t) = 2 ∧ ¬ marked g (tile i t) := by
  obtain ⟨t,ht,hd⟩ := h.sizes_valid.other_double h.pair.unit h.positive
    (h.saturated_size h.rowI).1 (h.mark_two (tile_ne _ _) hm)
  exact ⟨t,h.mark_other hs hm ht hd,hd,fun hh => ht (h.mark_unique hz hs hh hm)⟩

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

open Classical in
noncomputable def occupied {I : Type} [Fintype I] (C : Code F₂ I) :=
  univ.filter (fun i => ∃ w ∈ C, w i ≠ 0)

theorem mem_occupied {I : Type} [Fintype I] {C : Code F₂ I} {j} :
    j ∈ occupied C ↔ ∃ w ∈ C, w j ≠ 0 := by
  classical
  simp [occupied]

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {R : Cell} {U B : Label} {i j : Axis}
    (h : TwoFull g b n q u e R U B i j)
include h

omit [Fintype A] in
theorem TwoFull.off_card : (gridSet g)ᶜ.card ≤ 2 := by
  apply h.small
  intro i hi j hj
  have hi := mem_compl.mp hi
  have hj := mem_compl.mp hj
  exact ⟨by simp [gridSet] at hi hj; exact hi.trans hj.symm,(h.side i hi).trans (h.side j hj).symm⟩

variable {z : Pair} (hz : z ≠ 0) (hs : SpecialAxis b q e (baseCode g b n) z)
include hz hs

theorem TwoFull.has_mark (hm : 7 ≤ (occupied (baseCode g b n)).card) :
    ∃ s, marked g (tile i s) := by
  by_contra! hh
  let s := occupied (baseCode g b n) \ (gridSet g)ᶜ
  have hc : 5 ≤ s.card := by
    have := h.off_card
    have := le_card_sdiff (gridSet g)ᶜ (occupied (baseCode g b n))
    unfold s
    omega
  have he (l) (hl : l ∈ s) : ∃ t, l ∈ slot g (tile j t) ∧ marked g (tile j t) := by
    let x := cell (transposeGrid g) l
    have hx : x ≠ 0 := flip_ne.mpr
      (mem_filter.mp (not_not.mp (mt mem_compl.mpr (mem_sdiff.mp hl).2))).2
    have hxl : l ∈ slot g x := in_patch.mpr rfl
    obtain ⟨w,hw,hn⟩ := mem_occupied.mp (mem_sdiff.mp hl).1
    have hm : marked g x := by
      by_contra hm
      exact hn (zero_off_slot h.split (mt (h.local_iff hx).mp hm) hxl hw)
    obtain ⟨d,t,ht,_⟩ := h.mark_rule hz hs h.tight_eq hx hm
    rw [ht] at hxl hm
    by_cases hd : d = i
    · exact absurd (hd ▸ hm) (hh t)
    by_cases hd' : d = j
    · subst d; exact ⟨t,hxl,hm⟩
    have := h.third_one (Ne.symm hd) (Ne.symm hd') t
    unfold marked at hm
    omega
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < s.card by omega)
  obtain ⟨t,_,ht⟩ := he l hl
  have hh : s ⊆ slot g (tile j t) := by
    intro m hm
    obtain ⟨a,ha,ha'⟩ := he m hm
    exact h.swap.mark_unique hz hs ha' ht ▸ ha
  have := card_le_card hh
  unfold marked at ht
  omega

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {R : Cell} {U B : Label} {i j : Axis}
    (h : TwoFull g b n q u e R U B i j)
include h
variable {t : Axis} (hi : i ≠ t) (hj : j ≠ t)
include hi hj

theorem TwoFull.size_third :
    rowCount (sizes g b n) t = 2 := by
  have hh := row_total (sizes g b n)
  rw [h.two,h.sizes_valid.size,axis_sum _ h.apart hi hj,(h.saturated_size h.rowI).1,
    (h.saturated_size h.rowJ).1] at hh
  omega

theorem TwoFull.passive_three :
    let s := slot g R ∪ inRow g t
    3 ≤ s.card ∧ s ⊆ (lit q)ᶜ := by
  intro s
  have hd : Disjoint (slot g R) (inRow g t) := by
    apply patch_disjoint
    intro hm
    obtain ⟨l,hl⟩ := dyad_row_iff.mp hm
    exact unit_tile_ne h.pair.unit _ _ hl
  have hr : 2 ≤ (inRow g t).card := by
    have hh : charge (baseCode g b n) (inRow g t) = 2 := by
      rw [inRow,charge_cells]
      · exact h.size_third hi hj
      · intro x w hw
        rw [flip_patch]
        exact h.split _ _ hw
    unfold charge at hh
    omega
  constructor
  · obtain ⟨l,hl⟩ := h.singleton (unit_ne h.pair.unit) h.count
    rw [show s = _ from rfl,card_union_of_disjoint hd,hl,card_singleton]; omega
  intro a ha
  apply mem_compl.mpr
  intro he
  rcases mem_union.mp ha with ha|ha
  · have hh (d) (hd : a ∈ inRow g d) : False := by
      obtain ⟨v,hv⟩ := dyad_row_iff.mp (in_cells.mp hd)
      exact unit_tile_ne h.pair.unit _ _ ((in_patch.mp ha).symm.trans hv)
    exact (mem_union.mp (h.both he)).elim (hh _) (hh _)
  · exact (mem_union.mp (h.both he)).elim
      (fun hh => hi (row_unique hh ha)) (fun hh => hj (row_unique hh ha))

omit hi hj [Fintype A] in
theorem TwoFull.passive_count : ((lit q)ᶜ).card = 6 := by
  have he (d) (hd : saturatedRow g q d) : (lit q ∩ inRow g d).card = 5 := by
    obtain ⟨_,_,hh,hc,_⟩ := hd
    rwa [hh] at hc
  have hh : Disjoint (lit q ∩ inRow g i) (lit q ∩ inRow g j) :=
    disjoint_left.mpr fun _ hl hr => h.apart (row_unique (mem_inter.mp hl).2 (mem_inter.mp hr).2)
  have hc := card_union_of_disjoint hh
  rw [← inter_union_distrib_left,inter_eq_left.mpr h.both,he _ h.rowI,he _ h.rowJ] at hc
  rw [card_compl,hc,h.length_eq]

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {R : Cell} {U B : Label} {i j : Axis}
    (h : TwoFull g b n q u e R U B i j)
include h
variable {t : Axis} (hi : i ≠ t) (hj : j ≠ t)
include hi hj

theorem TwoFull.plain {l} (hl : l ∈ slot g R ∪ inRow g t) :
    ∀ w ∈ baseCode g b n, w l = 0 := by
  intro w hw
  rcases mem_union.mp hl with ha|ha
  · have hn : ¬marked g R := by
      intro hm; have := h.mark_two (unit_ne h.pair.unit) hm; have := h.count; omega
    exact zero_off_slot h.split (mt (h.local_iff (unit_ne h.pair.unit)).mp hn) ha hw
  obtain ⟨s,hs⟩ := dyad_row_iff.mp (in_cells.mp ha)
  have hn : ¬marked g (tile t s) := by
    have := h.third_one hi hj s
    unfold marked
    omega
  exact zero_off_slot h.split (mt (h.local_iff (tile_ne t s)).mp hn) (in_patch.mpr hs) hw

theorem TwoFull.direction {l} (hl : l ∈ slot g R ∪ inRow g t) :
    let V : Label := fun r s => n (u (r,s)) l
    applyLabel (dir i) V = 0 ∨ applyLabel (dir i) V = applyLabel (dir i) U := by
  intro V
  rcases mem_union.mp hl with ha|ha
  · exact Or.inr (congrArg (applyLabel (dir i)) (h.single _ ha).symm)
  obtain ⟨s,hs⟩ := dyad_row_iff.mp (in_cells.mp ha)
  have he : slot g (tile t s) = {l} := by
    have hh := h.third_one hi hj s
    have hm : l ∈ slot g (tile t s) := in_patch.mpr hs
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr hm) (by rwa [card_singleton]) |>.symm
  obtain ⟨p,hp⟩ := h.second l
  have hh := h.rule_R h.tight_eq h.pair (h.full_physical h.tight_eq h.rowI) (Ne.symm hi) s p
  rwa [first_single he ((bits _).resolve_left hp)] at hh

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

theorem Square.no_bottom {I A : Type} [Fintype I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} (h : Square g b n q u) {s : Finset I}
    (hs : ∀ i ∈ s, ∀ w ∈ baseCode g b n, w i = 0) :
    puncture (rows n) s ≤ puncture (rows (n ∘ u)) s := by
  rintro _ ⟨w,hw,rfl⟩
  let f := readout (g 0) (b 0) w
  let z := ∑ p : ShortIndex, f p.1 p.2 • n (u p)
  have he : w - z ∈ baseCode g b n := by
    refine ⟨Submodule.sub_mem _ hw (Submodule.sum_mem _ (fun p _ =>
      Submodule.smul_mem _ _ (row_mem n _))),LinearMap.mem_ker.mpr ?_⟩
    rw [map_sub,sub_eq_zero]
    funext i j
    change f i j = (g 0 i * b 0 j) ⬝ᵥ z
    simp [z,dotProduct_sum,dotProduct_smul,h.right]
  exact ⟨z,Submodule.sum_mem _ (fun p _ => Submodule.smul_mem _ _ (row_mem (n ∘ u) p)),
    funext fun i => (sub_eq_zero.mp (hs i i.property _ he)).symm⟩

theorem basis_pair : ∀ i j : Axis, i ≠ j → ∀ r : Fin 2, dir r.castSucc = dir i ∨
    dir r.castSucc = dir j ∨ dir r.castSucc = dir i + dir j := by decide

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {R : Cell} {U B : Label} {i j : Axis}
    (h : TwoFull g b n q u e R U B i j)
include h

theorem TwoFull.passive_width : width (rows n) (lit q)ᶜ ≤ 5 := by
  obtain ⟨t,hi,hj⟩ := third h.apart
  let s := slot g R ∪ inRow g t
  let V := fun l : I => fun r a => n (u (r,a)) l
  let c := fun d (l : s) => if applyLabel (dir d) (V l) = 0 then (0 : F₂) else 1
  let D := rows (fun d : Fin 2 => if d = 0 then c i else c j)
  have ha (d) (hd : ∀ l ∈ s, applyLabel (dir d) (V l) = 0 ∨
      applyLabel (dir d) (V l) = applyLabel (dir d) U) (hc : c d ∈ D) (a : Axis) :
      (fun l : s => applyLabel (dir d) (V l) a) ∈ D := by
    have hh : (fun l : s => applyLabel (dir d) (V l) a) = applyLabel (dir d) U a • c d := by
      funext l
      rcases hd l l.property with hz|hz
      · simp [c,hz]
      · simp [c,hz,h.pair.nonzero (dir_ne d)]
    rw [hh]
    exact Submodule.smul_mem _ _ hc
  have h1 := ha i (fun _ hl => h.direction hi hj hl) (row_mem _ 0)
  have h2 := ha j (fun _ hl => h.swap.direction hj hi hl) (row_mem _ 1)
  have hb : puncture (rows (n ∘ u)) s ≤ D := by
    rw [puncture_rows]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨r,a⟩,rfl⟩
    let r' : Axis := r.castSucc
    have he : (fun l : s => n (u (r,a)) l) = fun l : s => applyLabel (dir r') (V l) a := by
      funext l
      fin_cases r <;> simp [r',dir,applyLabel,V]
    change (fun l : s => n (u (r,a)) l) ∈ D
    rw [he]
    rcases basis_pair i j h.apart r with hr|hr|hr
    · rw [hr]; exact h1 _
    · rw [hr]; exact h2 _
    · rw [hr]
      simp_rw [apply_add]
      exact Submodule.add_mem _ (h1 a) (h2 a)
  have hw : width (rows n) s ≤ 2 :=
    (Submodule.finrank_mono ((h.no_bottom (fun _ hl => h.plain hi hj hl)).trans hb)).trans
      (rows_card _)
  obtain ⟨hc,hs⟩ := h.passive_three hi hj
  change 3 ≤ s.card at hc
  have hp := width_deficit (rows n) hs
  rw [h.passive_count] at hp
  change width (rows n) (lit q)ᶜ + s.card ≤ width (rows n) s + 6 at hp
  omega

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

theorem grid_dual {T : Cell} {d j : Axis} :
    pairCell T (flipCell (tile d j)) = dir d ⬝ᵥ mix T (dir j) := by
  simp [pairCell,flipCell,tile,dotProduct,mix,mul_add]; ring

theorem grid_zero_of_rows {T : Cell} {i j : Axis} (hi : i ≠ j)
    (h : ∀ l, pairCell T (flipCell (tile i l)) = 0)
    (h' : ∀ l, pairCell T (flipCell (tile j l)) = 0) : T = 0 := by
  have hh (l) : mix T (dir l) = 0 := by
    by_contra hn
    apply hi
    apply dir_inj
    apply normal_unique _ _ _ (dir_ne i) (dir_ne j) hn
    · rw [← grid_dual,h]
    · rw [← grid_dual,h']
  funext r s
  fin_cases r
  · simpa [mix,dir] using congrFun (hh 0) s
  · simpa [mix,dir] using congrFun (hh 1) s

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {R : Cell} {U B : Label} {i j : Axis}
    (h : TwoFull g b n q u e R U B i j)
include h

theorem TwoFull.five_small : width (rows (five g e)) (lit q) ≤ 4 := by
  have hh (d) (hd : saturatedRow g q d) :
      width (rows (five g e)) (lit q ∩ inRow g d) ≤ 2 := by
    obtain ⟨w,hw,he,hc,hv⟩ := hd
    have hu : DistinctOn n (support w) := fun i hi j hj he' =>
      h.flags _ (support_lit hw hi) _ (support_lit hw hj) (hv i hi j hj) he'
    have hl := distinct_bound hu (fun i _ => h.first i)
    have ht := support_width (h.five_orth hw)
    rw [← he]
    by_contra! hn
    have := hl.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show width (rows n) (support w) ≤ 2 by omega))
    omega
  have hl := width_union (rows (five g e)) (lit q ∩ inRow g i) (lit q ∩ inRow g j)
  rw [← inter_union_distrib_left,inter_eq_left.mpr h.both] at hl
  exact hl.trans (Nat.add_le_add (hh _ h.rowI) (hh _ h.rowJ))

theorem TwoFull.top_detect {T : Cell} (ht : ∀ l ∈ lit q, test g T l = 0) : T = 0 := by
  have hh (d) (hd : saturatedRow g q d) (s) : pairCell T (flipCell (tile d s)) = 0 := by
    obtain ⟨l,hl,hh⟩ := h.all_live hd h.pair.unit h.positive s
    have he : flipCell (cell g l) = tile d s := in_patch.mp hl
    rw [← he,flip_twice,← test_apply,ht _ hh]
  exact grid_zero_of_rows h.apart (hh _ h.rowI) (hh _ h.rowJ)

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {R : Cell} {U B : Label} {i j : Axis}
    (h : TwoFull g b n q u e R U B i j)
include h

theorem TwoFull.extra_top : ∃ T : Cell, ∀ l ∈ lit q, test g T l = e l := by
  let s := lit q
  let m := Function.uncurry g
  have he (f : Fin 2 × Fin 2 → F₂) (i : I) :
      test g (Function.curry f) i = (∑ p, f p • m p) i := by
    rw [Fintype.sum_prod_type]; rfl
  have hu : LinearIndependent F₂ (onSet m s) := by
    apply Fintype.linearIndependent_iff.mpr
    intro f hf
    have hh : Function.curry f = 0 := by
      apply h.top_detect
      intro i hi
      rw [he]
      simpa [Finset.sum_apply,onSet,restrict] using congrFun hf ⟨i,hi⟩
    exact fun (p : Fin 2 × Fin 2) => congrFun (congrFun hh p.1) p.2
  have ha := finrank_span_eq_card hu
  have hl : rows (onSet m s) ≤ puncture (rows (five g e)) s := by
    rw [rows_onSet]
    apply Submodule.map_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact row_mem _ (some p)
  have heq : rows (onSet m s) = puncture (rows (five g e)) s := by
    apply Submodule.eq_of_le_of_finrank_le hl
    unfold rows
    rw [ha,Fintype.card_prod,Fintype.card_fin]
    exact h.five_small
  have hm : restrict F₂ s e ∈ rows (onSet m s) := by
    rw [heq]; exact ⟨_,row_mem (five g e) none,rfl⟩
  obtain ⟨f,hf⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hm
  refine ⟨Function.curry f,fun i hi => ?_⟩
  rw [he]
  simpa [Finset.sum_apply,onSet,restrict] using congrFun hf ⟨i,hi⟩

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {R : Cell} {U B : Label} {i j : Axis}
    (h : TwoFull g b n q u e R U B i j)
include h
variable {z : Pair} (hz : z ≠ 0) (hs : SpecialAxis b q e (baseCode g b n) z)
    {T : Cell} (ht : ∀ l ∈ lit q, test g T l = e l)

theorem TwoFull.bottom_test {w : I → F₂} (hw : w ∈ baseCode g b n)
    (T : Cell) (v : Pair) (r) : (test g T * probe b v r) ⬝ᵥ w = 0 := by
  simp [test,probe,add_mul,mul_add,add_dotProduct,smul_dotProduct,h.bottom hw]

omit h [Fintype A] in
theorem test_zero_off (ht : ∀ l ∈ lit q, test g T l = e l) (l : I) (hl : l ∉ (lit q)ᶜ) :
    (test g T + e) l = 0 := by
  simp [ht l (by simpa using hl),CharTwo.add_self_eq_zero]

include hz hs ht

theorem TwoFull.bottom_width : width (baseCode g b n) (lit q)ᶜ = 3 := by
  suffices hh : width (baseCode g b n) (lit q)ᶜ = finrank F₂ (baseCode g b n) from hh.trans h.base
  apply width_exact
  intro w hw he
  by_contra hn
  obtain ⟨f,hf,hb⟩ := hs w hw hn
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hz
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hf
  have hh : ((test g T + e) * b r j) ⬝ᵥ w = 0 := by
    apply sum_eq_zero
    intro l _
    by_cases hl : l ∈ (lit q)ᶜ
    · simp [he l hl]
    · rw [Pi.mul_apply,test_zero_off ht _ hl,zero_mul,zero_mul]
  have hv : (test g T * b r j) ⬝ᵥ w = 0 := by
    simp [test,add_mul,add_dotProduct,smul_dotProduct,h.bottom hw]
  rw [add_mul,add_dotProduct,hv,zero_add] at hh
  exact mul_ne_zero hr hj ((hb (.inl (r,j))).symm.trans hh)

omit h [Fintype A] [DecidableEq I] hz ht in
theorem TwoFull.side_bottom {v : Pair} (hv : v ⬝ᵥ z = 0) {w : I → F₂}
    (hw : w ∈ baseCode g b n) (r) : (e * probe b v r) ⬝ᵥ w = 0 := by
  by_cases hn : w = 0
  · rw [hn,dotProduct_zero]
  obtain ⟨f,hf,hb⟩ := hs w hw hn
  have he (t) : (e * b t r) ⬝ᵥ w = z t * f r := hb (.inl (t,r))
  simp [probe,mul_add,add_dotProduct,smul_dotProduct,he]
  simpa [dotProduct,add_mul,mul_assoc] using congrArg (· * f r) hv

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {R : Cell} {U B : Label} {i j : Axis}
    (h : TwoFull g b n q u e R U B i j)
include h
variable {z : Pair} (hz : z ≠ 0) (hs : SpecialAxis b q e (baseCode g b n) z)
    {T : Cell} (ht : ∀ l ∈ lit q, test g T l = e l)
    (ho : ∀ r j p, (e * b r j) ⬝ᵥ n (u p) = 0)
include hz hs ht ho

theorem TwoFull.mix_zero {v : Pair} (hv : v ⬝ᵥ z = 0) : mix T v = 0 := by
  by_contra hn
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hn
  have hr : mix T v r = 1 := (show ∀ x : F₂, x ≠ 0 → x = 1 by decide) _ hr
  let s := (lit q)ᶜ
  let L (j : Axis) := restrict F₂ s ((test g T + e) * probe b v j)
  let m (j : Axis) := restrict F₂ s (n (u (r,j)))
  have he (j) (f : I → F₂) :
      L j ⬝ᵥ restrict F₂ s f = ((test g T + e) * probe b v j) ⬝ᵥ f :=
    restricted_triple (test_zero_off ht) _ _
  have hd (j k) : L j ⬝ᵥ m k = if j = k then 1 else 0 := by
    unfold m
    rw [he,add_mul,add_dotProduct,h.test_right]
    simp [hr,probe,mul_add,add_dotProduct,smul_dotProduct,ho]
  have hb (j) : ∀ f ∈ puncture (baseCode g b n) s, L j ⬝ᵥ f = 0 := by
    rintro _ ⟨f,hf,rfl⟩
    rw [he,add_mul,add_dotProduct,h.bottom_test hf,TwoFull.side_bottom hs hv hf,zero_add]
  have hl : rows m ⊔ puncture (baseCode g b n) s ≤ puncture (rows n) s := by
    refine sup_le (Submodule.span_le.mpr ?_) (Submodule.map_mono inf_le_left)
    rintro _ ⟨p,rfl⟩
    exact ⟨_,row_mem n _,rfl⟩
  have hh := Submodule.finrank_mono hl
  rw [dual_extra hd hb,Fintype.card_fin] at hh
  exact absurd (hh.trans h.passive_width) (by change ¬3 + width _ _ ≤ 5; rw [h.bottom_width hz hs ht]; decide)

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {R : Cell} {U B : Label} {i j : Axis}
    (h : TwoFull g b n q u e R U B i j)
include h
variable {z : Pair} (hz : z ≠ 0) (hs : SpecialAxis b q e (baseCode g b n) z)
    {T : Cell} (ht : ∀ l ∈ lit q, test g T l = e l)
    (ho : ∀ r j p, (e * b r j) ⬝ᵥ n (u p) = 0)
include hz hs ho

theorem TwoFull.four_zero (hm : 7 ≤ (occupied (baseCode g b n)).card) :
    ∃ s : Finset I, s.card = 4 ∧ ∀ l ∈ s, e l = 0 ∧
      ∀ a, z ⬝ᵥ (fun r => g r a l) = 0 := by
  obtain ⟨T,ht⟩ := h.extra_top
  have he (d t : Axis) (hv : dir t ⬝ᵥ z = 0) (l : I) (hl : l ∈ lit q ∩ slot g (tile d t)) :
      e l = 0 ∧ ∀ a, z ⬝ᵥ (fun r => g r a l) = 0 := by
    obtain ⟨hl,hm⟩ := mem_inter.mp hl
    have hh : cell g l = flipCell (tile d t) := congrArg flipCell (in_patch.mp hm)
    constructor
    · rw [← ht _ hl,test_apply,hh,grid_dual,h.mix_zero hz hs ht ho hv,dotProduct_zero]
    · intro a
      change z ⬝ᵥ (fun r => cell g l r a) = 0
      rw [hh]
      simpa [dotProduct,tile,flipCell,mul_add,add_mul,mul_assoc,mul_left_comm,mul_comm]
        using congrArg (dir d a * ·) hv
  obtain ⟨_,hi⟩ := h.has_mark hz hs hm
  obtain ⟨_,hj⟩ := h.swap.has_mark hz hs hm
  obtain ⟨s,hs',hs2,_⟩ := h.other_column hz hs hi
  obtain ⟨t,ht',ht2,_⟩ := h.swap.other_column hz hs hj
  refine ⟨(lit q ∩ slot g (tile i s)) ∪ (lit q ∩ slot g (tile j t)),?_,fun l hl =>
    (mem_union.mp hl).elim (he _ _ hs' _) (he _ _ ht' _)⟩
  have hd : Disjoint (slot g (tile i s)) (slot g (tile j t)) := by
    rw [disjoint_left]
    exact fun _ hl hl' => h.apart ((tile_distinct _ _ _ _).mp
      ((in_patch.mp hl).symm.trans (in_patch.mp hl'))).1
  rw [card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right),
    h.saturated_slot h.rowI,h.saturated_slot h.rowJ,hs2,ht2]

end Lemmata.MatmulRank23.Binary.Code
