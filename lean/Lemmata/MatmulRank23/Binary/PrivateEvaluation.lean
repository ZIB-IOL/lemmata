module

public import Lemmata.MatmulRank23.Binary.PrivateCount
public import Lemmata.MatmulRank23.Binary.FlagFrame
public import Lemmata.MatmulRank23.Binary.DoubleUnit

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {t : Ext}

def arg (a : PlaneRows F₂ I) (i : Axis) : Axis → I → F₂ :=
  fun l j => applyLabel (dir i) (label a j) l

omit [Fintype I] [DecidableEq I] in
theorem arg_point (a : PlaneRows F₂ I) (i : Axis) (j : I) :
    point (arg a i) j = applyLabel (dir i) (label a j) := rfl

def Quiet (a : PlaneRows F₂ I) (n : Axis × Axis → I → F₂) (w : I → F₂) (i : Axis) : Prop :=
  ∀ x : Vec, x ≠ 0 → mask (group (arg a i) x) w ∈ perp (rows n)

open Classical in
noncomputable def quietSet (a : PlaneRows F₂ I) (n : Axis × Axis → I → F₂) (w : I → F₂) :=
  univ.filter (Quiet a n w)

@[simp] theorem mem_quietSet {x} {i} : i ∈ quietSet a n x ↔ Quiet a n x i := by
  classical
  simp [quietSet]

def zeroAt (a : PlaneRows F₂ I) (i : Axis) := group (arg a i) 0


theorem mask_support {s : Finset I} {w : I → F₂} :
    support (mask s w) = support w ∩ s := by
  ext i
  by_cases hi : i ∈ s <;> simp [mask,hi]

omit [Fintype I] [DecidableEq I] in
theorem simple_root (z : Pair) : ∃ i, dir i ⬝ᵥ z = 0 := by revert z;decide

omit [Fintype I] [DecidableEq I] in
theorem simple_nonzero (i : Axis) : ∃ z, dir i ⬝ᵥ z = 1 := by revert i;decide

variable (h : Sharp a b n q t)
include h

theorem Sharp.full_direction {w} (hw : w ∈ rows q) {x} (hx : x ∈ privateRows a n t (support w))
    {z : Pair} (hz : z ≠ 0) : ∃ i ∈ longRow a x, label a i = simpleLabel z x := by
  obtain ⟨hc,hs⟩ := h.triple hw hx
  obtain ⟨p,hp⟩ := Function.ne_iff.mp (mem_privateRows.mp hx).1
  have hp := (bits _).resolve_left hp
  have hu : (longRow a x).image (colAt a p) = univ.erase 0 := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      rw [h.good.row_eq a hp] at hi
      exact mem_erase.mpr ⟨h.col_ne hi,mem_univ _⟩
    rw [card_image_of_injOn (by rw [h.good.row_eq a hp]; exact h.col_inj),hc]
    decide
  obtain ⟨i,hi,he⟩ := mem_image.mp (show z ∈ (longRow a x).image (colAt a p) by simp [hu,hz])
  obtain ⟨w,hw⟩ := in_longRow.mp hi
  have h0 : w = z := by
    rw [← he]
    funext r
    change w r = label a i r p
    simp [hw,simpleLabel,hp]
  exact ⟨i,hi,by rw [hw,h0]⟩

theorem Sharp.mark_hit {w} (hw : w ∈ rows q) {x} (hx : x ∈ privateRows a n t (support w))
    (i : Axis) : ∃ j ∈ longRow a x, point (arg a i) j = x := by
  obtain ⟨z,hz⟩ := simple_nonzero i
  obtain ⟨j,hj,hj'⟩ := h.full_direction hw hx (show z ≠ 0 from fun e => by simp [e] at hz)
  exact ⟨j,hj,by rw [arg_point,hj',simple_apply,hz,one_smul]⟩

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {t : Ext}
variable {w : I → F₂} {i : Axis} {x : Vec}

noncomputable def SpareRows (a : PlaneRows F₂ I) (n : Axis × Axis → I → F₂) (t : Ext) (w : I → F₂) :=
  support w \ (privateRows a n t (support w)).biUnion (longRow a)

structure ReadGroup (a : PlaneRows F₂ I) (n : Axis × Axis → I → F₂) (t : Ext) (w : I → F₂)
    (q : Axis → I → F₂) : Prop extends RowGroup a n t w where
  cover : Covers n
  word : w ∈ rows q
  diff : ∀ x ∈ privateRows a n t (support w), DistinctOn n (longRow a x)

theorem Neat.readGroup (h : Neat a b n q) (ht : Regular t) {u : I → F₂} (hd : Duo (rows q) w u)
    (hr : RowGroup a n t w)
    (he : Disjoint (privateRows a n t (support w)) (privateRows a n t (support u))) :
    ReadGroup a n t w q := by
  refine ⟨hr,h.covered,hd.left,?_⟩
  intro x hx
  have H := h.sharp ht
  have hu : ∀ i ∈ longRow a x, u i = 0 := by
    intro i hi
    by_contra hn
    obtain ⟨hne,j,hj,hj',hr⟩ := mem_privateRows.mp hx
    obtain ⟨p,hp⟩ := Function.ne_iff.mp hne
    have hh := ht.row_eq a ((bits _).resolve_left hp)
    rw [hh] at hr hi
    have he' := H.full_row hj' hr (extend_mem hd.left) (by simp [extend,mem_support.mp hj])
    exact disjoint_left.mp he hx (mem_privateRows.mpr
      ⟨hne,i,mem_support.mpr hn,(he'.2 i hi).2,by rwa [hh]⟩)
  have hs : longRow a x ⊆ support w ∩ support (w+u) := by
    intro i hi
    have := (H.triple hd.left hx).2 hi
    exact mem_inter.mpr ⟨this,by simpa [hu i hi] using this⟩
  exact fun i hi j hj => h.common hd.next i (hs hi) j (hs hj)

variable (h : Sharp a b n q t) (r : ReadGroup a n t w q)
include h r

theorem Sharp.extra_hit (hx : x ∈ privateRows a n t (support w)) (hi : Quiet a n w i) :
    ∃ j ∈ SpareRows a n t w, point (arg a i) j = x := by
  have hn := (mem_privateRows.mp hx).1
  obtain ⟨j,hj,he⟩ := h.mark_hit r.word hx i
  have hg := mem_group.mpr he
  let z := mask (group (arg a i) x) w
  have hz : j ∈ support z := by rw [mask_support];exact mem_inter.mpr ⟨(h.triple r.word hx).2 hj,hg⟩
  by_contra! hh
  have hu : support z ⊆ longRow a x := by
    intro l hl
    rw [mask_support] at hl
    obtain ⟨hw,hl⟩ := mem_inter.mp hl
    have ht : l ∈ (privateRows a n t (support w)).biUnion (longRow a) :=
      not_not.mp fun ht => hh l (mem_sdiff.mpr ⟨hw,ht⟩) (mem_group.mp hl)
    obtain ⟨y,hy,hy'⟩ := mem_biUnion.mp ht
    obtain ⟨v,hv⟩ := in_longRow.mp hy'
    have hb := mem_group.mp hl
    rw [arg_point,hv,simple_apply] at hb
    rcases bits (dir i ⬝ᵥ v) with e|e
    · exact absurd (by simpa [e] using hb.symm : x = 0) hn
    rw [e,one_smul] at hb
    rwa [← hb]
  obtain ⟨l,hl,h0⟩ := h.full_direction r.word hx ((by decide : ∀ i, normal i ≠ 0) i)
  have hs : l ∉ support z := by
    intro hl
    rw [mask_support] at hl
    have he := mem_group.mp (mem_inter.mp hl).2
    simp only [arg_point,h0,simple_apply,normal_dot,↓reduceIte,zero_smul] at he
    exact hn he.symm
  have hc := card_lt_card (show support z ⊂ longRow a x from ⟨hu,fun e => hs (e hl)⟩)
  rw [(h.triple r.word hx).1] at hc
  exact mem_support.mp hz (congrFun (no_tiny (w := z) r.cover (r.diff x hx) (hi x hn) hu (by omega)) j)

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {t : Ext}
variable {w : I → F₂} {i : Axis} {x : Vec}

def glance (i : Axis) : Label →ₗ[F₂] Vec where
  toFun := applyLabel (dir i)
  map_add' := apply_label_add _
  map_smul' c X := by ext; simp [applyLabel,mul_add,mul_left_comm]

def track (a : PlaneRows F₂ I) (w : I → F₂) (i : Axis) :=
  (labelsIn a (support w)).map (glance i)

omit [DecidableEq I] in
theorem track_mem {j} (hj : j ∈ support w) : point (arg a i) j ∈ track a w i :=
  ⟨_,labels_mem hj,rfl⟩

omit [Fintype I] [DecidableEq I] in
theorem apply_supported {A : Label} {V : Code F₂ Axis} {i j : Axis} (hij : i ≠ j)
    (hi : glance i A ∈ V) (hj : glance j A ∈ V) : A ∈ copies (Fin 2) V := by
  apply mem_copies.mpr
  intro r
  have he : applyLabel (Pi.single r 1) A = A r := by
    ext; simp [applyLabel,Pi.single_apply]
  rw [← he]
  rcases dirs_span hij (Pi.single r 1) with hu|hu|hu|hu
  · rw [hu,show applyLabel 0 A = 0 by ext;simp [applyLabel]];exact V.zero_mem
  · rw [hu];exact hi
  · rw [hu];exact hj
  rw [hu,apply_add]
  exact V.add_mem hi hj

omit [DecidableEq I] in
theorem lower_two {V : Type} [AddCommGroup V] [Module F₂ V] [Finite V]
    {D : Submodule F₂ V} {x y : V} (hx : x ∈ D) (hy : y ∈ D)
    (hn : x ≠ 0) (hm : y ≠ 0) (hne : x ≠ y) : 2 ≤ finrank F₂ D := by
  classical
  let _ := Fintype.ofFinite D
  let u : D := ⟨x,hx⟩
  let v : D := ⟨y,hy⟩
  have hu : u ≠ 0 := fun h => hn (congrArg Subtype.val h)
  have hv : v ≠ 0 := fun h => hm (congrArg Subtype.val h)
  have huv : u ≠ v := fun h => hne (congrArg Subtype.val h)
  have ht := card_le_univ ({u,v,0} : Finset D)
  simp [hu,hv,huv,binary_size] at ht
  by_contra! hh
  have := ht.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show finrank F₂ D ≤ 1 by omega))
  omega

variable (h : Sharp a b n q t) (r : ReadGroup a n t w q)
include h r

theorem Sharp.marked_in (hx : x ∈ privateRows a n t (support w)) (i : Axis) :
    x ∈ track a w i := by
  obtain ⟨j,hj,he⟩ := h.mark_hit r.word hx i
  exact he ▸ track_mem (i := i) ((h.triple r.word hx).2 hj)

theorem Sharp.track_four (hc : 2 ≤ (privateRows a n t (support w)).card) :
    ∃ V : Code F₂ Axis, finrank F₂ V = 2 ∧ labelsIn a (support w) = copies (Fin 2) V ∧
      ∀ i, track a w i = V := by
  obtain ⟨V,hV,hE⟩ := (span_room (fun _ hx => (mem_privateRows.mp hx).1)
    (fun _ hx => h.whole r.word hx) hc).2 r.high
  refine ⟨V,hV,hE,fun i => ?_⟩
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨A,hA,rfl⟩
    rw [hE] at hA
    have hu : glance i A = ∑ r, dir i r • A r := by ext; simp [glance,applyLabel]
    rw [hu]
    exact V.sum_mem fun r _ => V.smul_mem _ (mem_copies.mp hA r)
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hc
  rw [hV]
  exact lower_two (h.marked_in r hx _) (h.marked_in r hy _)
    (mem_privateRows.mp hx).1 (mem_privateRows.mp hy).1 hxy

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {t : Ext}
variable {w : I → F₂} {i : Axis} {x : Vec}
variable (h : Sharp a b n q t) (r : ReadGroup a n t w q)
include h r

omit h in
theorem ReadGroup.nonempty : (privateRows a n t (support w)).Nonempty :=
  card_pos.mp (by have := r.precise;have := r.low;omega)

theorem Sharp.track_three (hc : width (plane a) (support w) = 3) (i : Axis) :
    finrank F₂ (track a w i) ≤ 2 ∧
      (Quiet a n w i → finrank F₂ (track a w i) ≤ 1) := by
  obtain ⟨x,hx⟩ := r.nonempty
  have hn := (mem_privateRows.mp hx).1
  let L := labelsIn a (support w)
  let K := L ⊓ LinearMap.ker (glance i)
  let A := simpleLabel (normal i) x
  have ha : A ∈ K := by
    refine ⟨h.whole r.word hx _,LinearMap.mem_ker.mpr ?_⟩
    change applyLabel (dir i) _ = _
    simp only [A,simple_apply,normal_dot,↓reduceIte,zero_smul]
  have haz : A ≠ 0 := by
    obtain ⟨p,hp⟩ := Function.ne_iff.mp ((by decide : ∀ i, normal i ≠ 0) i)
    obtain ⟨l,hl⟩ := Function.ne_iff.mp hn
    exact fun e => mul_ne_zero hp hl (congrFun (congrFun e p) l)
  have he : finrank F₂ (track a w i) + finrank F₂ K = 3 :=
    (map_dim L (glance i)).trans ((labelsIn_dim _ _).trans hc)
  have hk : 0 < finrank F₂ K := Nat.pos_of_ne_zero (Submodule.finrank_eq_zero.not.mpr
    (fun e => haz (by simpa [e] using ha)))
  refine ⟨by omega,fun hi => ?_⟩
  obtain ⟨j,hj,hj'⟩ := h.extra_hit r hx hi
  obtain ⟨z,hz⟩ := simple_nonzero i
  let B := label a j + simpleLabel z x
  have hb : B ∈ K := by
    refine ⟨L.add_mem (labels_mem (mem_sdiff.mp hj).1) (h.whole r.word hx _),LinearMap.mem_ker.mpr ?_⟩
    change applyLabel (dir i) B = _
    rw [arg_point] at hj'
    rw [show B = _ from rfl,apply_label_add,hj',simple_apply,hz,one_smul,ZModModule.add_self]
  have hne (v) : B ≠ simpleLabel v x := by
    intro he
    apply (mem_sdiff.mp hj).2
    refine mem_biUnion.mpr ⟨x,hx,in_longRow.mpr ⟨v+z,?_⟩⟩
    have hu : simpleLabel (v+z) x = simpleLabel v x + simpleLabel z x := by
      ext; simp [simpleLabel,add_mul]
    rw [hu,← he]
    simp [B,add_assoc,ZModModule.add_self]
  have hbz : B ≠ 0 := by simpa [show simpleLabel 0 x = 0 by ext;simp [simpleLabel]] using hne 0
  have := lower_two hb ha hbz haz (hne (normal i))
  omega

theorem Sharp.track_dim (i : Axis) : finrank F₂ (track a w i) ≤ 2 := by
  rcases Nat.eq_or_lt_of_le r.low with he|he
  · exact (h.track_three r he.symm i).1
  obtain ⟨_,hd,_,hT⟩ := h.track_four r (by have := r.precise;omega)
  rw [hT,hd]

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {t : Ext}
variable {w : I → F₂} {i : Axis} {x : Vec}
variable (h : Sharp a b n q t) (r : ReadGroup a n t w q)
include h r

theorem Sharp.quiet_one (hc : width (plane a) (support w) = 3)
    {V : Code F₂ Axis} (hi : Quiet a n w i) (hx : x ∈ privateRows a n t (support w))
    (hv : x ∈ V) : track a w i ≤ V := by
  let L := Submodule.span F₂ {x}
  have hh : L ≤ track a w i :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (h.marked_in r hx _))
  have he : finrank F₂ L = 1 := finrank_span_singleton (mem_privateRows.mp hx).1
  rw [← Submodule.eq_of_le_of_finrank_le hh (by rw [he];exact (h.track_three r hc _).2 hi)]
  exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)

theorem Sharp.quiet_three (hc : width (plane a) (support w) = 3) :
    (quietSet a n w).card ≤ 1 := by
  by_contra! hh
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hh
  obtain ⟨x,hx⟩ := r.nonempty
  let V := Submodule.span F₂ {x}
  have hv : x ∈ V := Submodule.mem_span_singleton_self _
  have hu : labelsIn a (support w) ≤ copies (Fin 2) V := fun A hA =>
    apply_supported hij
      (h.quiet_one r hc (mem_quietSet.mp hi) hx hv ⟨A,hA,rfl⟩)
      (h.quiet_one r hc (mem_quietSet.mp hj) hx hv ⟨A,hA,rfl⟩)
  have he : finrank F₂ V = 1 := finrank_span_singleton (mem_privateRows.mp hx).1
  have hh := Submodule.finrank_mono hu
  rw [labelsIn_dim,hc,copies_dim,he] at hh
  exact absurd hh (by decide)

theorem Sharp.quiet_four (ha : Plenty a q) (hc : 2 ≤ (privateRows a n t (support w)).card) :
    (quietSet a n w).card ≤ 2 := by
  obtain ⟨V,hV,hE,_⟩ := h.track_four r hc
  have hw := ha.2 _ (support_lit r.word) _ hV.le hE.le
  let u := (privateRows a n t (support w)).biUnion (longRow a)
  have hs : u ⊆ support w := by
    intro i hi
    obtain ⟨x,hx,he⟩ := mem_biUnion.mp hi
    exact (h.triple r.word hx).2 he
  have hu : 6 ≤ u.card := by
    have he : Set.PairwiseDisjoint ↑(privateRows a n t (support w)) (longRow a) :=
      fun x _ y _ hxy => disjoint_left.mpr fun _ hi hj => hxy (h.row_unique hi hj)
    unfold u
    rw [card_biUnion he,sum_congr rfl (fun x hx => (h.triple r.word hx).1),sum_const,smul_eq_mul]
    omega
  have hl : (SpareRows a n t w).card ≤ 2 := by
    change (support w \ u).card ≤ 2
    rw [card_sdiff_of_subset hs]
    omega
  by_contra! hh
  have hq (i) : Quiet a n w i := mem_quietSet.mp (by
    rw [eq_univ_of_card _ (show (quietSet a n w).card = Fintype.card Axis from
      le_antisymm (card_le_univ _) hh)]
    exact mem_univ _)
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hc
  obtain ⟨j,hj,_⟩ := h.extra_hit r hx (hq 0)
  have hr (i : Axis) : applyLabel (dir i) (label a j) = x ∨ applyLabel (dir i) (label a j) = y := by
    obtain ⟨p,hp,hp'⟩ := h.extra_hit r hx (hq i)
    obtain ⟨l,hl',hl''⟩ := h.extra_hit r hy (hq i)
    have hne : p ≠ l := fun e => hxy (hp'.symm.trans (e.symm ▸ hl''))
    have he : ({p,l} : Finset I) = SpareRows a n t w :=
      eq_of_subset_of_card_le (by intro z hz; simp only [mem_insert,mem_singleton] at hz;rcases hz with rfl|rfl;exact hp;exact hl') (by simpa [hne] using hl)
    rw [← he,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact Or.inl hp'
    exact Or.inr hl''
  have h0 := hr 0
  have h1 := hr 1
  have h2 := hr 2
  rw [show dir 2 = dir 0 + dir 1 from by decide,apply_add] at h2
  have hn := (mem_privateRows.mp hx).1
  have hm := (mem_privateRows.mp hy).1
  rcases h0 with e|e <;> rcases h1 with f|f <;> simp [e,f,ZModModule.add_self,Ne.symm hn,Ne.symm hm,hn,hm] at h2

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {t : Ext}
variable {w : I → F₂} {i : Axis} {x : Vec}

theorem mask_glance (a : PlaneRows F₂ I) (i p : Axis) (w : I → F₂) :
    ∑ z : Vec, z p • mask (group (arg a i) z) w = arg a i p * w := by
  ext j
  simp [Finset.sum_apply,mask,point,mul_ite]

omit [DecidableEq I] in
theorem Neat.glance_rel (h : Neat a b n q) (hw : w ∈ rows q) (i p : Axis) :
    arg a i p * w ∈ perp (rows n) := by
  apply h.orth
  apply Submodule.mul_mem_mul _ hw
  have he : arg a i p = ∑ r, dir i r • a r p := by ext; simp [arg,label,applyLabel]
  rw [he]
  exact Submodule.sum_mem _ (fun r _ => Submodule.smul_mem _ _ (row_mem (flat a) (r,p)))

theorem Neat.two_noisy (h : Neat a b n q) (hw : w ∈ rows q) (hi : ¬Quiet a n w i) :
    ∃ x y : Vec, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧
      mask (group (arg a i) x) w ∉ perp (rows n) ∧ mask (group (arg a i) y) w ∉ perp (rows n) := by
  unfold Quiet at hi
  push Not at hi
  obtain ⟨x,hx,hx'⟩ := hi
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hx
  have hp := (bits _).resolve_left hp
  by_contra! hh
  have he := h.glance_rel hw i p
  rw [← mask_glance,← add_sum_erase _ _ (mem_univ x),hp,one_smul] at he
  apply hx'
  refine (Submodule.add_mem_iff_left _ ?_).mp he
  apply Submodule.sum_mem
  intro y hy
  by_cases hn : y = 0
  · simp [hn]
  exact Submodule.smul_mem _ _ (hh x y hx hn (mem_erase.mp hy).1.symm hx')

theorem noisy_track (h : mask (group (arg a i) x) w ∉ perp (rows n)) : x ∈ track a w i := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (show mask (group (arg a i) x) w ≠ 0 from
    fun he => h (he.symm ▸ (perp (rows n)).zero_mem))
  have hs := mem_support.mpr hj
  rw [mask_support] at hs
  obtain ⟨hw,he⟩ := mem_inter.mp hs
  rw [← mem_group.mp he]
  exact track_mem hw

variable {v : I → F₂}

theorem Neat.matching (h : Neat a b n q) (ht : Regular t) (r : ReadGroup a n t w q)
    (s : ReadGroup a n t v q) (hi : ¬Quiet a n w i) (hd : Quiet a n (w+v) i) :
    track a w i = track a v i := by
  obtain ⟨x,y,hx,hy,hxy,h1,h2⟩ := h.two_noisy r.word hi
  have hh (z : Vec) (hz : z ≠ 0) (hn : mask (group (arg a i) z) w ∉ perp (rows n)) :
      z ∈ (track a w i ⊓ track a v i : Code F₂ Axis) := by
    refine ⟨noisy_track hn,noisy_track (n := n) ?_⟩
    intro he
    have hu := hd z hz
    rw [show mask (group (arg a i) z) (w+v) = mask (group (arg a i) z) w +
        mask (group (arg a i) z) v from by ext j; simp [mask];split <;> simp] at hu
    exact hn ((Submodule.add_mem_iff_left _ he).mp hu)
  have he := lower_two (hh _ hx h1) (hh _ hy h2) hx hy hxy
  have H := h.sharp ht
  exact (Submodule.eq_of_le_of_finrank_le inf_le_left ((H.track_dim r i).trans he)).symm.trans
    (Submodule.eq_of_le_of_finrank_le inf_le_right ((H.track_dim s i).trans he))

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {t : Ext}
variable {w : I → F₂} {i : Axis} {x : Vec}
variable (h : Sharp a b n q t) (r : ReadGroup a n t w q)
include h r

theorem Sharp.quiet_bound (ha : Plenty a q) :
    (quietSet a n w).card ≤ (privateRows a n t (support w)).card := by
  by_cases hh : 2 ≤ (privateRows a n t (support w)).card
  · exact (h.quiet_four r ha hh).trans hh
  have he := r.precise
  have hl := r.low
  have := h.quiet_three r (by omega)
  omega

theorem Sharp.common_space {j : Axis} (hij : i ≠ j)
    (hj : Quiet a n w j ∨ track a w j = track a w i) :
    labelsIn a (support w) ≤ copies (Fin 2) (track a w i) := by
  by_cases hh : 2 ≤ (privateRows a n t (support w)).card
  · obtain ⟨V,_,he,hT⟩ := h.track_four r hh
    rw [he,hT]
  obtain ⟨x,hx⟩ := r.nonempty
  have hv : track a w j ≤ track a w i := by
    rcases hj with hj|hj
    · exact h.quiet_one r (by have := r.precise;have := r.low;omega) hj hx (h.marked_in r hx _)
    exact hj.le
  exact fun A hA => apply_supported hij ⟨A,hA,rfl⟩ (hv ⟨A,hA,rfl⟩)

open Classical in
noncomputable def tied (a : PlaneRows F₂ I) (n : Axis × Axis → I → F₂) (w v : I → F₂) :=
  univ.filter (fun i => ¬Quiet a n w i ∧ ¬Quiet a n v i ∧ track a w i = track a v i)

omit h r in
@[simp] theorem mem_tied {v} : i ∈ tied a n w v ↔
    ¬Quiet a n w i ∧ ¬Quiet a n v i ∧ track a w i = track a v i := by classical simp [tied]

omit h r in
theorem tied_plane {v : I → F₂} (s : ReadGroup a n t v q) (r : ReadGroup a n t w q)
    (H : Sharp a b n q t) (hd : Disjoint (privateRows a n t (support w))
      (privateRows a n t (support v))) {j} (hi : i ∈ tied a n w v) (hj : j ∈ tied a n w v) :
    track a w j = track a w i := by
  obtain ⟨x,hx⟩ := r.nonempty
  obtain ⟨y,hy⟩ := s.nonempty
  have hh (l) (hl : l ∈ tied a n w v) : y ∈ track a w l :=
    (mem_tied.mp hl).2.2.ge (H.marked_in s hy _)
  have he := lower_two (D := track a w i ⊓ track a w j)
    (x := x) (y := y) ⟨H.marked_in r hx _,H.marked_in r hx _⟩ ⟨hh _ hi,hh _ hj⟩
    (mem_privateRows.mp hx).1 (mem_privateRows.mp hy).1 (fun e => disjoint_left.mp hd hx (e.symm ▸ hy))
  exact (Submodule.eq_of_le_of_finrank_le inf_le_right ((H.track_dim r j).trans he)).symm.trans
    (Submodule.eq_of_le_of_finrank_le inf_le_left ((H.track_dim r i).trans he))

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {t : Ext}
variable {w : I → F₂} {i : Axis} {x : Vec}
variable {v : I → F₂} (h : Neat a b n q) (ht : Regular t) (ha : Plenty a q)
    (hd : Duo (rows q) w v) (r : ReadGroup a n t w q) (s : ReadGroup a n t v q)
include h ht ha hd r s

theorem Neat.no_common {j l} (hi : i ∈ tied a n w v) (hj : i ≠ j) (hl : i ≠ l)
    (hw : Quiet a n w j ∨ track a w j = track a w i)
    (hv : Quiet a n v l ∨ track a v l = track a v i) : False := by
  have H := h.sharp ht
  have hx := H.common_space r hj hw
  have hy := H.common_space s hl hv
  rw [← (mem_tied.mp hi).2.2] at hy
  have hh : labelsIn a (lit q) ≤ copies (Fin 2) (track a w i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have hu : j.val ∈ support w ∪ support v := (hd.lit_eq h.two).le j.property
    exact (mem_union.mp hu).elim (fun hj => hx (labels_mem hj)) (fun hj => hy (labels_mem hj))
  have he := Submodule.finrank_mono hh
  rw [labelsIn_dim,copies_dim,Fintype.card_fin] at he
  change width (plane a) (lit q) ≤ 2 * finrank F₂ (track a w i) at he
  have := H.track_dim r i
  have := h.high ht ha
  omega

theorem Neat.tie_count (hs : Disjoint (privateRows a n t (support w)) (privateRows a n t (support v))) :
    (quietSet a n w).card + (quietSet a n v).card + (tied a n w v).card ≤
      (privateRows a n t (support w)).card + (privateRows a n t (support v)).card := by
  have H := h.sharp ht
  have h1 := H.quiet_bound r ha
  have h2 := H.quiet_bound s ha
  have h3 := card_pos.mpr r.nonempty
  have h4 := card_pos.mpr s.nonempty
  have hu : (tied a n w v).card ≤ 1 := by
    by_contra! hh
    obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hh
    have he := tied_plane s r H hs hi hj
    exact h.no_common ht ha hd r s hi hij hij (.inr he)
      (.inr (by rw [← (mem_tied.mp hi).2.2,← (mem_tied.mp hj).2.2,he]))
  by_contra! hh
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (tied a n w v).card by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (quietSet a n w).card by omega)
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (quietSet a n v).card by omega)
  have he := mem_tied.mp hi
  exact h.no_common ht ha hd r s hi (fun e => he.1 (mem_quietSet.mp (e.symm ▸ hj)))
    (fun e => he.2.1 (mem_quietSet.mp (e.symm ▸ hl))) (.inl (mem_quietSet.mp hj))
    (.inl (mem_quietSet.mp hl))

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {t : Ext}
variable {w : I → F₂} {i : Axis} {x : Vec}

variable (h : Sharp a b n q t)
include h

theorem Sharp.row_pair (hx : x ∈ privateRows a n t univ) : 2 ≤ (longRow a x).card := by
  obtain ⟨hn,j,_,hj,hr⟩ := mem_privateRows.mp hx
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hn
  rw [h.good.row_eq a ((bits _).resolve_left hp)] at hr ⊢
  exact (h.presence hj hr).trans (card_le_card inter_subset_right)

theorem Sharp.zero_lower {v : I → F₂} (r : ReadGroup a n t w q) (s : ReadGroup a n t v q)
    (hs : Disjoint (privateRows a n t (support w)) (privateRows a n t (support v))) :
    10 + ((privateRows a n t (support w)).card + (privateRows a n t (support v)).card) ≤
      ∑ i, (zeroAt a i).card := by
  classical
  let X := privateRows a n t univ
  let T := privateRows a n t (support w) ∪ privateRows a n t (support v)
  have he : T ⊆ X := by
    intro x hx
    unfold T at hx
    rw [← private_union] at hx
    obtain ⟨hn,j,_,hj,hr⟩ := mem_privateRows.mp hx
    exact mem_privateRows.mpr ⟨hn,j,mem_univ _,hj,hr⟩
  have hc : T.card = (privateRows a n t (support w)).card +
      (privateRows a n t (support v)).card := card_union_of_disjoint hs
  have hl : X.biUnion (longRow a) ⊆ univ.biUnion (zeroAt a) := by
    intro j hj
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hj
    obtain ⟨z,hz⟩ := in_longRow.mp hx
    obtain ⟨i,hi⟩ := simple_root z
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_group.mpr
      (by rw [arg_point,hz,simple_apply,hi,zero_smul])⟩
  have hp : Set.PairwiseDisjoint ↑X (longRow a) :=
    fun x _ y _ hxy => disjoint_left.mpr fun _ hi hj => hxy (h.row_unique hi hj)
  apply le_trans _ ((card_le_card hl).trans card_biUnion_le)
  rw [card_biUnion hp,← hc]
  have hh (x) (hx : x ∈ X) :
      2 + (if x ∈ T then 1 else 0) ≤ (longRow a x).card := by
    split
    · next hu =>
      rcases mem_union.mp hu with hx|hx
      · exact (h.triple r.word hx).1.ge
      exact (h.triple s.word hx).1.ge
    simpa using h.row_pair hx
  apply le_trans _ (sum_le_sum hh)
  rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr he,sum_const,smul_eq_mul,mul_one]
  have := h.five
  unfold X
  omega

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {t : Ext}
variable {w : I → F₂} {i : Axis} {x : Vec}

def Calm (a : PlaneRows F₂ I) (n : Axis × Axis → I → F₂) (q : Axis → I → F₂) :=
  ∀ i, (zeroAt a i).card ≤ 5 ∧
    (5 ≤ (zeroAt a i).card → ∀ w ∈ rows q, Quiet a n w i) ∧
    (4 ≤ (zeroAt a i).card → ∀ w ∈ rows q, ∀ v ∈ rows q,
      ¬Quiet a n w i → ¬Quiet a n v i → Quiet a n (w+v) i)

variable {v : I → F₂} (h : Neat a b n q) (ht : Regular t) (ha : Plenty a q)
    (hc : Calm a n q)

include h ht hc in
theorem Neat.zero_upper (r : ReadGroup a n t w q) (s : ReadGroup a n t v q) :
    ∑ i, (zeroAt a i).card ≤
      9 + ((quietSet a n w).card + (quietSet a n v).card + (tied a n w v).card) := by
  classical
  let f := fun (X : Finset Axis) (i : Axis) => if i ∈ X then 1 else 0
  have he (X : Finset Axis) : X.card = ∑ i, f X i := by
    simp [f]
  have h9 : 9 = ∑ _ : Axis, 3 := by decide
  rw [h9,he (quietSet a n w),he (quietSet a n v),he (tied a n w v),
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  obtain ⟨hl,hh,hu⟩ := hc i
  have he (h1 : ¬Quiet a n w i) (h2 : ¬Quiet a n v i) (h3 : 4 ≤ (zeroAt a i).card) :
      track a w i = track a v i := h.matching ht r s h1 (hu h3 _ r.word _ s.word h1 h2)
  have := fun h5 => hh h5 w r.word
  have hv := fun h5 => hh h5 v s.word
  simp only [f,mem_quietSet,mem_tied]
  split_ifs <;> grind

include h ha hc in
theorem Neat.impossible : False := by
  obtain ⟨t,ht⟩ := regular_exists
  obtain ⟨w,v,hd,hr,hs,he⟩ := h.paired ht ha
  have r := h.readGroup ht hd hr he
  have s := h.readGroup ht hd.swap hs he.symm
  have h1 := (h.sharp ht).zero_lower r s he
  have h2 := h.zero_upper ht hc r s
  have h3 := h.tie_count ht ha hd r s he
  omega

end Lemmata.MatmulRank23.Binary.Code
