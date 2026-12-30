module

public import Lemmata.MatmulRank23.Binary.PrivateGroups
public import Lemmata.MatmulRank23.Binary.SupportWidth

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {t : Ext}

def labelsIn (a : PlaneRows F₂ I) (s : Finset I) : Submodule F₂ Label :=
  Submodule.span F₂ (Set.range fun i : s => label a i.val)

omit [Fintype I] [DecidableEq I] in
theorem labels_mem {s : Finset I} {i} (hi : i ∈ s) : label a i ∈ labelsIn a s :=
  Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩

omit [Fintype I] [DecidableEq I] in
theorem labelsIn_dim (a : PlaneRows F₂ I) (s : Finset I) :
    finrank F₂ (labelsIn a s) = width (plane a) s := by
  let e : Label ≃ₗ[F₂] (ShortIndex → F₂) := {
    toFun := Function.uncurry
    invFun := Function.curry
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  rw [(e.submoduleMap (labelsIn a s)).finrank_eq,labelsIn,Submodule.map_span,
    ← Set.range_comp,width,plane,puncture_rows,rows_flip]
  rfl

variable (h : Sharp a b n q t)
include h

theorem Sharp.triple {v} (hv : v ∈ rows q) {x} (hx : x ∈ privateRows a n t (support v)) :
    (longRow a x).card = 3 ∧ longRow a x ⊆ support v := by
  obtain ⟨hn,j,hj,hj',hr⟩ := mem_privateRows.mp hx
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hn
  have he := h.good.row_eq a ((bits _).resolve_left hp)
  rw [he] at hr ⊢
  obtain ⟨hh,hu⟩ := h.full_row hj' hr (extend_mem hv) (by simp [extend,mem_support.mp hj])
  exact ⟨hh,fun i hi => mem_support.mpr (by simpa [extend] using (hu i hi).1)⟩

theorem Sharp.three_each {v} (hv : v ∈ rows q) :
    3 * (privateRows a n t (support v)).card ≤ (support v).card := by
  let s := privateRows a n t (support v)
  have he : Set.PairwiseDisjoint ↑s (longRow a) := by
    intro x _ y _ hxy
    exact disjoint_left.mpr fun _ hi hj => hxy (h.row_unique hi hj)
  have hu : s.biUnion (longRow a) ⊆ support v := by
    intro i hi
    obtain ⟨x,hx,hx'⟩ := mem_biUnion.mp hi
    exact (h.triple hv hx).2 hx'
  rw [mul_comm,← smul_eq_mul,← sum_const]
  exact le_trans (sum_le_sum (fun x hx => (h.triple hv hx).1.ge))
    ((card_biUnion he).symm.le.trans (card_le_card hu))

theorem Sharp.whole {v} (hv : v ∈ rows q) {x} (hx : x ∈ privateRows a n t (support v))
    (z : Pair) : simpleLabel z x ∈ labelsIn a (support v) := by
  by_cases hz : z = 0
  · rw [show simpleLabel z x = 0 by ext; simp [simpleLabel,hz]]
    exact Submodule.zero_mem _
  obtain ⟨hc,hs⟩ := h.triple hv hx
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
  rw [← h0,← hw]
  exact labels_mem (hs hi)

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {t : Ext}

def Plenty (a : PlaneRows F₂ I) (q : Axis → I → F₂) : Prop :=
  11 ≤ (lit q).card ∧ ∀ (s : Finset I), s ⊆ lit q → ∀ D : Code F₂ Axis, finrank F₂ D ≤ 2 →
    labelsIn a s ≤ copies (Fin 2) D → s.card ≤ 8

omit [Fintype I] [DecidableEq I] in
theorem span_room {s : Finset I} {X : Finset Vec} (hn : ∀ x ∈ X, x ≠ 0)
    (hh : ∀ x ∈ X, ∀ z, simpleLabel z x ∈ labelsIn a s) (hc : 2 ≤ X.card) :
    4 ≤ width (plane a) s ∧ (width (plane a) s ≤ 4 →
      ∃ D : Code F₂ Axis, finrank F₂ D = 2 ∧ labelsIn a s = copies (Fin 2) D) := by
  let D : Code F₂ Axis := rows (fun x : X => x.val)
  have he (r : Fin 2) (w : Vec) (hw : w ∈ D) : Pi.single r w ∈ labelsIn a s := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x,rfl⟩ := hw
      have h0 : Pi.single r x.val = simpleLabel (Pi.single r 1) x.val := by
        ext u j
        by_cases he : u = r
        · simp [he,simpleLabel]
        simp [Pi.single_eq_of_ne he,simpleLabel]
      rw [h0]
      exact hh x.val x.property _
    | zero => simp
    | add x y _ _ hx hy => rw [Pi.single_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [Pi.single_smul];exact Submodule.smul_mem _ _ hx
  have hl : copies (Fin 2) D ≤ labelsIn a s := by
    intro w hw
    have hu : ∑ r, Pi.single r (w r) = w := by ext r j; fin_cases r <;> simp [Finset.sum_apply,Pi.single_apply]
    rw [← hu]
    exact Submodule.sum_mem _ (fun r _ => he _ _ (mem_copies.mp hw r))
  have hd : 2 ≤ finrank F₂ D := by
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hc
    let _ := Fintype.ofFinite D
    let u : D := ⟨x,row_mem (fun z : X => z.val) ⟨x,hx⟩⟩
    let v : D := ⟨y,row_mem (fun z : X => z.val) ⟨y,hy⟩⟩
    have hu : u ≠ 0 := fun h => hn _ hx (congrArg Subtype.val h)
    have hv : v ≠ 0 := fun h => hn _ hy (congrArg Subtype.val h)
    have huv : u ≠ v := fun h => hxy (congrArg Subtype.val h)
    have ht := card_le_univ ({u,v,0} : Finset D)
    simp [hu,hv,huv,binary_size] at ht
    by_contra! hh
    have := ht.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show finrank F₂ D ≤ 1 by omega))
    omega
  rw [← labelsIn_dim]
  have h1 := Submodule.finrank_mono hl
  rw [copies_dim,Fintype.card_fin] at h1
  change 2 * finrank F₂ D ≤ finrank F₂ (labelsIn a s) at h1
  refine ⟨by omega,fun he => ⟨D,by omega,(Submodule.eq_of_le_of_finrank_le hl ?_).symm⟩⟩
  rw [copies_dim,Fintype.card_fin]
  change finrank F₂ (labelsIn a s) ≤ 2 * finrank F₂ D
  omega

variable (h : Sharp a b n q t) (ha : Plenty a q)
include h ha

theorem Sharp.room {v} (hv : v ∈ rows q) (hl : 3 ≤ width (plane a) (support v))
    (hu : width (plane a) (support v) ≤ 4) :
    (privateRows a n t (support v)).card + 2 ≤ width (plane a) (support v) := by
  by_cases hh : 2 ≤ (privateRows a n t (support v)).card
  · obtain ⟨he,hf⟩ := span_room (fun _ hx => (mem_privateRows.mp hx).1) (fun _ hx => h.whole hv hx) hh
    obtain ⟨D,hd,hD⟩ := hf hu
    have := ha.2 _ (support_lit hv) D hd.le hD.le
    have := h.three_each hv
    omega
  omega

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I k : Type} [Fintype I] [Field k]

theorem width_extend (C : Code k I) {s u : Finset I} (hs : s ⊆ u)
    (he : width C u ≤ width C s) {w} (hw : w ∈ C) (hz : ∀ i ∈ s, w i = 0) :
    ∀ i ∈ u, w i = 0 := by
  have hh : C ⊓ LinearMap.ker (restrict k u) ≤ C ⊓ LinearMap.ker (restrict k s) := by
    refine inf_le_inf_left _ ?_
    intro z h
    exact LinearMap.mem_ker.mpr (funext fun i => congrFun (show restrict k u z = 0 from h) ⟨i,hs i.property⟩)
  have heq := Submodule.eq_of_le_of_finrank_le hh (by
    have := map_dim C (restrict k s)
    have := map_dim C (restrict k u)
    unfold width puncture at he
    omega)
  have hh' : w ∈ C ⊓ LinearMap.ker (restrict k u) := heq.symm ▸
    (show w ∈ C ⊓ LinearMap.ker (restrict k s) from
      ⟨hw,LinearMap.mem_ker.mpr (funext fun i => hz i i.property)⟩)
  exact fun i hi => congrFun (show restrict k u w = 0 from hh'.2) ⟨i,hi⟩

theorem width_contract (C : Code k I) {s u : Finset I}
    (h : ∀ w ∈ C, (∀ i ∈ s, w i = 0) → ∀ i ∈ u, w i = 0) :
    width C u ≤ width C s := by
  have hh : C ⊓ LinearMap.ker (restrict k s) ≤ C ⊓ LinearMap.ker (restrict k u) := by
    intro w hw
    exact ⟨hw.1,LinearMap.mem_ker.mpr (funext fun i => h w hw.1 (fun j hj =>
      congrFun (show restrict k s w = 0 from hw.2) ⟨j,hj⟩) i i.property)⟩
  have := Submodule.finrank_mono hh
  have := map_dim C (restrict k s)
  have := map_dim C (restrict k u)
  unfold width puncture
  omega

variable {a b : PlaneRows F₂ I} {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {t : Ext}
    {x y : I → F₂}

theorem Duo.lit_eq [DecidableEq I] (h : Duo (rows q) x y) (hd : finrank F₂ (rows q) = 2) :
    lit q = support x ∪ support y := by
  refine le_antisymm ?_ (union_subset (support_lit h.left) (support_lit h.right))
  intro i hi
  obtain ⟨r,hr⟩ := (mem_filter.mp hi).2
  by_contra hn
  have hz : x i = 0 ∧ y i = 0 := by simpa using hn
  apply hr
  rcases h.all hd (row_mem q r) with he|he|he|he <;> simp [he,hz.1,hz.2]

variable [DecidableEq I] (h : Neat a b n q) (ht : Regular t)
include h ht

theorem Neat.eval_two (hd : Duo (rows q) x y) (hy : 3 ≤ width (plane a) (support y \ support x)) :
    width (rows (sampleAt a t)) (support x) ≤ 2 := by
  have hh := double_width (rows (sampleAt a t)) (extend_mem hd.left) (extend_mem hd.right)
      (s := support x) (u := support y \ support x) (by simp [extend]) (by simp [extend])
  have he : finrank Ext (rows (sampleAt a t) * rows (extend ∘ q)) = 4 := (h.sharp ht).equality.1
  have := hy.trans (h.sample_width ht _)
  omega

theorem Neat.flat_active (hd : Duo (rows q) x y) (hx : 3 ≤ width (plane a) (support x \ support y))
    (hy : 3 ≤ width (plane a) (support y \ support x))
    (hz : 3 ≤ width (plane a) (support x ∩ support y)) :
    width (plane a) (lit q) ≤ 4 := by
  let M := rows (sampleAt a t)
  have h1 : width M (support x) ≤ 2 := h.eval_two ht hd hy
  have h2 : width M (support y) ≤ 2 := h.eval_two ht hd.swap hx
  have h3 : 2 ≤ width M (support x ∩ support y) := by
    have he := hz.trans (h.sample_width ht _)
    change 3 ≤ 2 * width M (support x ∩ support y) at he
    omega
  apply (h.sample_width ht _).trans
  suffices hh : width M (lit q) ≤ width M (support x) from by
    change 2 * width M _ ≤ _
    omega
  apply width_contract
  intro w hw he i hi
  rw [hd.lit_eq h.two] at hi
  rcases mem_union.mp hi with h'|h'
  · exact he _ h'
  exact width_extend M inter_subset_right (h2.trans h3) hw
    (fun j hj => he _ (mem_inter.mp hj).1) _ h'

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {t : Ext}

theorem private_union (s u : Finset I) : privateRows a n t (s ∪ u) =
    privateRows a n t s ∪ privateRows a n t u := by
  ext x
  simp only [mem_privateRows,mem_union]
  grind

omit [DecidableEq I] in
theorem relations_off {i : I} (hi : i ∉ lit q) : ∀ w ∈ plane a * rows q, w i = 0 := by
  rw [plane,rows_product]
  have hq : ∀ r, q r i = 0 := by simpa [lit] using hi
  intro w hw
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hw
  simp [Finset.sum_apply,hq]

variable {x y : I → F₂}

theorem Neat.relation_floor (h : Neat a b n q) : 6 ≤ finrank F₂ (plane a * rows q) := by
  obtain ⟨x,y,hd,_,hy⟩ := align h.two (plane a)
  rw [inter_comm] at hy
  exact (Nat.add_le_add (h.three hd.left hd.one) (h.exclusive hd.swap hy)).trans
    (double_width (plane a) hd.left hd.right (by simp) (by simp))

variable (h : Neat a b n q) (ht : Regular t) (ha : Plenty a q)
include h ht ha

theorem Neat.high : 5 ≤ width (plane a) (lit q) := by
  have H := h.sharp ht
  have hu := h.relation_floor.trans (H.balance _ _ h.orth (fun _ => relations_off))
  let X := privateRows a n t (lit q)
  have hc : 2 ≤ X.card := by unfold X;omega
  have he (x) (hx : x ∈ X) (z) : simpleLabel z x ∈ labelsIn a (lit q) := by
    obtain ⟨hne,j,hj,hj',hr⟩ := mem_privateRows.mp hx
    obtain ⟨r,hu⟩ := (mem_filter.mp hj).2
    have hv := row_mem q r
    have hl := H.whole hv (mem_privateRows.mpr ⟨hne,j,mem_support.mpr hu,hj',hr⟩) z
    suffices hsub : labelsIn a (support (q r)) ≤ labelsIn a (lit q) from hsub hl
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact labels_mem (support_lit hv i.property)
  by_contra! hh
  obtain ⟨D,hd,he⟩ := (span_room (fun _ hx => (mem_privateRows.mp hx).1) he hc).2 (by omega)
  exact (by have := ha.1;omega : ¬(lit q).card ≤ 8) (ha.2 _ (Subset.refl _) D hd.le he.le)

structure RowGroup (a : PlaneRows F₂ I) (n : Axis × Axis → I → F₂) (t : Ext) (x : I → F₂) :
    Prop where
  low : 3 ≤ width (plane a) (support x)
  high : width (plane a) (support x) ≤ 4
  precise : (privateRows a n t (support x)).card + 2 = width (plane a) (support x)

theorem Neat.paired : ∃ x y, Duo (rows q) x y ∧ RowGroup a n t x ∧ RowGroup a n t y ∧
    Disjoint (privateRows a n t (support x)) (privateRows a n t (support y)) := by
  obtain ⟨x,y,hd,hx,hy⟩ := align h.two (plane a)
  rw [inter_comm] at hy
  have hx := h.exclusive hd hx
  have hy := h.exclusive hd.swap hy
  have hz : width (plane a) (support x ∩ support y) ≤ 2 := by
    by_contra! hh
    exact absurd ((h.high ht ha).trans (h.flat_active ht hd hx hy hh)) (by decide)
  have h1 := h.three hd.left hd.one
  have h2 := h.three hd.right hd.other
  have h3 := (h.sample_width ht (support x)).trans (Nat.mul_le_mul_left 2 (h.eval_two ht hd hy))
  have h4 := (h.sample_width ht (support y)).trans (Nat.mul_le_mul_left 2 (h.eval_two ht hd.swap hx))
  have H := h.sharp ht
  have r1 := H.room ha hd.left h1 h3
  have r2 := H.room ha hd.right h2 h4
  have he := (double_width (plane a) hd.left hd.right (s := support x)
    (u := support y \ support x) (by simp) (by simp)).trans (H.balance _ _ h.orth (fun _ => relations_off))
  rw [← h.full_size hd.swap (by rwa [inter_comm]),hd.lit_eq h.two,private_union] at he
  have hh := card_union_add_card_inter (privateRows a n t (support x)) (privateRows a n t (support y))
  refine ⟨x,y,hd,⟨h1,h3,by omega⟩,⟨h2,h4,by omega⟩,?_⟩
  rw [disjoint_iff_inter_eq_empty,← card_eq_zero]
  omega

end Lemmata.MatmulRank23.Binary.Code
