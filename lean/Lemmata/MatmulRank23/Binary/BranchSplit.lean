module

public import Lemmata.MatmulRank23.Binary.BranchPlane

@[expose] public section

/-!
# Incidence under rotation

Follow each pair of tip positions in the rotated configuration and bound the overlap of the
two joint sets.
-/

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}

theorem ExactBlock.full_at_nine (h : ExactBlock d a b c u p T s 13)
    (hb : NineBound) (hn : ¬ShortNine) : width (rows (table d c)) s = 9 := by
  rcases (h.thirteen rfl).2 with he | ⟨he,l,r,hl,hw⟩
  · exact he
  obtain ⟨hs,hc,_⟩ := h.nine_pair he hl hw (h.scheme.cycle.cycle.global hb) (h.scheme.cycle.global hb)
  obtain ⟨_,_,t,_,ht,_,hh,hz⟩ := h.narrow_bit he hl hw
  rw [← hs,or_self] at hz
  exact (hn ⟨_,_,_,_,_,_,_,h.scheme,h.pivot,le_antisymm ((card_le_card hz).trans hc.le) ht,
    lost_zero_width.mpr hz,hh⟩).elim

theorem Branch.distinct_lines (h : Branch d a b c s) (hn : ¬ShortNine) {f : Fin 2 → Vec}
    (hf : ∀ r, f r ≠ 0)
    (he : ∀ r i, i ∈ coreSet d a s → label (trim d c) i r = 0 ∨ label (trim d c) i r = f r) :
    f 0 ≠ f 1 := by
  intro hd
  obtain ⟨_,H⟩ := h.next_block
  obtain ⟨p,hp⟩ := Function.ne_iff.mp (hf 0)
  have hl : Narrow (projected d c (basisVec 0) 0) (coreSet d a s)ᶜ (f 0) p := by
    rw [trim_eq]
    have hp := (bits _).resolve_left hp
    refine ⟨hp,?_⟩
    intro r j i hi
    have hh : f r = f 0 := by fin_cases r; rfl; exact hd.symm
    change label (trim d c) i r j = f 0 j * label (trim d c) i r p
    rcases he r i (notMem_compl.mp hi) with hh'|hh' <;> simp [hh',hh,hp]
  have hw := H.full_at_nine h.nine hn
  have P := H.scheme.slice H.pivot
  have := P.local_cost (k := 5) H.plane.2 (P.square_find hl)
  have := H.size
  omega

theorem Branch.step (h : Branch d a b c s) (hn : ¬ShortNine) :
    ∃ e : Frame, Branch d a (rowChange d e b) (colChange d (covec e) c) s ∧
      Branch d (colChange d (covec e) c) a (rowChange d e b) (coreSet d a s)ᶜ := by
  obtain ⟨f,hf,he⟩ := h.row_lines
  obtain ⟨e,h1,h2⟩ := long_basis (hf 0) (hf 1) (h.distinct_lines hn hf he)
  have H := h.scheme.cycle.turn e
  refine ⟨e,H.cycle.cycle.make_branch h.nine hn h.size h.outside,
    H.make_branch h.nine hn (by rw [card_compl,Fintype.card_fin,h.core_card]) ?_⟩
  rw [trim_change]
  intro i hi
  apply axes_iff.mpr
  intro r
  have hm : label (reframe e (trim d c)) i r = e.equivFun (label (trim d c) i r) := by
    funext j
    exact reframe_entry e (trim d c) r j i
  rw [hm]
  rcases he r i (notMem_compl.mp hi) with hz|hz
  · simp [hz]
  rw [hz]
  fin_cases r <;> simp [← h1,← h2,Basis.equivFun_self]

theorem Branch.rotate (h : Branch d a b c s) (hn : ¬ShortNine) :
    ∃ b' c', Branch d a b' c' s ∧ Branch d c' a b' (coreSet d a s)ᶜ := by
  obtain ⟨_,h1,h2⟩ := h.step hn
  exact ⟨_,_,h1,h2⟩

def tooth (r k : Fin 2) : Axis := if k = 0 then 0 else r.succ

theorem tooth_inj (r : Fin 2) : Function.Injective (tooth r) := by
  unfold Function.Injective tooth
  fin_cases r <;> decide

theorem dual_total {I : Type} [Fintype I] (hc : Fintype.card I = 2)
    {l n : Fin 2 → I → F₂} (hd : ∀ i j, l i ⬝ᵥ n j = if i = j then 1 else 0)
    {x} (hx : ∀ i, l i ⬝ᵥ x = 0) : x = 0 := by
  have he : rows n = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [dual_dim hd,finrank_pi,hc,Fintype.card_fin])
  exact dual_zero hd (by rw [he];trivial) hx

abbrev tipRead (d a s) (r) (z : Word) := restrict F₂ (tipSet d a s r) z
abbrev toothRow (d c) (r k : Fin 2) := coord d c r.succ (tooth r k)

namespace Branch

variable (h : Branch d a b c s)
variable (g : Branch d c a b (coreSet d a s)ᶜ)
include h g

theorem tip_read (r t k : Fin 2) (j l : Axis) :
    tipRead d a s r (toothRow d c t k) ⬝ᵥ tipRead d a s r (coord d b j l) =
      if r.succ = l ∧ r = t ∧ j = tooth t k then 1 else 0 := by
  have hs : SupportedOn (tipSet d a s r) (armBit d a r * toothRow d c t k) := by
    intro i hi
    by_cases hc : i ∈ coreSet d a s
    · have he := axes_iff.mp (g.outside i (fun hh => mem_compl.mp hh hc)) t
      fin_cases k
      · exact mul_eq_zero_of_right _ he.1
      exact mul_eq_zero_of_right _ he.2
    by_cases hh : i ∈ s
    · have hz : armBit d a r i = 0 := not_not.mp fun ht => hi (mem_tip_iff.mpr ⟨hh,
        fun u => not_not.mp fun h => hc (mem_core_iff.mpr ⟨hh,u,h⟩),ht⟩)
      simp [hz]
    exact mul_eq_zero_of_left ((h.fork.off r).2 i hh) _
  have he : tipRead d a s r (toothRow d c t k) =
      tipRead d a s r (armBit d a r * toothRow d c t k) := by
    funext i
    exact (one_mul _).symm.trans (congrArg (· * toothRow d c t k i)
      ((bits _).resolve_left (mem_tip_iff.mp i.property).2.2).symm)
  rw [he,tipRead,tipRead,restricted_dot, sum_subset (subset_univ _) (by
    intro i _ hi; rw [hs i hi,zero_mul])]
  have hh := h.scheme r.succ l r.succ j (t.succ,tooth t k)
  simpa only [armBit,toothRow,table,dotProduct,Pi.mul_apply,mul_right_comm,Prod.mk.injEq,Fin.succ_inj]
    using hh

theorem tip_dual (r i j : Fin 2) :
    tipRead d a s r (toothRow d c r i) ⬝ᵥ tipRead d a s r (coord d b (tooth r j) r.succ) =
      if i = j then 1 else 0 := by
  rw [h.tip_read g]
  simp [(tooth_inj r).eq_iff,eq_comm]

theorem tip_column {r : Fin 2} {i} (hi : i ∈ tipSet d a s r) (j l) (hl : r.succ ≠ l) :
    coord d b j l i = 0 := by
  have he : tipRead d a s r (coord d b j l) = 0 :=
    dual_total ((Fintype.card_coe _).trans (h.tip_card r)) (h.tip_dual g r)
      (by intro k;rw [h.tip_read g,ite_eq_right (fun ht => hl ht.1)])
  exact congrFun he ⟨i,hi⟩

theorem tip_other {r : Fin 2} {i} (hi : i ∈ tipSet d a s r) {t : Fin 2} (ht : t ≠ r) (k) :
    toothRow d c t k i = 0 := by
  have hd (j l) : tipRead d a s r (coord d b (tooth r j) r.succ) ⬝ᵥ tipRead d a s r (toothRow d c r l) =
      if j = l then 1 else 0 := by rw [dotProduct_comm,h.tip_dual g];simp [eq_comm]
  have he : tipRead d a s r (toothRow d c t k) = 0 :=
    dual_total ((Fintype.card_coe _).trans (h.tip_card r)) hd
      (by intro j;rw [dotProduct_comm,h.tip_read g,ite_eq_right (fun hh => ht hh.2.1.symm)])
  exact congrFun he ⟨i,hi⟩

omit h g in
theorem tip_out {r} {i} (hi : i ∈ tipSet d a s r) : i ∈ (coreSet d a s)ᶜ := by
  apply mem_compl.mpr
  intro hc
  obtain ⟨_,j,hj⟩ := mem_core_iff.mp hc
  exact hj ((mem_tip_iff.mp hi).2.1 j)

theorem tip_cases {r} {i} (hi : i ∈ tipSet d a s r) :
    i ∈ armSet d c (coreSet d a s)ᶜ r ∨ i ∈ tipSet d c (coreSet d a s)ᶜ r := by
  have ht := tip_out hi
  by_cases hh : midBit d c r i ≠ 0
  · exact .inl (mem_arm_iff.mpr ⟨ht,hh,h.tip_other g hi (alt_ne r) 0⟩)
  have he (t) : midBit d c t i = 0 := by
    by_cases hr : t = r
    · exact hr.symm ▸ not_not.mp hh
    exact h.tip_other g hi hr 0
  right
  refine mem_tip_iff.mpr ⟨ht,he,?_⟩
  have hn : (⟨i,ht⟩ : ↥((coreSet d a s)ᶜ : Positions)) ∉ centre (cx d c (coreSet d a s)ᶜ) := by
    intro hc
    obtain ⟨j,hj⟩ := (mem_filter.mp hc).2
    exact hj (he j)
  obtain ⟨t,hh',_⟩ := (g.fork.patterns ⟨i,ht⟩).1 hn
  by_cases ht' : t = r
  · subst t;exact hh'
  exact (hh' (h.tip_other g hi ht' 1)).elim

theorem tip_divides (r) :
    (∃ i ∈ tipSet d a s r, i ∈ armSet d c (coreSet d a s)ᶜ r) ∧
    (∃ j ∈ tipSet d a s r, j ∈ tipSet d c (coreSet d a s)ᶜ r) := by
  constructor
  · by_contra! hh
    have hz : tipRead d a s r (toothRow d c r 0) = 0 :=
      funext fun i => (mem_tip_iff.mp ((h.tip_cases g i.property).resolve_left (hh _ i.property))).2.1 r
    have := h.tip_dual g r 0 0
    simp [hz] at this
  by_contra! hh
  have hz : tipRead d a s r (coord d b (tooth r 1) r.succ) = 0 :=
    funext fun i => g.zero_arm r ((h.tip_cases g i.property).resolve_right (hh _ i.property)) r _
  have := h.tip_dual g r 1 1
  simp [hz] at this

end Branch

namespace Branch

variable (h : Branch d a b c s)
include h

theorem joint_lower {v : Positions} (hv : v ⊆ jointSet d a s) (hc : 3 ≤ v.card) :
    2 ≤ width (plane (trim d c)) v := by
  by_contra! hh
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < v.card by omega)
  let m := flat (trim d c)
  let D := rows (fun i : v => atPos m i.val)
  have hd : finrank F₂ D ≤ 1 := (span_at m v).le.trans (Nat.le_of_lt_succ hh)
  have hu (j) (hj : j ∈ v) : atPos m j ∈ D := row_mem _ (⟨j,hj⟩ : v)
  have hn (j) (hj : j ∈ v) : atPos m j ≠ 0 :=
    fun he => h.joint_ne j (hv hj) (funext fun r => funext fun l => congrFun he (r,l))
  have he : v ⊆ (jointSet d a s).filter fun j => label (trim d c) j = label (trim d c) i := by
    intro j hj
    have := unique_word hd (hu j hj) (hu i hi) (hn j hj) (hn i hi)
    exact mem_filter.mpr ⟨hv hj,funext fun r => funext fun l => congrFun this (r,l)⟩
  have := (card_le_card he).trans (h.few _)
  omega

theorem joint_full : 5 ≤ width (rows (table d c)) (jointSet d a s) := by
  obtain ⟨q,H,hv⟩ := h.central
  let J := joint (cx d a s)
  let l := rootRows (table d c) s
  let n := nextRows (table d c) s
  choose w hw he using fun i => H.match_joint hv 0 (basisVec i)
  let u := fun i => cx d a s 0 * w i
  have hz (i) (t) (ht : t ∉ J) : u i t = 0 := by
    by_cases hc : t ∈ centre (cx d a s)
    · exact mul_eq_zero_of_right _ ((mem_shorten.mp (hw i)).2 t (mem_sdiff.mpr ⟨hc,ht⟩))
    exact mul_eq_zero_of_left (not_not.mp fun hn => hc (mem_filter.mpr ⟨mem_univ _,0,hn⟩)) _
  have hx (i) (z : s → F₂) :
      restrict F₂ J (u i) ⬝ᵥ restrict F₂ J z = u i ⬝ᵥ z := by
    rw [restricted_dot,sum_subset (subset_univ _) (by intro t _ ht; rw [hz i t ht,zero_mul])]
    rfl
  have hd (i j) : restrict F₂ J (u i) ⬝ᵥ restrict F₂ J (l j) = if i = j then 1 else 0 := by
    rw [hx,he i j,basisVec_apply];simp [eq_comm]
  have hq (i) : ∀ z ∈ puncture (rows n) J, restrict F₂ J (u i) ⬝ᵥ z = 0 := by
    rintro _ ⟨z,hz,rfl⟩
    rw [hx,dotProduct_comm]
    exact H.body_orth (hw i).1 0 _ hz
  have hi : rows (fun j => restrict F₂ J (l j)) ⊔ puncture (rows n) J ≤
      puncture (rows (onSet (table d c) s)) J := by
    apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact ⟨_,row_mem _ (0,j),rfl⟩
    apply Submodule.map_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨r,j⟩,rfl⟩
    exact row_mem _ (r.succ,j)
  have ht := Submodule.finrank_mono hi
  rw [dual_extra hd hq,Fintype.card_fin] at ht
  have hn : 2 ≤ width (rows n) J := by
    change 2 ≤ width (rows (onSet (flat (trim d c)) s)) J
    rw [width_image_eq]
    exact h.joint_lower (Subset.refl _) (le_trans (by decide : 3 ≤ 5) h.joint_card.ge)
  rw [jointSet,← width_image_eq]
  exact le_trans (Nat.add_le_add_left hn 3) ht

theorem joint_cross (x) (hx : x ∈ rows (table d b)) (y) (hy : y ∈ plane (trim d c)) :
    ∑ i ∈ jointSet d a s, y i * x i = 0 := by
  have he : ∀ i, (midBit d a 0 * x) i * y i =
      if i ∈ jointSet d a s then y i * x i else 0 := by
    intro i
    by_cases hj : i ∈ jointSet d a s
    · simp [hj,(bits _).resolve_left ((mem_joint_iff.mp hj).2 0),mul_comm]
    rw [ite_eq_right hj]
    by_cases ht : midBit d a 0 i = 0
    · simp [ht]
    have hc : i ∈ coreSet d a s := mem_core_iff.mpr ⟨not_not.mp fun hn => ht ((h.fork.off 0).1 i hn),0,ht⟩
    rw [core_eq] at hc
    have hz := h.arms_zero i ((mem_union.mp hc).resolve_right hj)
    obtain ⟨f,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hy
    have ht (p : ShortIndex) : flat (trim d c) p i = 0 := congrFun (congrFun hz p.1) p.2
    simp [Finset.sum_apply,ht]
  have hh : (midBit d a 0 * x) ⬝ᵥ y = 0 := by
    apply dot_zero_rows _ hy
    rintro ⟨t,j⟩
    obtain ⟨f,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hx
    have hz (p : Axis × Axis) : (midBit d a 0 * table d b p) ⬝ᵥ flat (trim d c) (t,j) = 0 := by
      simpa only [midBit,table,flat,trim,Prod.mk.injEq,Ne.symm (Fin.succ_ne_zero t),false_and,and_false,ite_false]
        using h.scheme (Fin.succ (0 : Fin 2)) p.2 0 p.1 (t.succ,j)
    simp [Finset.mul_sum,sum_dotProduct,smul_dotProduct,hz]
  simpa only [dotProduct,he,← sum_filter,filter_mem_eq_inter,univ_inter] using hh

theorem joint_three : width (rows (table d b)) (jointSet d a s) ≤ 3 := by
  have hh := width_orthogonal h.joint_cross
  rw [h.joint_card] at hh
  have := h.joint_lower (Subset.refl _) (by rw [h.joint_card];decide)
  omega

theorem overlap {e : Labels} {v : Positions} {f : Labels} (g : Branch d e f b v) :
    (jointSet d a s ∩ jointSet d e v).card ≤ 3 := by
  let J := jointSet d a s ∩ jointSet d e v
  let D := rows (table d b)
  have he : jointSet d e v ⊆ J ∪ (jointSet d e v \ J) := by
    intro i hi
    by_cases hj : i ∈ J
    · exact mem_union_left _ hj
    exact mem_union_right _ (mem_sdiff.mpr ⟨hi,hj⟩)
  have hh := ((g.joint_full.trans (width_mono D he)).trans (width_union D _ _)).trans
    (Nat.add_le_add ((width_mono D (show J ⊆ jointSet d a s from inter_subset_left)).trans h.joint_three)
      (width_le_card _ _))
  rw [card_sdiff_of_subset (show J ⊆ jointSet d e v from inter_subset_right),g.joint_card] at hh
  change J.card ≤ 3
  omega

theorem line_on_joint {v : Positions} (hv : v ⊆ jointSet d a s) (hc : v.card ≤ 3)
    (hz : ∀ i ∈ jointSet d a s, i ∉ v → label (trim d b) i = 0) :
    ∃ R, R ≠ 0 ∧ ∀ i ∈ jointSet d a s, label (trim d b) i = 0 ∨ label (trim d b) i = R := by
  let m := flat (trim d b)
  have he : width (plane (trim d b)) v + width (plane (trim d c)) v ≤ v.card := by
    apply width_orthogonal
    intro x hx y hy
    have hu : plane (trim d b) ≤ rows (table d b) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨p,rfl⟩
      exact row_mem _ (p.1.succ,p.2)
    rw [sum_subset hv,h.joint_cross x (hu hx) y hy]
    intro i hi hn
    obtain ⟨f,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hx
    have hh (p : ShortIndex) : flat (trim d b) p i = 0 := congrFun (congrFun (hz i hi hn) p.1) p.2
    simp [Finset.sum_apply,hh]
  have hw : width (plane (trim d b)) v ≤ 1 := by
    by_cases hh : v.card = 3
    · have := h.joint_lower hv hh.ge
      omega
    by_contra! hlt
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < v.card by omega)
    have h0 := Submodule.finrank_eq_zero.mp (show width (plane (trim d c)) v = 0 by omega)
    apply h.joint_ne i (hv hi)
    funext r j
    have hm : restrict F₂ v (coord d c r.succ j) ∈ puncture (plane (trim d c)) v :=
      ⟨_,row_mem _ (r,j),rfl⟩
    rw [h0,Submodule.mem_bot] at hm
    exact congrFun hm ⟨i,hi⟩
  have hh : ∃ i ∈ jointSet d a s, label (trim d b) i ≠ 0 := by
    by_contra! ht
    have := h.scheme.cycle.cycle.trim_zero ht
    rw [h.joint_card] at this
    omega
  obtain ⟨i,hi,hn⟩ := hh
  let D := rows (fun i : v => atPos m i.val)
  have hd : finrank F₂ D ≤ 1 := (span_at m v).le.trans hw
  have hu (j) (hj : j ∈ jointSet d a s) (h1 : label (trim d b) j ≠ 0) :
      atPos m j ∈ D ∧ atPos m j ≠ 0 :=
    ⟨row_mem _ (⟨j,not_not.mp fun ht => h1 (hz j hj ht)⟩ : v),
      fun he => h1 (funext fun r => funext fun l => congrFun he (r,l))⟩
  refine ⟨_,hn,fun j hj => or_iff_not_imp_left.mpr fun ht => ?_⟩
  have := unique_word hd (hu j hj ht).1 (hu i hi hn).1 (hu j hj ht).2 (hu i hi hn).2
  exact funext fun r => funext fun l => congrFun this (r,l)

theorem overlap_line {e : Labels} {v : Positions} {f : Labels} (g : Branch d e f b v)
    (hs : jointSet d a s ⊆ coreSet d e v) :
    ∃ R, R ≠ 0 ∧ ∀ i ∈ jointSet d a s, label (trim d b) i = 0 ∨ label (trim d b) i = R := by
  apply h.line_on_joint inter_subset_left (h.overlap g)
  intro i hi hn
  have he := hs hi
  rw [core_eq] at he
  exact g.arms_zero i ((mem_union.mp he).resolve_right (fun hj => hn (mem_inter.mpr ⟨hi,hj⟩)))

theorem pure_tip (hn : ¬ShortNine) {r : Fin 2} {i} (hi : i ∈ tipSet d a s r)
    (j l) (hl : r.succ ≠ l) : coord d b j l i = 0 := by
  obtain ⟨e,H,G⟩ := h.step hn
  let w : Vec := fun t => coord d b t l i
  have he (k) : e k ⬝ᵥ w = 0 := by
    simpa [rowChange,dotProduct,w,Finset.sum_apply] using H.tip_column G hi k l hl
  have hh := congrArg (· ⬝ᵥ w) (e.sum_repr (basisVec j))
  simp only [sum_dotProduct,smul_dotProduct,he,smul_zero,sum_const_zero] at hh
  simpa [basisVec,w] using hh.symm

omit h in
theorem arm_or_joint {i} {r : Fin 2} (hi : i ∈ armSet d a s r) : i ∈ coreSet d a s :=
  mem_core_iff.mpr ⟨(mem_arm_iff.mp hi).1,r,(mem_arm_iff.mp hi).2.1⟩

omit h in
theorem tip_disjoint {i r} (hi : i ∈ tipSet d a s r) : i ∉ coreSet d a s :=
  mem_compl.mp (tip_out hi)

omit h in
theorem arm_unique {i r t} (hi : i ∈ armSet d a s r) (hj : i ∈ armSet d a s t) : r = t := by
  by_contra ht
  rw [alt_of_ne ht] at hi
  exact (mem_arm_iff.mp hi).2.1 (mem_arm_iff.mp hj).2.2

theorem tip_unique {i r t} (hi : i ∈ tipSet d a s r) (hj : i ∈ tipSet d a s t) : r = t := by
  by_contra ht
  rw [alt_of_ne ht] at hi
  exact (mem_tip_iff.mp hi).2.2 (h.tip_alt hj)

variable (g : Branch d c a b (coreSet d a s)ᶜ)
include g

theorem joint_away : jointSet d c (coreSet d a s)ᶜ ⊆ sᶜ := by
  intro i hi
  obtain ⟨hs,he⟩ := mem_joint_iff.mp hi
  apply mem_compl.mpr
  intro ht
  rw [h.parts] at ht
  have hh (r) (hr : i ∈ tipSet d a s r) : False := he (alt r) (h.tip_other g hr (alt_ne r) 0)
  exact (mem_union.mp ((mem_union.mp ht).resolve_left (mem_compl.mp hs))).elim (hh _) (hh _)

theorem split_arm (r) :
    ∃ i j, i ≠ j ∧ armSet d c (coreSet d a s)ᶜ r = {i,j} ∧ i ∈ tipSet d a s r ∧ j ∉ s := by
  obtain ⟨⟨i,hi,hi'⟩,k,hk,hk'⟩ := h.tip_divides g r
  have hik : i ≠ k := fun he => tip_disjoint hk' (arm_or_joint (he ▸ hi'))
  have ht : tipSet d a s r = {i,k} := (eq_of_subset_of_card_le (show {i,k} ⊆ tipSet d a s r from insert_subset hi (singleton_subset_iff.mpr hk))
    (by rw [h.tip_card,card_pair hik])).symm
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < ((armSet d c (coreSet d a s)ᶜ r).erase i).card by rw [card_erase_of_mem hi',g.arm_card];decide)
  obtain ⟨hij,hj⟩ := mem_erase.mp hj
  refine ⟨i,j,hij.symm,(eq_of_subset_of_card_le (show {i,j} ⊆ armSet d c (coreSet d a s)ᶜ r from insert_subset hi' (singleton_subset_iff.mpr hj))
    (by rw [g.arm_card,card_pair hij.symm])).symm,hi,?_⟩
  intro hs
  rw [h.parts] at hs
  have he (t) (hv : j ∈ tipSet d a s t) : False := by
    have hu := (h.tip_cases g hv).resolve_right (fun h => tip_disjoint h (arm_or_joint hj))
    rw [← arm_unique hj hu,ht] at hv
    have := (mem_insert.mp hv).resolve_left hij
    exact tip_disjoint hk' (arm_or_joint ((mem_singleton.mp this) ▸ hj))
  exact (mem_union.mp ((mem_union.mp hs).resolve_left (mem_compl.mp (mem_arm_iff.mp hj).1))).elim (he _) (he _)

end Branch

end Lemmata.MatmulRank23.Binary
