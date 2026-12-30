module

public import Lemmata.MatmulRank23.Binary.ThirteenCases

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}
variable {a b : PlaneRows F₂ I} {s o : Finset I} {v : Pair} {l : Vec} {p : Axis}

theorem Pivot.plus_two (h : Pivot z q n) (hs : width (rows q) sᶜ ≤ 2) (hl : l p = 1) :
    2 + width (rows (column n l)) s ≤ width (rows n) s := by
  obtain ⟨w,hw,hn,hz⟩ := lost_word (hs.trans_lt (show 2 < finrank F₂ (rows q) by rw [h.q_dim];decide))
  obtain ⟨f,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hw
  obtain ⟨k,hk⟩ : ∃ k, f k ≠ 0 := by
    by_contra! hh
    exact hn (by simp [hh])
  have hk := (bits _).resolve_left hk
  let w := ∑ j, f j • q j
  let x (i : Axis) := restrict F₂ s (z i * w)
  have he (i j k) : x i ⬝ᵥ restrict F₂ s (n (j,k)) = if i = j then f k else 0 := by
    unfold x
    rw [restricted_dot,sum_subset (subset_univ s) (by intro i _ hi; simp [show w i = 0 from hz _ (mem_compl.mpr hi)])]
    change (z i * w) ⬝ᵥ n (j,k) = _
    by_cases hij : i = j <;> simp [w,Finset.mul_sum,sum_dotProduct,smul_dotProduct,h _ _ _,hij]
  let X (i : Fin 2) := x (p.succAbove i) + l (p.succAbove i) • x p
  let Y (j : Fin 2) := restrict F₂ s (n (p.succAbove j,k))
  have hd (i j) : X i ⬝ᵥ Y j = if i = j then 1 else 0 := by
    simp [X,Y,add_dotProduct,smul_dotProduct,he,hk,(Fin.succAbove_ne p j).symm]
  let Q := puncture (rows (column n l)) s
  have hh (i) : ∀ v ∈ Q, X i ⬝ᵥ v = 0 := by
    unfold Q
    rw [← rows_onSet]
    apply dot_zero_rows
    intro j
    simp [onSet,column,X,map_sum,add_dotProduct,smul_dotProduct,dotProduct_sum,dotProduct_smul,
      he,hl,mul_add,sum_add_distrib,mul_ite,CharTwo.add_self_eq_zero]
  have hu : rows Y ⊔ Q ≤ puncture (rows n) s := by
    refine sup_le (Submodule.span_le.mpr ?_) (Submodule.map_mono ?_)
    · rintro _ ⟨i,rfl⟩
      exact ⟨_,row_mem n _,rfl⟩
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (row_mem n (i,j)))
  have hh := Submodule.finrank_mono hu
  rw [dual_extra hd (by assumption),Fintype.card_fin] at hh
  exact hh

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}
variable {a b : PlaneRows F₂ I} {s o : Finset I} {v : Pair} {l : Vec} {p : Axis}

omit [DecidableEq I] in
theorem group_one (q : Axis → I → F₂) (x : Vec) : width (rows q) (group q x) ≤ 1 := by
  let m : Unit → group q x → F₂ := fun _ => 1
  have he : puncture (rows q) (group q x) ≤ rows m := by
    rw [← rows_onSet]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have hh : onSet q (group q x) j = x j • m () := by
      funext i
      change q j i.val = x j * 1
      rw [mul_one]
      exact congrFun (mem_group.mp i.property) j
    rw [hh]
    exact Submodule.smul_mem _ _ (row_mem m ())
  exact (Submodule.finrank_mono he).trans (by simpa using rows_card m)

theorem Stable.local_dimension (h : Stable q D)
    (hl : ∀ w ∈ D, w ≠ 0 → 4 ≤ (support w).card)
    (hu : ∀ x, (group q x).card ≤ 5) (x : Vec) : width D (group q x) ≤ 1 := by
  by_cases hh : ∃ w ∈ D, ∃ i ∈ group q x, w i ≠ 0
  · obtain ⟨w,hw,i,hi,hi'⟩ := hh
    refine le_trans (width_contract D (s := {i}) ?_) (by simpa using width_le_card D {i})
    intro v hv hz j hj
    by_contra ht
    let a := mask (group q x) w
    let b := mask (group q x) v
    have ha := h.localize x hw
    have hb := h.localize x hv
    have h1 := hl a ha (fun e => hi' (by simpa [a,mask,hi] using congrFun e i))
    have h2 := hl b hb (fun e => ht (by simpa [b,mask,hj] using congrFun e j))
    have h3 := hl (a+b) (D.add_mem ha hb) (fun e => hi' (by simpa [a,b,mask,hi,hz i (by simp)] using congrFun e i))
    have h4 : support a ∪ support b ⊆ group q x := by
      simp only [a,b,mask_support]
      exact union_subset inter_subset_right inter_subset_right
    have h5 := (card_le_card h4).trans (hu x)
    have h6 := support_union_weight a b
    omega
  push Not at hh
  refine le_trans (width_contract D (s := ∅) (fun v hv _ => hh v hv)) ?_
  simpa using (width_le_card D ∅).trans (show (∅ : Finset I).card ≤ 1 by simp)


end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}
variable {a b : PlaneRows F₂ I} {s o : Finset I} {v : Pair} {l : Vec} {p : Axis}
variable (h : Stable q D)
    (hl : ∀ w ∈ D, w ≠ 0 → 4 ≤ (support w).card)
    (hu : ∀ x, (group q x).card ≤ 5) (hd : finrank F₂ D = 3)
include h hl hu hd

omit hu in
theorem Stable.next_group (hw : width D s ≤ 2) {F : Finset Vec}
    (hs : ∀ x ∈ F, group q x ⊆ s) :
    ∃ y ∉ F, 4 ≤ (group q y).card := by
  obtain ⟨w,hw,hn,hz⟩ := lost_word (hw.trans_lt (by omega))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  let y := point q i
  have he : i ∈ group q y := mem_group.mpr rfl
  refine ⟨y,fun hy => hi (hz i (hs y hy he)),?_⟩
  have hh := hl _ (h.localize y hw) (fun e => hi (by simpa [mask,he] using congrFun e i))
  rw [mask_support] at hh
  exact hh.trans (card_le_card inter_subset_right)

theorem Stable.two_others (hi : Fintype.card I = 13) (x : Vec) :
    ∃ t : Finset I, group q x ⊆ t ∧ t.card ≤ 5 ∧ width (rows q) tᶜ ≤ 2 := by
  obtain ⟨y,hy,hy'⟩ := h.next_group hl hd (F := {x}) ((h.local_dimension hl hu x).trans (by decide))
    (by simp)
  have he := (width_union D (group q x) (group q y)).trans
    (Nat.add_le_add (h.local_dimension hl hu x) (h.local_dimension hl hu y))
  obtain ⟨z,hz,hz'⟩ := h.next_group hl hd (F := {x,y}) he
    (by simp)
  simp at hy hz
  have hdis (x y) (hne : x ≠ y) : Disjoint (group q x) (group q y) :=
    disjoint_left.mpr fun i hi hj => hne ((mem_group.mp hi).symm.trans (mem_group.mp hj))
  refine ⟨(group q y ∪ group q z)ᶜ,?_,?_,?_⟩
  · intro i hi
    exact mem_compl.mpr (fun hm => (mem_union.mp hm).elim
      (fun hh => disjoint_left.mp (hdis y x hy) hh hi)
      (fun hh => disjoint_left.mp (hdis z x hz.1) hh hi))
  · rw [card_compl,hi,card_union_of_disjoint (hdis y z (Ne.symm hz.2))]
    omega
  rw [compl_compl]
  exact (width_union _ _ _).trans (Nat.add_le_add (group_one q _) (group_one q _))

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}
variable {a b : PlaneRows F₂ I} {s o : Finset I} {v : Pair} {l : Vec} {p : Axis}
variable (h : Stable q D)
    (hl : ∀ w ∈ D, w ≠ 0 → 4 ≤ (support w).card)
    (hu : ∀ x, (group q x).card ≤ 5) (hd : finrank F₂ D = 3)
include h hl hu hd

theorem Stable.column_width (hi : Fintype.card I = 13)
    (hp : Pivot z q n) (ho : rows q * D ≤ perp (rows n))
    (hc : Covers q) (hl' : l p = 1) (x : Vec) {w} (hw : w ∈ D)
    (hne : w ≠ 0) (hs : support w ⊆ group q x) :
    width (rows (column n l)) (group q x) ≤ 2 := by
  obtain ⟨t,ht,ht',he⟩ := h.two_others hl hu hd hi x
  have hh := hp.plus_two he hl'
  have := width_mono (rows (column n l)) ht
  have hz : width (rows n) t < t.card := by
    by_contra! hle
    have hh := le_antisymm (width_le_card (rows n) t) hle
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    obtain ⟨j,hj⟩ := hc i
    let r := q j * w
    have hr : r ∈ perp (rows n) := ho (Submodule.mul_mem_mul (row_mem _ j) hw)
    have hz (k) (hk : k ∉ t) : r k = 0 :=
      mul_eq_zero_of_right _ (not_not.mp fun ha => hk (ht (hs (mem_support.mpr ha))))
    have he : restrict F₂ t r ∈ perp (puncture (rows n) t) := by
      rintro _ ⟨v,hv,rfl⟩
      change restrict F₂ t v ⬝ᵥ restrict F₂ t r = 0
      rw [restricted_dot,sum_subset (subset_univ t) (by intro k _ hk; simp [hz _ hk])]
      exact hr _ hv
    have hh' := perp_dim (puncture (rows n) t)
    rw [Fintype.card_coe] at hh'
    unfold width at hh
    rw [Submodule.finrank_eq_zero.mp (show finrank F₂ (perp (puncture (rows n) t)) = 0 by omega),
      Submodule.mem_bot] at he
    exact mul_ne_zero hj hi (congrFun he ⟨i,ht (hs (mem_support.mpr hi))⟩)
  omega

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}
variable {a b : PlaneRows F₂ I} {s o : Finset I} {v : Pair} {l : Vec} {p : Axis}

def NeedsColumn (b : PlaneRows F₂ I) (n : Axis × Axis → I → F₂) (o : Finset I) : Prop :=
  ∃ (l : Vec) (p : Axis) (v : Pair), l p = 1 ∧ v ≠ 0 ∧
    ∀ i ∉ o, (∀ j, probe b v j i = 0) ∨ ∀ j, column n l j i = 0

theorem Exterior.no_stable (e : Exterior q o) (h : Slice a b n q) (hp : Pivot z q n)
    (hi : o.card = 13) (hd : width (plane a) o = 3)
    (hl : ∀ w ∈ puncture (plane a) o, w ≠ 0 → 4 ≤ (support w).card)
    (hu : ∀ x, (group (onSet q o) x).card ≤ 5) (hv : NeedsColumn b n o)
    (hs : Stable (onSet q o) (puncture (plane a) o)) : False := by
  obtain ⟨l,p,v,hl',hv,ht⟩ := hv
  obtain ⟨w,hw,hw'⟩ := h.responds hv hl'
  obtain ⟨x,u,hu',hu'',hz⟩ := hs.lift hw hw'
  let g := group (onSet q o) x
  let s := g.image Subtype.val
  change (u * probe b v 0) ⬝ᵥ column n l 0 ≠ 0 at hu''
  have hoff (i) (hi : i ∉ s) (j k) : (u * probe b v j) i * column n l k i = 0 := by
    by_cases ho : i ∈ o
    · have he := hz i ho (fun he => hi (mem_image.mpr ⟨⟨i,ho⟩,mem_group.mpr he,rfl⟩))
      simp [he]
    rcases ht i ho with hh|hh <;> simp [hh]
  have hne : restrict F₂ o u ≠ 0 := by
    intro he
    apply hu''
    apply sum_eq_zero
    intro i _
    by_cases hi : i ∈ o
    · simp [show u i = 0 from congrFun he ⟨i,hi⟩]
    exact hoff _ (fun h => by obtain ⟨k,_,rfl⟩ := mem_image.mp h; exact hi k.property) _ _
  have hh := hs.column_width hl hu hd (by rw [Fintype.card_coe,hi]) (hp.restrict_to e.off)
    (e.orthogonal h) e.cover hl' x ⟨_,hu',rfl⟩ hne
    (by intro i hi; exact mem_group.mpr (not_not.mp fun hm => mem_support.mp hi (hz _ i.property hm)))
  have he' : column (onSet n o) l = onSet (column n l) o := by
    funext j
    simp [column,onSet,map_sum]
  rw [he',width_image_eq] at hh
  rw [h.probe_column hu',ite_eq_left rfl] at hu''
  have he (j k) : restrict F₂ s (u * probe b v j) ⬝ᵥ onSet (column n l) s k =
      if j = k then 1 else 0 := by
    rw [onSet,Function.comp_apply,restricted_dot,sum_subset (subset_univ s) (fun i _ hi => hoff i hi j k)]
    exact (h.probe_column hu' v l j k).trans (by rw [(bits _).resolve_left hu''])
  change width (rows (column n l)) s ≤ 2 at hh
  rw [width,← rows_onSet,dual_dim he,Fintype.card_fin] at hh
  omega

end Lemmata.MatmulRank23.Binary.Code
