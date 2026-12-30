module

public import Lemmata.MatmulRank23.Binary.BitCut

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} (h : ArrayData g b n q u e 1)
include h
theorem ArrayData.width_lit (hc : (lit q).card = 5) : width (rows n) (lit q) ≤ 3 := by
  obtain ⟨w,hw,he⟩ := h.lit_word rfl
  have hh := support_width (h.five_orth hw)
  rw [he] at hh
  by_contra! hlt
  have hr : width (rows (five g e)) (lit q) ≤ 1 := by omega
  have := h.small (lit q) (fun _ hi _ hj =>
    ⟨funext fun r => funext fun t => narrow_constant h.covers hr hi hj (some (r,t)),
      narrow_constant h.covers hr hi hj none⟩)
  omega

omit h [Fintype A] in
theorem Pivot.lit_dim {z q : Axis → I → F₂} {n : Axis × Axis → I → F₂}
    {s : Finset I} {β : Vec} {t : Axis} (hp : Pivot z q n) (hb : OneBit (onSet q sᶜ) β t)
    (hw : width (rows n) s ≤ 6) :
    finrank F₂ (rows (onSet (onSet (strand n β) sᶜ) (lit (onSet q sᶜ)))) = 3 := by
  let f := fun i => restrict F₂ sᶜ (z i * q t)
  let N := onSet (strand n β) sᶜ
  let Q := onSet q sᶜ
  have he (i j) : f i ⬝ᵥ N j = if i = j then 1 else 0 := by
    have hh := restricted_dot (z i * q t) (strand n β j) sᶜ
    have hz (l) (hl : l ∉ sᶜ) : strand n β j l = 0 :=
      congrFun (hp.vanish_beta hb hw j) ⟨l,not_not.mp (mt mem_compl.mpr hl)⟩
    rw [sum_subset (subset_univ _) (fun l _ hl => mul_eq_zero_of_right _ (hz l hl))] at hh
    change _ = (z i * q t) ⬝ᵥ strand n β j at hh
    change _ = _
    refine hh.trans ?_
    by_cases hj : i = j <;> simp [strand,dotProduct_sum,dotProduct_smul,hp _ _ _,Prod.ext_iff,hj,hb.pivot]
  have hd (i j) : onSet f (lit Q) i ⬝ᵥ onSet N (lit Q) j = if i = j then 1 else 0 := by
    rw [onSet,onSet,Function.comp_apply,Function.comp_apply,restricted_dot,← he]
    apply sum_subset (subset_univ _)
    intro l _ hl
    have hh : q t l.val = 0 := not_not.mp fun ht => hl (mem_filter.mpr ⟨mem_univ _,t,ht⟩)
    exact mul_eq_zero_of_left (mul_eq_zero_of_right _ hh) _
  exact dual_dim hd

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

def records {I A : Type} [Fintype I] (g : Grid I) (b : PlaneRows F₂ I)
    (n : A → I → F₂) (q : Axis → I → F₂) (u : ShortIndex → A) (β : Vec) : Prop :=
  (lit q).card = 5 → ∀ i ∈ lit q, ∀ j ∈ lit q,
    (∀ w ∈ baseCode g b n, w i = w j) →
    (∀ r, (fun s => n (u (r,s)) i) ⬝ᵥ β = (fun s => n (u (r,s)) j) ⬝ᵥ β) → i = j

structure OneData {I A : Type} [Fintype I] [DecidableEq I] (g : Grid I)
    (b : PlaneRows F₂ I) (n : A → I → F₂) (q : Axis → I → F₂)
    (u : ShortIndex → A) (e : I → F₂) (β : Vec) (t : Axis) (z : Pair) (k : Axis)
    : Prop extends ArrayData g b n q u e 1 where
  bit : OneBit q β t
  nz : z ≠ 0
  kill : dir k ⬝ᵥ z = 0
  spec : SpecialAxis b q e (baseCode g b n) z
  sees : SeesMarks g b q β t (dir k)
  record : records g b n q u β

theorem onSet_strand {I : Type} (n : Axis × Axis → I → F₂) (s : Finset I) (β : Vec) (i) :
    onSet (strand n β) s i = strand (onSet n s) β i := by
  simp [onSet,strand]

theorem strand_apply {I : Type} (n : Axis × Axis → I → F₂) (β : Vec) (i) (j) :
    strand n β i j = (fun s => n (i,s) j) ⬝ᵥ β := by
  simp [strand,dotProduct,mul_comm]

theorem eq_on_rows {I A : Type} [Fintype A] {n : A → I → F₂} {i j : I}
    (he : ∀ a, n a i = n a j) {w} (hw : w ∈ rows n) : w i = w j := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hw
  simp [he]

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {x : Label}
    {l : Vec} {r : Axis} {y : Pair} (h : Optimal d a b c u p x 1 l r y)
    {β : Vec} {t : Axis} (hb : OneBit (onSet (lost d b u) (zone (projected d a u p) x)ᶜ) β t)
include h hb

theorem Optimal.records :
    let m := projected d a u p
    let o := (zone m x)ᶜ
    Code.records (remGrid m x l r) (planeOn (shortSide d b p) o) (onSet (table d c) o)
      (onSet (lost d b u) o) (dropIndex r) β := by
  intro m o hc i hi j hj hw he
  let n := table d c
  let q := onSet (lost d b u) o
  let s := lit q
  have ha := h.array first_stage
  have hp := h.cut.scheme.pivot h.cut.pivot
  have hh : rows (onSet (onSet (strand n β) o) s) = puncture (rows (onSet n o)) s := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [rows_onSet]
      apply Submodule.map_mono
      apply Submodule.span_le.mpr
      rintro _ ⟨d,rfl⟩
      rw [onSet_strand]
      exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (row_mem _ _))
    exact (ha.width_lit hc).trans (hp.lit_dim hb h.cut.six).ge
  have hv (d) (hd : d ≠ r) : onSet (strand n β) o d i = onSet (strand n β) o d j := by
    obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hd
    rw [onSet_strand,strand_apply,strand_apply]
    exact he a
  have hu (D) : onSet (strand n β) o D i = onSet (strand n β) o D j := by
    by_cases hd : D = r
    · subst D
      have hm : Code.restrict F₂ o (baseBit n l β) ∈
          baseCode (remGrid m x l r) (planeOn (shortSide d b p) o) (onSet n o) := by
        rw [← (h.cut.scheme.slice h.cut.pivot).column_base h.axis]
        have hv : baseBit n l β = ∑ j, β j • column n l j := by
          unfold baseBit strand column
          simp only [Finset.smul_sum,smul_smul]
          rw [sum_comm]
          simp [mul_comm]
        rw [hv,rows_onSet]
        exact ⟨_,Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (row_mem _ _)),rfl⟩
      have hz := hw _ hm
      have ht : (∑ d, l d • onSet (strand n β) o d) i =
          (∑ d, l d • onSet (strand n β) o d) j := by
        simpa [baseBit,onSet] using hz
      rw [Fin.sum_univ_succAbove _ r,Pi.add_apply,Pi.add_apply,h.axis.pivot,one_smul] at ht
      have hs (a) := hv _ (Fin.succAbove_ne r a)
      simpa [hs] using ht
    · exact hv _ hd
  refine ha.flags _ hi _ hj ((hb.lit_point hi).trans (hb.lit_point hj).symm) (fun d => ?_)
  have hm : Code.restrict F₂ s (onSet n o d) ∈ puncture (rows (onSet n o)) s :=
    ⟨_,row_mem _ _,rfl⟩
  rw [← hh] at hm
  exact eq_on_rows (i := (⟨i,hi⟩ : s)) (j := ⟨j,hj⟩) hu hm

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {x : Label}
    {l : Vec} {r : Axis} {y : Pair} (h : Optimal d a b c u p x 1 l r y)
include h
theorem Optimal.one :
    let m := projected d a u p
    let o := (zone m x)ᶜ
    ∃ β t k, OneData (remGrid m x l r) (planeOn (shortSide d b p) o) (onSet (table d c) o)
      (onSet (lost d b u) o) (dropIndex r) (remSide m x r y) β t (normalPair y) k := by
  intro m o
  have ha := h.array first_stage
  obtain ⟨β,t,hb⟩ := one_bit ha.extra
  obtain ⟨k,hk⟩ := dirs _ h.axis.nonzero
  have he : dir k ⬝ᵥ normalPair y = 0 := by
    rw [hk]
    simp [dotProduct,normalPair,mul_comm,CharTwo.add_self_eq_zero]
  exact ⟨β,t,k,ha,hb,normalPair_ne _ h.axis.nonzero,he,
    (h.cut.scheme.slice h.cut.pivot).special h.axis,h.sees hb (dir_ne _) he,h.records hb⟩

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

def hot {I : Type} [Fintype I] (g : Grid I) (q : Axis → I → F₂) (x : Cell) : Prop :=
  ∃ l ∈ slot g x, l ∈ lit q

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {β : Vec} {t : Axis} {z : Pair} {k : Axis}
    (h : OneData g b n q u e β t z k)
include h
variable {x : Cell}

omit [Fintype A] in
theorem OneData.hot_iff : hot g q x ↔ ∃ c ∈ secondSpace g b q x, c (.inr t) = 1 := by
  constructor
  · rintro ⟨l,hl,hl'⟩
    exact ⟨_,second_mem hl _ _,h.bit.lit_iff.mp hl'⟩
  · rintro ⟨c,hc,he⟩
    by_contra hn
    obtain ⟨f,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hc
    have hh (i : slot g x) : atPos (inputs b q) i.val (.inr t) = 0 :=
      not_not.mp fun ht => hn ⟨_,i.property,mem_filter.mpr ⟨mem_univ _,t,ht⟩⟩
    simp [hh] at he

omit [Fintype A] in
theorem OneData.extra_eq {c} (hc : c ∈ secondSpace g b q x) :
    extraMap c = c (.inr t) • β := by
  obtain ⟨f,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hc
  funext j
  have he (i : slot g x) :
      atPos (inputs b q) i.val (.inr j) = β j * atPos (inputs b q) i.val (.inr t) :=
    congrFun (h.bit.align j) i.val
  change (∑ i : slot g x, f i • atPos (inputs b q) i.val) (.inr j) = _
  simp [he,Finset.mul_sum,mul_comm,mul_left_comm]

omit [Fintype A] in
theorem OneData.cold {c} (hc : c ∈ secondSpace g b q x) (hx : ¬hot g q x) :
    extraMap c = 0 := by
  have hz := (bits (c (.inr t))).resolve_right (fun he => hx (h.hot_iff.mpr ⟨_,hc,he⟩))
  rw [h.extra_eq hc,hz,zero_smul]

theorem OneData.hot_mark : ∃ i j, marked g (tile i j) ∧ hot g q (tile i j) := by
  by_contra! hh
  apply one_ne_zero (h.sees 1 0 _).1
  intro x hx hm c hc
  obtain ⟨i,j,rfl,_⟩ := h.mark_rule h.nz h.spec (h.tight rfl) hx hm
  have he : c (.inr t) = 0 := congrFun (h.cold hc (hh i j hm)) t
  simp [actBit,he]

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {β : Vec} {t : Axis} {z : Pair} {k : Axis}
    (h : OneData g b n q u e β t z k)
include h
variable {x : Cell} (hx : x ≠ 0) (hm : marked g x) (hh : hot g q x)
include hx hm hh

theorem OneData.mark_phys {c} (hc : c ∈ secondSpace g b q x) (hz : c (.inr t) = 0) :
    applyMap (dir k) c = 0 := by
  obtain ⟨f,hf,hb⟩ := h.spec.member ((h.local_iff hx).mpr hm)
  let V := secondSpace g b q x
  have hd : finrank F₂ (physSpace V) ≤ 1 := by
    have hu : physSpace V < V := by
      refine lt_of_le_of_ne inf_le_left ?_
      obtain ⟨d,hd,he⟩ := h.hot_iff.mp hh
      intro h'
      have hl : d ∈ physSpace V := h'.symm ▸ hd
      exact one_ne_zero (he.symm.trans (congrFun (show extraMap d = 0 from hl.2) t))
    have := Submodule.finrank_lt_finrank_of_lt hu
    change finrank F₂ (physSpace V) < finrank F₂ (secondSpace g b q x) at this
    rw [h.slot_size hx,h.mark_two hx hm] at this
    omega
  have hl : Submodule.span F₂ {padLabel (simpleLabel z f)} = physSpace V := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨hb,rfl⟩)
    obtain ⟨i,hi⟩ := pad_ne h.nz hf
    rw [finrank_span_singleton (fun he => one_ne_zero (hi.symm.trans (congrFun he i)))]
    exact hd
  have hu : c ∈ physSpace V :=
    ⟨hc,LinearMap.mem_ker.mpr (by rw [h.extra_eq hc,hz,zero_smul])⟩
  rw [← hl,Submodule.mem_span_singleton] at hu
  obtain ⟨α,rfl⟩ := hu
  rw [map_smul]
  change α • applyLabel _ (simpleLabel _ _) = 0
  rw [simple_apply,h.kill,zero_smul,smul_zero]

theorem OneData.other_mark {v : Vec} (hv : β ⬝ᵥ v ≠ 0) :
    ∃ i j, tile i j ≠ x ∧ marked g (tile i j) ∧
      (hot g q (tile i j) ∨ ∃ c ∈ secondSpace g b q (tile i j), applyMap (dir k) c ⬝ᵥ v ≠ 0) := by
  obtain ⟨d,hd,he⟩ := h.hot_iff.mp hh
  by_contra hn
  let μ := applyMap (dir k) d ⬝ᵥ v
  apply hv (h.sees μ v _).2
  intro y hy hy' c hc
  change μ * c (.inr t) + applyMap (dir k) c ⬝ᵥ v = 0
  by_cases ha : y = x
  · subst y
    rcases bits (c (.inr t)) with hz|hz
    · rw [hz,mul_zero,h.mark_phys hx hm hh hc hz,zero_dotProduct,zero_add]
    · have hp := h.mark_phys hx hm hh (Submodule.add_mem _ hd hc)
        (by rw [Pi.add_apply,he,hz,CharTwo.add_self_eq_zero])
      rw [map_add] at hp
      have hp : applyMap (dir k) d = applyMap (dir k) c := funext fun l => CharTwo.add_eq_zero.mp (congrFun hp l)
      rw [hz,mul_one,← hp,CharTwo.add_self_eq_zero]
  obtain ⟨i,j,rfl,_⟩ := h.mark_rule h.nz h.spec (h.tight rfl) hy hy'
  have hu := not_or.mp (show ¬_ from fun h' => hn ⟨i,j,ha,hy',h'⟩)
  have he : c (.inr t) = 0 := congrFun (h.cold hc hu.1) t
  rw [he,mul_zero,zero_add]
  exact not_not.mp fun ht => hu.2 ⟨_,hc,ht⟩

end Lemmata.MatmulRank23.Binary.Code
