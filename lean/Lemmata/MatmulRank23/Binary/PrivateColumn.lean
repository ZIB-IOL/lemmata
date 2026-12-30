module

public import Lemmata.MatmulRank23.Binary.RulingProjection
public import Lemmata.MatmulRank23.Binary.TriangleBound
public import Lemmata.MatmulRank23.Binary.ArrayRow

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}

structure Round (q : Axis → I → F₂) (D : Code F₂ I) (m : ℕ) : Prop where
  size : ∀ i ∈ occupied D, (group q (point q i)).card = m
  same : ∀ w ∈ D, ∀ i j, point q i = point q j → w i = w j

variable {m : ℕ}

theorem Stable.round (h : Stable q D)
    (hl : ∀ w ∈ D, w ≠ 0 → m ≤ (support w).card)
    (hu : ∀ x, (group q x).card ≤ m) : Round q D m := by
  have hh (w) (hw : w ∈ D) (i) (hi : w i ≠ 0) :
      group q (point q i) = support (mask (group q (point q i)) w) ∧
      (group q (point q i)).card = m := by
    let x := point q i
    have hh := hl _ (h.localize x hw) (fun he => hi (by simpa [mask,x] using congrFun he i))
    have he : support (mask (group q x) w) = group q x :=
      eq_of_subset_of_card_le (by rw [mask_support];exact inter_subset_right) ((hu x).trans hh)
    exact ⟨he.symm,le_antisymm (hu x) (by rwa [he] at hh)⟩
  constructor
  · intro i hi
    obtain ⟨w,hw,hi⟩ := mem_occupied.mp hi
    exact (hh w hw i hi).2
  intro w hw i j hij
  have hv (i j) (he : point q i = point q j) (hi : w i ≠ 0) : w j = 1 := by
    have hj : j ∈ group q (point q i) := mem_group.mpr he.symm
    rw [(hh w hw i hi).1] at hj
    exact (bits _).resolve_left fun hz => mem_support.mp hj (by simp [mask,hz])
  rcases bits (w i) with hi|hi
  · exact hi.trans (not_not.mp fun hj => zero_ne_one (hi.symm.trans (hv j i hij.symm hj))).symm
  exact hi.trans (hv i j hij (hi ▸ one_ne_zero)).symm

theorem Round.filled (h : Round q D m) (hc : Fintype.card I ≤ m * finrank F₂ D) :
    occupied D = univ := by
  let s := occupied D
  let t := s.image (point q)
  have he (i) (hi : i ∈ s) (j) (hej : point q i = point q j) : j ∈ s := by
    obtain ⟨w,hw,hi'⟩ := mem_occupied.mp hi
    exact mem_occupied.mpr ⟨w,hw,by rwa [← h.same _ hw i j hej]⟩
  have hh (x : t) : ∃ i ∈ s, point q i = x.val := mem_image.mp x.property
  choose f hf hf' using hh
  let u := univ.image f
  have hu : u.card ≤ t.card := card_image_le.trans (card_univ.trans (Fintype.card_coe _)).le
  have hw : width D u = finrank F₂ D := by
    apply width_exact
    intro w hw hz
    funext j
    by_contra hj
    have ht : point q j ∈ t := mem_image_of_mem _ (mem_occupied.mpr ⟨_,hw,hj⟩)
    let x : t := ⟨_,ht⟩
    exact hj ((h.same w hw j _ (hf' x).symm).trans (hz _ (mem_image_of_mem f (mem_univ x))))
  have hh := (hw.ge.trans (width_le_card _ _)).trans hu
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_univ]
  refine hc.trans ((Nat.mul_le_mul_left m hh).trans ?_)
  rw [mul_comm,card_eq_sum_card_image (point q) (occupied D)]
  apply le_of_eq
  symm
  apply sum_const_nat
  rintro _ hi
  obtain ⟨i,his,rfl⟩ := mem_image.mp hi
  refine Eq.trans ?_ (h.size _ his)
  congr 1
  ext j
  exact mem_filter.trans ((and_iff_right_of_imp (fun hj => he _ his j hj.symm)).trans mem_group.symm)

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}

theorem Round.one {m} (h : Round q D m) (hs : Stable q D)
    (hc : Fintype.card I ≤ m * finrank F₂ D) : (1 : I → F₂) ∈ D := by
  have he (x : Vec) : mask (group q x) (1 : I → F₂) ∈ D := by
    by_cases hx : ∃ i, point q i = x
    · obtain ⟨i,rfl⟩ := hx
      obtain ⟨w,hw,hi⟩ := mem_occupied.mp (show i ∈ occupied D by rw [h.filled hc]; simp)
      convert hs.localize (point q i) hw using 1
      funext j
      by_cases hj : j ∈ group q (point q i)
      · have : w j = 1 := (h.same _ hw j i (mem_group.mp hj)).trans ((bits _).resolve_left hi)
        simp [mask,hj,this]
      simp [mask,hj]
    rw [show mask (group q x) (1 : I → F₂) = 0 by
      funext j; simp [mask,show point q j ≠ x from fun hh => hx ⟨_,hh⟩]]
    exact D.zero_mem
  convert Submodule.sum_mem D (t := univ) (fun x _ => he x) using 1
  funext j
  simp [mask,Finset.sum_apply]

omit [DecidableEq I] in
theorem Pivot.q_dim (h : Pivot z q n) : finrank F₂ (rows q) = 3 := by
  let f := fun j => z 0 * n (0,j)
  have he (i j) : f i ⬝ᵥ q j = if i = j then 1 else 0 := by
    have hh := h 0 j (0,i)
    simpa [f,dotProduct,mul_left_comm,mul_comm,mul_assoc,eq_comm] using hh
  rw [dual_dim he,Fintype.card_fin]

theorem Round.eq {m} (h : Round q D m) (hs : Stable q D) (hp : Pivot z q n)
    (hc : Fintype.card I ≤ m * finrank F₂ D) (hd : finrank F₂ D ≤ 3) : D = rows q := by
  symm
  apply Submodule.eq_of_le_of_finrank_le _ (hd.trans_eq hp.q_dim.symm)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  simpa using hs i _ (h.one hs hc)

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}

omit [DecidableEq I] in
theorem Pivot.column_pair (h : Pivot z q n) (l : Vec) (i j k : Axis) :
    (z i * q j) ⬝ᵥ column n l k = if j = k then l i else 0 := by
  by_cases hj : j = k <;> simp [column,dotProduct_sum,dotProduct_smul,h _ _ _,hj]

theorem Pivot.pure (h : Pivot z q n) (hs : Stable q (rows q)) (hn : Stable q (rows n))
    (x l : Vec) (k : Axis) :
    ∃ c : F₂, mask (group q x) (column n l k) = c • rectangle n l x := by
  let s := group q x
  by_cases hx : x = 0
  · have he := hn.localize x (show column n l k ∈ rows n from
      Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (row_mem n (i,k))))
    have hr := h.reconstruct (x := x) he (by intro j hj; simp [mask,hj])
    exact ⟨0,by rw [hr];simp [hx,rectangle]⟩
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hx
  have hp := (bits _).resolve_left hp
  let w := mask s (q p)
  obtain ⟨f,hf⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp
    (show w ∈ rows q from hs.localize x (row_mem q p))
  have he := hn.localize x (show column n l k ∈ rows n from
    Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (row_mem n (i,k))))
  refine ⟨f k,sub_eq_zero.mp (h.detect (Submodule.sub_mem _ he
    (Submodule.smul_mem _ _ (rectangle_mem l x))) ?_)⟩
  intro i j
  have hh : (z i * q j) ⬝ᵥ mask s (column n l k) =
      x j * ((z i * w) ⬝ᵥ column n l k) := by
    rw [dotProduct,dotProduct,Finset.mul_sum]
    apply sum_congr rfl
    intro a _
    by_cases ha : a ∈ s
    · have hq (j) : q j a = x j := congrFun (mem_group.mp ha) j
      simp [mask,w,ha,hq,hp,mul_left_comm,mul_assoc]
    simp [mask,w,ha]
  rw [dotProduct_sub,dotProduct_smul,h.rectangle_pair,hh,← hf,Finset.mul_sum,sum_dotProduct]
  simp [smul_dotProduct,h.column_pair,mul_ite,mul_left_comm]

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}
variable {s : Finset I}

omit [DecidableEq I] in
theorem Stable.lift (hs : Stable (onSet q s) (puncture D s))
    {f : (I → F₂) →ₗ[F₂] F₂} {w} (hw : w ∈ D) (hne : f w ≠ 0) :
    ∃ x v, v ∈ D ∧ f v ≠ 0 ∧ ∀ j ∈ s, point q j ≠ x → v j = 0 := by
  classical
  by_contra! hh
  have he (x : Vec) := hs.localize x (show restrict F₂ s w ∈ puncture D s from ⟨_,hw,rfl⟩)
  choose v hv hv' using fun x => mem_puncture.mp (he x)
  have hc (x : Vec) : f (v x) = 0 := by
    by_contra ht
    obtain ⟨j,hj,hj',hn⟩ := hh x (v x) (hv x) ht
    have hu : (⟨j,hj⟩ : s) ∉ group (onSet q s) x := fun h => hj' ((mem_group (q := onSet q s)).mp h)
    exact hn ((hv' x ⟨j,hj⟩).trans (ite_eq_right hu))
  let r := w - ∑ x, v x
  have hr : r ∈ D := D.sub_mem hw (Submodule.sum_mem _ (fun x _ => hv x))
  have hr' : f r ≠ 0 := by simpa [r,map_sum,hc] using hne
  obtain ⟨j,hj,_,hn⟩ := hh 0 _ hr hr'
  have hu (x) : v x j = if point q j = x then w j else 0 := hv' x ⟨j,hj⟩ |>.trans
    (by simp only [mask,mem_group];rfl)
  exact hn (by simp [r,Finset.sum_apply,hu])

omit [DecidableEq I] in
theorem Pivot.pure_width (h : Pivot z q n) (hs : Stable q (rows q)) (hn : Stable q (rows n))
    (x l : Vec) : width (rows (column n l)) (group q x) ≤ 1 := by
  classical
  let m := restrict F₂ (group q x) (rectangle n l x)
  let d : Unit → group q x → F₂ := fun _ => m
  have hh : puncture (rows (column n l)) (group q x) ≤ rows d := by
    rw [← rows_onSet]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    obtain ⟨c,hc⟩ := h.pure hs hn x l j
    have he : onSet (column n l) (group q x) j = c • d () := by
      funext i
      exact (show column n l j i.val = mask (group q x) (column n l j) i.val by
        simp [mask,i.property]).trans (congrFun hc i.val)
    rw [he];exact Submodule.smul_mem _ _ (row_mem d ())
  exact (Submodule.finrank_mono hh).trans (rows_card d)

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}
variable {a b : PlaneRows F₂ I} {s o : Finset I} {v : Pair} {l : Vec} {p : Axis}

def response (b : PlaneRows F₂ I) (n : Axis × Axis → I → F₂) (v : Pair) (l : Vec) :
    (I → F₂) →ₗ[F₂] F₂ where
  toFun w := (w * probe b v 0) ⬝ᵥ column n l 0
  map_add' x y := by simp [add_mul,add_dotProduct]
  map_smul' t w := by simp [smul_dotProduct]

variable (h : Slice a b n q)
include h

omit [DecidableEq I] in
theorem Slice.probe_column {w} (hw : w ∈ plane a) (v : Pair) (l : Vec) (j k) :
    (w * probe b v j) ⬝ᵥ column n l k =
      if j = k then applyLabel v (paint b n w) ⬝ᵥ l else 0 := by
  simp only [probe,column,Finset.mul_sum,mul_smul_comm,sum_dotProduct,smul_dotProduct,dotProduct_sum,dotProduct_smul,h.paint_apply hw]
  by_cases hj : j = k <;> simp [hj,dotProduct,applyLabel,mul_comm]

omit [DecidableEq I] in
theorem Slice.responds (hv : v ≠ 0) (hl : l p = 1) :
    ∃ w ∈ plane a, response b n v l w ≠ 0 := by
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hv
  refine ⟨_,row_mem (flat a) (r,p),?_⟩
  change (a r p * probe b v 0) ⬝ᵥ column n l 0 ≠ 0
  rw [probe,Finset.mul_sum,sum_dotProduct]
  change v r ≠ 0 at hr
  simp only [mul_smul_comm,smul_dotProduct,h.column_pair,hl]
  fin_cases r <;> simpa using hr

omit [DecidableEq I] in
theorem Slice.respond_width {w} (hw : w ∈ plane a) (he : response b n v l w ≠ 0)
    (hs : ∀ i ∉ s, ∀ j, (w * probe b v j) i = 0) : 3 ≤ width (rows (column n l)) s := by
  have hh : applyLabel v (paint b n w) ⬝ᵥ l = 1 := by
    change (w * probe b v 0) ⬝ᵥ column n l 0 ≠ 0 at he
    rw [h.probe_column hw,ite_eq_left rfl] at he
    exact (bits _).resolve_left he
  let f (j : Axis) := restrict F₂ s (w * probe b v j)
  have hd (j k) : f j ⬝ᵥ onSet (column n l) s k = if j = k then 1 else 0 := by
    rw [show f j = _ from rfl,onSet,Function.comp_apply]
    unfold f
    rw [restricted_dot,sum_subset (subset_univ s) (by intro i _ hi; simp [hs i hi])]
    exact (h.probe_column hw _ _ _ _).trans (by rw [hh])
  rw [width,← rows_onSet,dual_dim hd,Fintype.card_fin]

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}
variable {a b : PlaneRows F₂ I} {s o : Finset I} {v : Pair} {l : Vec} {p : Axis}

def Rich (b : PlaneRows F₂ I) (n : Axis × Axis → I → F₂) (s : Finset I) : Prop :=
  ∀ v : Pair, v ≠ 0 → ∀ t : Finset I, (∀ i ∈ s, i ∉ t → ∀ j, probe b v j i = 0) →
    ∀ l : Vec, l ≠ 0 → 2 ≤ width (rows (column n l)) t

theorem Exterior.rich (e : Exterior q o) (h : Slice a b n q) (hp : Pivot z q n)
    (ht : o.card ≤ width (plane a) o + 9) (he : puncture (plane a) o = rows (onSet q o)) :
    Rich b n oᶜ := by
  intro v hv s hs l hl
  obtain ⟨p,hp'⟩ := Function.ne_iff.mp hl
  obtain ⟨w,hw,hw'⟩ := h.responds hv ((bits _).resolve_left hp')
  obtain ⟨hd,_,hn⟩ := e.tight h hp ht
  obtain ⟨x,u,hu,hu',hz⟩ := hd.lift hw hw'
  let g := group (onSet q o) x
  have hh : 3 ≤ width (rows (column n l)) (s ∪ g.image Subtype.val) := by
    apply h.respond_width hu hu'
    intro i hi j
    rw [mem_union,not_or] at hi
    by_cases ho : i ∈ o
    · exact mul_eq_zero_of_left (hz i ho (fun he => hi.2 (mem_image.mpr
        ⟨⟨i,ho⟩,mem_group.mpr he,rfl⟩))) _
    exact mul_eq_zero_of_right _ (hs i (mem_compl.mpr ho) hi.1 j)
  rw [he] at hd
  have hc := (hp.restrict_to e.off).pure_width hd hn x l
  have he' : column (onSet n o) l = onSet (column n l) o := by
    funext j
    simp [column,onSet,map_sum]
  rw [he',width_image_eq] at hc
  have := hh.trans (width_union _ _ _)
  unfold g at *
  omega

theorem Rich.full (hr : Rich b n s) (h : Slice a b n q) (hc : s.card ≤ 10)
    (hs : width (plane a) sᶜ ≤ 3) : 9 ≤ width (rows n) s := by
  by_contra! hh
  obtain ⟨l,p,hp,t,ht,he⟩ := h.triple_jet hs hh
  have hw := hr 1 one_ne_zero s (fun i hi hn => absurd hi hn) l
    (fun h => one_ne_zero (hp.symm.trans (congrFun h p)))
  have hh := width_gain (rows (column n l)) ht
  have hl := width_le_card (shorten (rows (column n l)) t) (s \ t)
  rw [card_sdiff_of_subset ht] at hl
  have := card_le_card ht
  omega

end Lemmata.MatmulRank23.Binary.Code
