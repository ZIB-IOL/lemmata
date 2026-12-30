module

public import Lemmata.MatmulRank23.Binary.InnerPencils

@[expose] public section

/-!
# The exterior of a nine-position set

The omitted column groups the exterior positions by nonzero vectors. Detection of every
output direction rules out a relation space that splits by group.
-/

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D R : Code F₂ I} {n : Axis × Axis → I → F₂} {b : PlaneRows F₂ I}
    {s : Finset I} {w : I → F₂} {x : Vec}

theorem shorten_lower (N : Code F₂ I) (s : Finset I) :
    s.card ≤ finrank F₂ (shorten N sᶜ) + width (perp N) s := by
  have hh : perp (puncture (perp N) s) ≤ puncture (shorten N sᶜ) s := by
    intro w hw
    let u : I → F₂ := fun i => if hi : i ∈ s then w ⟨i,hi⟩ else 0
    have hu : restrict F₂ s u = w := by funext j; simp [restrict,u]
    refine ⟨u,mem_shorten.mpr ⟨?_,fun i hi => by simp [u,mem_compl.mp hi]⟩,hu⟩
    rw [← perp_perp N]
    intro v hv
    have he := mem_perp.mp hw _ (show restrict F₂ s v ∈ puncture (perp N) s from ⟨_,hv,rfl⟩)
    rw [← hu,restricted_dot,sum_subset (subset_univ s) (by intro i _ hi; simp [u,hi])] at he
    exact he
  have ht := perp_dim (puncture (perp N) s)
  rw [Fintype.card_coe] at ht
  exact ht.ge.trans (Nat.add_le_add_right ((Submodule.finrank_mono hh).trans (width_le _ _)) _)

omit [DecidableEq I] in
theorem width_on_group (q : Axis → I → F₂) (D : Code F₂ I) (x : Vec) :
    width (rows q * D) (group q x) ≤ width D (group q x) := by
  let g := group q x
  suffices rows q * D ≤ (puncture D g).comap (restrict F₂ g) from
    Submodule.finrank_mono (Submodule.map_le_iff_le_comap.mpr this)
  apply mul_rows_le
  intro j v hv
  refine ⟨x j • v,D.smul_mem _ hv,?_⟩
  funext i
  exact congrArg (· * v i.val) (congrFun (mem_group.mp i.property) j).symm

def rightSpace (n : Axis × Axis → I → F₂) (x : Vec) :=
  rows (fun i => rectangle n (Pi.single i 1) x)

theorem Pivot.right_width (hp : Pivot z q n) (he : rows q * D = perp (rows n)) (x : Vec) :
    width (rightSpace n x) (group q x)ᶜ + (group q x).card ≤ 3 + width D (group q x) := by
  let g := group q x
  have hh : shorten (rows n) gᶜ ≤ shorten (rightSpace n x) gᶜ := by
    intro w hw
    obtain ⟨hm,hz⟩ := mem_shorten.mp hw
    refine mem_shorten.mpr ⟨?_,hz⟩
    rw [hp.reconstruct (x := x) hm (fun j hj => hz _ (mem_compl.mpr hj))]
    exact rectangle_in _ _
  have ht := Submodule.finrank_mono hh
  have ha : finrank F₂ (rightSpace n x) ≤ 3 := rows_card _
  have hl := shorten_lower (rows n) g
  rw [← he] at hl
  have hm := width_on_group q D x
  have hu : width (rightSpace n x) gᶜ + finrank F₂ (shorten (rightSpace n x) gᶜ) = finrank F₂ (rightSpace n x) := map_dim _ _
  unfold g at *
  omega

/-- Every nonzero exterior input word detects each nonzero right direction. -/
def Detects (D : Code F₂ I) (b : PlaneRows F₂ I) (n : Axis × Axis → I → F₂) : Prop :=
  ∀ w ∈ D, w ≠ 0 → ∀ x : Vec, x ≠ 0 →
    ∃ r j l, (w * b r j) ⬝ᵥ rectangle n l x ≠ 0

def ReadsColumn (D : Code F₂ I) (b : PlaneRows F₂ I) (n : Axis × Axis → I → F₂) : Prop :=
  ∀ w ∈ D, w ≠ 0 → (∀ l : Vec, l ≠ 0 → width (rows (column n l)) (support w) < 3) →
    ∃ (d : Fin 2 → I → F₂) (l : Vec), Supply d b n l ∧ (∀ r, d r ∈ D) ∧
      ∀ x r j, (w * b r j) ⬝ᵥ rectangle n l x = 0

/-- Data on the thirteen positions outside a silent nine. The three-dimensional test
code `D` generates the four-dimensional space of output relations by multiplication by `q`. -/
structure ExteriorNine (q z : Axis → I → F₂) (D : Code F₂ I)
    (b : PlaneRows F₂ I) (n : Axis × Axis → I → F₂) : Prop where
  size : Fintype.card I = 13
  pivot : Pivot z q n
  dim : finrank F₂ D = 3
  prod : rows q * D = perp (rows n)
  four : finrank F₂ (rows q * D) = 4
  cover : Covers q
  outputs : Covers n
  different : ∀ x, DistinctOn n (group q x)
  big : ∀ w ∈ D, w ≠ 0 → 4 ≤ (support w).card
  five : ∀ x, (group q x).card ≤ 5
  detect : Detects D b n
  read : ReadsColumn D b n

namespace ExteriorNine

variable (h : ExteriorNine q z D b n)
include h

omit [DecidableEq I] in
theorem point_ne (i : I) : point q i ≠ 0 := by
  obtain ⟨j,hj⟩ := h.cover i
  exact fun e => hj (congrFun e j)

theorem remote (hx : x ≠ 0) (hd : width D (group q x) ≤ 2) :
    ∃ l i, i ∉ group q x ∧ rectangle n l x i ≠ 0 := by
  obtain ⟨w,hw,hn,hz⟩ := lost_word (hd.trans_lt (by rw [h.dim];decide))
  obtain ⟨r,j,l,hl⟩ := h.detect _ hw hn x hx
  by_contra! hh
  apply hl
  apply sum_eq_zero
  intro i _
  by_cases hi : i ∈ group q x
  · simp [hz _ hi]
  simp [hh l i hi]

theorem group_small (hx : x ≠ 0) (hd : width D (group q x) ≤ 2) :
    (group q x).card ≤ 4 := by
  obtain ⟨l,i,hi,hl⟩ := h.remote hx hd
  have hh := h.pivot.right_width h.prod x
  by_contra! ht
  have hz : width (rightSpace n x) (group q x)ᶜ = 0 := by omega
  rw [width,Submodule.finrank_eq_zero] at hz
  have hv : restrict F₂ (group q x)ᶜ (rectangle n l x) ∈ puncture (rightSpace n x) (group q x)ᶜ :=
    ⟨_,rectangle_in _ _,rfl⟩
  rw [hz,Submodule.mem_bot] at hv
  exact hl (congrFun hv ⟨i,mem_compl.mpr hi⟩)

theorem triangles (hs : Stable q (rows q * D)) : Triangles q (rows q * D) := by
  have ht := hs.perp_stable
  rw [h.prod,perp_perp] at ht
  refine hs.triangles h.prod.le h.outputs h.different fun x => ?_
  by_contra! hh
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (group q x).card by omega)
  have hx : x ≠ 0 := (mem_group.mp hi) ▸ h.point_ne i
  have hf : 3 ≤ width (rows n) (group q x) := by
    have := distinct_bound (h.different x) (fun i _ => h.outputs i)
    by_contra! hlt
    have : 2 ^ width (rows n) (group q x) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have := ht.group_bound hx h.prod.le
  have := h.five x
  obtain ⟨l,i,hi,hl⟩ := h.remote hx (by omega)
  exact hl (h.pivot.kill_other ht hf l i hi)

end ExteriorNine

omit [DecidableEq I] in
theorem width_loss (hw : w ∈ D) (hn : w ≠ 0) (hz : ∀ i ∈ s, w i = 0) :
    width D s < finrank F₂ D := by
  by_contra! hh
  have he : width D s + finrank F₂ (shorten D s) = finrank F₂ D := map_dim _ _
  have hb : finrank F₂ (shorten D s) = 0 := by omega
  rw [Submodule.finrank_eq_zero] at hb
  have hm := mem_shorten.mpr (show w ∈ D ∧ ∀ i ∈ s, w i = 0 from ⟨hw,hz⟩)
  rw [hb,Submodule.mem_bot] at hm
  exact hn hm

theorem light_shortening (hd : finrank F₂ D = 3) (hc : Fintype.card I = 13)
    (hs : sᶜ.card ≤ 1) :
    ∃ e ∈ D, e ≠ 0 ∧ support e ⊆ s ∧ (support e).card ≤ 8 := by
  have hh (t : Finset I) (ht : t.card ≤ 2) :
      ∃ w ∈ D, w ≠ 0 ∧ ∀ i ∈ t, w i = 0 :=
    lost_word ((width_le_card _ _).trans_lt (by omega))
  obtain ⟨w,hw,hn,hz⟩ := hh sᶜ (by omega)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  obtain ⟨v,hv,hm,hu⟩ := hh (insert i sᶜ) (by have := card_insert_le i sᶜ;omega)
  have he : w + v ≠ 0 := by
    intro ht
    exact hi (by simpa [hu i (mem_insert_self _ _)] using congrFun ht i)
  have hw' : support w ⊆ s := fun j hj => not_not.mp fun ht => mem_support.mp hj (hz j (mem_compl.mpr ht))
  have hv' : support v ⊆ s := fun j hj => not_not.mp fun ht =>
    mem_support.mp hj (hu j (mem_insert_of_mem (mem_compl.mpr ht)))
  have he' : support (w+v) ⊆ s := by
    intro j hj
    by_contra ht
    exact mem_support.mp hj (by simp [hz j (mem_compl.mpr ht),hu j (mem_insert_of_mem (mem_compl.mpr ht))])
  by_contra! hall
  have := hall w hw hn hw'
  have := hall v hv hm hv'
  have := hall _ (D.add_mem hw hv) he he'
  have := support_union_weight w v
  have := card_le_univ (support w ∪ support v)
  omega

omit [DecidableEq I] in
theorem Triangles.closed (ht : Triangles q R) (i) (hi : i ∈ occupied R)
    (j) (hej : point q i = point q j) : j ∈ occupied R := by
  obtain ⟨w,hw,hi'⟩ := mem_occupied.mp hi
  exact mem_occupied.mpr ⟨w,hw,by rwa [← ht.const _ hw i j hej]⟩

theorem Triangles.representatives (ht : Triangles q R) (s : Finset I)
    (he : ∀ i ∈ s, ∀ j, point q i = point q j → j ∈ s) :
    3 * width R s ≤ (occupied R ∩ s).card := by
  let t := occupied R ∩ s
  let u := t.image (point q)
  have hh (x : u) : ∃ i ∈ t, point q i = x.val := mem_image.mp x.property
  choose f hf hf' using hh
  have hs : width R s ≤ width R (univ.image f) := by
    apply width_contract
    intro w hw hz i hi
    by_contra hn
    have hm : i ∈ t := mem_inter.mpr ⟨mem_occupied.mpr ⟨_,hw,hn⟩,hi⟩
    let x : u := ⟨point q i,mem_image_of_mem _ hm⟩
    exact hn ((ht.const w hw _ _ (hf' x).symm).trans (hz _ (mem_image_of_mem f (mem_univ x))))
  have hu : width R s ≤ u.card := hs.trans ((width_le_card _ _).trans
    (card_image_le.trans (card_univ.trans (Fintype.card_coe _)).le))
  rw [ht.card t inter_subset_left (by
    intro i hi j hj
    exact mem_inter.mpr ⟨ht.closed _ (mem_inter.mp hi).1 _ hj,he _ (mem_inter.mp hi).2 _ hj⟩),mul_comm]
  exact Nat.mul_le_mul_right _ hu

namespace ExteriorNine

variable (h : ExteriorNine q z D b n)
include h

theorem compressed (ht : Triangles q (rows q * D)) :
    ∃ s : Finset I, width D sᶜ ≤ 2 ∧
      (∀ l : Vec, l ≠ 0 → width (rows (column n l)) s < 3) ∧
      ∃ x : Vec, x ≠ 0 ∧ group q x ⊆ sᶜ ∧ (group q x).card = 3 ∧ width D (group q x) ≤ 1 := by
  let R := rows q * D
  let t := occupied R
  have hc : t.card = 12 := by
    have := ht.card t (Subset.refl _) ht.closed
    have hm : 3 * finrank F₂ R ≤ t.card := ht.many
    rw [show finrank F₂ R = 4 from h.four] at hm
    have := (card_le_univ t).trans_eq h.size
    omega
  obtain ⟨e,he,hn,hs,hh⟩ := light_shortening h.pivot.q_dim h.size
    (s := t) (by rw [card_compl,h.size,hc])
  let s := support e
  have heq (i j) (hij : point q i = point q j) : e i = e j := by
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp he
    simp [Finset.sum_apply,show ∀ k, q k i = q k j from fun k => congrFun hij k]
  have hs' (i) (hi : i ∈ s) (j) (hij : point q i = point q j) : j ∈ s :=
    mem_support.mpr (by rw [← heq i j hij];exact mem_support.mp hi)
  have hc' (i) (hi : i ∈ sᶜ) (j) (hij : point q i = point q j) : j ∈ sᶜ :=
    mem_compl.mpr fun hj => mem_compl.mp hi (hs' _ hj _ hij.symm)
  have hw : 3 * width R sᶜ ≤ 12 - s.card := by
    have ht' := ht.representatives sᶜ hc'
    rw [← sdiff_eq_inter_compl,card_sdiff_of_subset hs] at ht'
    exact hc ▸ ht'
  have hf : sᶜ.card ≤ finrank F₂ (shorten (rows n) s) + width R sᶜ := by
    have hh := shorten_lower (rows n) sᶜ
    rw [compl_compl,← h.prod] at hh
    exact hh
  rw [card_compl,h.size] at hf
  have hm : width (rows n) s + finrank F₂ (shorten (rows n) s) = 9 := (map_dim _ _).trans h.pivot.dim
  have hq : width (rows q) sᶜ ≤ 2 := by
    have hl := width_loss he hn (s := sᶜ) (by intro i hi;simpa [s] using hi)
    rw [h.pivot.q_dim] at hl
    omega
  have hh' : s.card ≤ 8 := hh
  have := ht.card s hs hs'
  have hl : 3 ≤ width (rows n) s := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    obtain ⟨⟨j,k⟩,hj⟩ := h.outputs i
    have hv := h.pivot.plus_two hq (basisVec_pivot j)
    by_contra! hlt
    have hz : width (rows (column n (basisVec j))) s = 0 := by omega
    rw [width,← rows_onSet,Submodule.finrank_eq_zero] at hz
    have hk := row_mem (onSet (column n (basisVec j)) s) k
    rw [hz,Submodule.mem_bot] at hk
    apply hj
    simpa [onSet,restrict,column,basisVec,Pi.single_apply,ite_mul,ite_apply] using congrFun hk ⟨i,mem_support.mpr hi⟩
  have he6 : s.card = 6 := by omega
  refine ⟨s,(h.cover.wider D sᶜ).trans (show width R sᶜ ≤ 2 by omega),?_,?_⟩
  · intro l hl
    obtain ⟨p,hp⟩ := Function.ne_iff.mp hl
    have := h.pivot.plus_two hq (show l p = 1 from (bits _).resolve_left hp)
    omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (t \ s).card by rw [card_sdiff_of_subset hs,hc,he6];decide)
  have hg := ht.size i (mem_sdiff.mp hi).1
  refine ⟨_,h.point_ne i,fun j hj => hc' i (mem_compl.mpr (mem_sdiff.mp hi).2) j
    (mem_group.mp hj).symm,hg,(h.cover.wider _ _).trans ?_⟩
  have := ht.representatives (group q (point q i))
    (fun j hj k hk => mem_group.mpr (hk.symm.trans (mem_group.mp hj)))
  have ht' := (card_le_card (inter_subset_right (s₁ := occupied R) (s₂ := group q (point q i)))).trans_eq hg
  unfold R at *
  omega

theorem crossing : ¬Stable q (rows q * D) := by
  intro hs
  obtain ⟨s,hd,hl,x,hx,hg,hc,hu⟩ := h.compressed (h.triangles hs)
  obtain ⟨w,hw,hn,hz⟩ := lost_word (hd.trans_lt (by rw [h.dim];decide))
  have hw' : support w ⊆ s := fun i hi => not_not.mp fun ht => mem_support.mp hi (hz i (mem_compl.mpr ht))
  obtain ⟨d,l,H,hmem,hzero⟩ := h.read _ hw hn (fun t ht => (width_mono _ hw').trans_lt (hl _ ht))
  let g := group q x
  have he : rows d ≤ D := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact hmem i)
  have ht : width (rows d) g ≤ 1 := (Submodule.finrank_mono (Submodule.map_mono he)).trans hu
  obtain ⟨v,hv,hv',hy⟩ := lost_word (ht.trans_lt (by rw [H.dim];decide))
  let f := fun t => restrict F₂ gᶜ (rectangle n t x)
  have hf : f l ≠ 0 := by
    intro heq
    apply hx
    apply H.separates hv hv'
    intro i hi
    have hh : i ∈ gᶜ := mem_compl.mpr fun hj => hi (hy i hj)
    exact (congrFun heq ⟨i,hh⟩).trans (by simp [rectangle])
  have hm (t) : f t ∈ puncture (rightSpace n x) gᶜ := ⟨_,rectangle_in _ _,rfl⟩
  have hh : width (rightSpace n x) gᶜ ≤ 1 := by
    have := h.pivot.right_width h.prod x
    unfold g
    omega
  obtain ⟨r,j,t,ht⟩ := h.detect _ hw hn x hx
  have eq (y : Vec) : (w * b r j) ⬝ᵥ rectangle n y x = restrict F₂ gᶜ (w * b r j) ⬝ᵥ f y := by
    unfold f
    rw [restricted_dot,sum_subset (subset_univ _) (by
      intro i _ hi
      simp [hz _ (hg (notMem_compl.mp hi))])]
    rfl
  rw [eq] at ht
  by_cases hn' : f t = 0
  · exact ht (by rw [hn',dotProduct_zero])
  apply ht
  rw [unique_word hh (hm t) (hm l) hn' hf,← eq,hzero]

theorem other (x : Vec) : ∃ y ≠ x, ∃ w ∈ D, support w = group q y ∧ (support w).card = 4 := by
  have H := crossing_other h.cover h.dim h.four h.crossing h.big h.five
  obtain ⟨y,hy,w,hw,hn,hs⟩ := H x
  obtain ⟨t,ht,v,hv,hv',hu⟩ := H y
  have hh : width D (group q y) < finrank F₂ D :=
    width_loss hv hv' fun i hi => not_not.mp fun hj =>
      ht ((mem_group.mp (hu (mem_support.mpr hj))).symm.trans (mem_group.mp hi))
  rw [h.dim] at hh
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have he : y ≠ 0 := (mem_group.mp (hs (mem_support.mpr hi))) ▸ h.point_ne i
  have := h.group_small he (by omega)
  have := h.big _ hw hn
  have := card_le_card hs
  exact ⟨_,hy,_,hw,eq_of_subset_of_card_le hs (by omega),by omega⟩

end ExteriorNine

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}

abbrev outerD (d : Bool) (a : Labels) (s : Positions) := puncture (plane (trim d a)) sᶜ
abbrev outerB (d : Bool) (b : Labels) (s : Positions) : PlaneRows F₂ ↥(sᶜ : Positions) :=
  fun r => onSet (sideRows d b r) sᶜ
abbrev outerN (d : Bool) (c : Labels) (s : Positions) := onSet (table d c) sᶜ
abbrev outerQ (d : Bool) (b : Labels) (s : Positions) := onSet (zeroColumn d b) sᶜ

namespace Inside

variable (h : Inside d a b c s)
include h

theorem outside_nine (hc : s.card = 9) (hw : width (plane (trim d a)) sᶜ ≤ 3)
    (hd : Detects (outerD d a s) (outerB d b s) (outerN d c s))
    (hr : ReadsColumn (outerD d a s) (outerB d b s) (outerN d c s)) :
    ExteriorNine (outerQ d b s) (onSet (coord d a 0) sᶜ) (outerD d a s)
      (outerB d b s) (outerN d c s) := by
  have he : sᶜ.card = 13 := by rw [card_compl,Fintype.card_fin,hc]
  have hw' : width (plane (projected d a (basisVec 0) 0)) sᶜ ≤ 3 := by rw [trim_eq];exact hw
  have H := h.scheme.nine_product (basisVec_pivot 0) h.physical hc hw'
  dsimp only at H
  rw [trim_eq,zero_eq] at H
  have hp := h.scheme.pivot (basisVec_pivot 0)
  rw [zero_eq] at hp
  refine ⟨(Fintype.card_coe _).trans he,hp.restrict_to h.exterior.off,H.1,H.2.2.1,H.2.2.2,
    h.exterior.cover,h.scheme.table_cover _,?_,?_,?_,hd,hr⟩
  · unfold outerQ
    rw [← zero_eq]
    exact h.scheme.exterior_unique (s := sᶜ) (basisVec_ne 0) (by rw [show 22 - sᶜ.card = s.card by omega];exact h.bound)
      (by rw [moving_eq,← h.physical])
  · intro w hw hn
    have H := h.scheme.exterior_min (w := w) (basisVec_pivot 0) (h.scheme.global (fun h => h.block_thirteen))
      hw' (by rw [trim_eq];exact hw) hn
    omega
  intro x
  have hq := h.exterior
  rw [← zero_eq] at hq
  have hh := (h.scheme.cycle.cycle.global (fun h => h.pencil_eight)).group_size (basisVec_ne _) hq x
  rw [zero_eq] at hh
  unfold outerQ
  omega

end Inside

end Lemmata.MatmulRank23.Binary
