module

public import Lemmata.MatmulRank23.Binary.TwoFours

@[expose] public section

/-!
# Excluding nine physical positions

Compare the weights and projections obtained by adding the two private words. The
contradiction leaves exactly the ten-position obstruction.
-/

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D R : Code F₂ I} {n : Axis × Axis → I → F₂} {b : PlaneRows F₂ I}
    {s : Finset I} {w : I → F₂} {x : Vec}
variable {i j k : Axis} {v u : I → F₂}
variable {y : Vec}

namespace TwoFours

variable (h : TwoFours q z D b n u v w x y)
include h

theorem toggle : TwoFours q z D b n u v (w+u) x y := by
  refine ⟨h.toExteriorNine,h.left,h.right,D.add_mem h.extra h.left,h.gx,h.gy,h.first,h.second,
    h.diff,h.vary.plus ?_,h.vary'.plus ?_⟩
  · rintro ⟨i,hi,j,hj,hij⟩
    exact hij (((bits _).resolve_left (mem_support.mp hi)).trans
      ((bits _).resolve_left (mem_support.mp hj)).symm)
  rintro ⟨i,hi,j,hj,hij⟩
  have he (k) (hk : k ∈ support v) : u k = 0 := by simpa using disjoint_right.mp h.separate hk
  exact hij ((he _ hi).trans (he _ hj).symm)

theorem two_cost : width (rows n) (support w) + 2 ≤ (support w).card := by
  have hw : w ∈ perp (rows q * rows n) := by
    rw [perp_mul,mem_div,← h.prod]
    exact fun _ ht => Submodule.mul_mem_mul ht h.extra
  have he : 2 ≤ width (rows q) (support w) := by
    by_contra! hh
    obtain ⟨i,hi,hi'⟩ := h.vary.bits_on.1
    obtain ⟨j,hj,hj'⟩ := h.vary'.bits_on.1
    apply h.diff
    rw [← mem_group.mp (h.gx.le hi),← mem_group.mp (h.gy.le hj)]
    exact funext (narrow_constant h.cover (by omega) (mem_support.mpr hi') (mem_support.mpr hj'))
  have := support_width hw
  omega

theorem at_least_five (hw : ∃ i, Responds b n w i) : 5 ≤ (support w).card := by
  obtain ⟨i,hi⟩ := hw
  have he : width (rows (rowOut n i)) (support w) ≤ width (rows n) (support w) :=
    Submodule.finrank_mono (Submodule.map_mono (rowOut_le _ _))
  rw [hi.dim] at he
  have := h.two_cost
  omega

theorem upper_pair : (support w).card + (support (w+(u+v))).card ≤ 12 := by
  have he : (support (u+v)).card = 8 := by
    rw [h.united,card_union_of_disjoint h.separate,h.first,h.second]
  have := h.total
  have := support_union_weight w (u+v)
  omega

theorem weight_left : (support (w+u)).card + 2 * (support w ∩ support u).card =
    (support w).card + 4 := by
  have := support_union_weight w u
  have := card_union_add_card_inter (support w) (support u)
  have := h.first
  omega

theorem weight_union : (support w).card + 8 =
    (support w ∪ support (u+v)).card + (support w ∩ support u).card + (support w ∩ support v).card := by
  have hh := card_union_add_card_inter (support w) (support (u+v))
  rw [h.united,inter_union_distrib_left,card_union_of_disjoint
    (Disjoint.mono inter_subset_right inter_subset_right h.separate),card_union_of_disjoint h.separate,
    h.first,h.second] at hh
  rw [h.united]
  omega

theorem line_point {i} (hi : i ∈ support w) :
    point q i = x ∨ point q i = y ∨ point q i = x + y := by
  let C := rows (fun j : support w => atPos q j.val)
  have hc : finrank F₂ C ≤ 2 := (span_at _ _).trans_le
    (anchor_cost h.left h.right h.extra h.cover h.gx.le h.gy.le h.diff h.vary h.vary' h.four)
  have hm (j) (hj : j ∈ support w) : point q j ∈ C := row_mem _ (⟨j,hj⟩ : support w)
  obtain ⟨r,hr,hr'⟩ := h.vary.bits_on.1
  obtain ⟨t,ht,ht'⟩ := h.vary'.bits_on.1
  have he := mem_group.mp (h.gx.le hr)
  have he' := mem_group.mp (h.gy.le ht)
  let B := Submodule.span F₂ ({x,y} : Set Vec)
  have hx : x ∈ B := Submodule.subset_span (by simp)
  have hy : y ∈ B := Submodule.subset_span (by simp)
  have hxy : B ≤ C := by
    refine Submodule.span_le.mpr ?_
    rintro z (rfl|hz)
    · exact he ▸ hm r (mem_support.mpr hr')
    rw [Set.mem_singleton_iff.mp hz]
    exact he' ▸ hm t (mem_support.mpr ht')
  have hd : 2 ≤ finrank F₂ B := by
    by_contra! hh
    exact h.diff (unique_word (C := B) (Nat.le_of_lt_succ hh) hx hy (he ▸ h.point_ne r) (he' ▸ h.point_ne t))
  have hv : point q i ∈ B := (Submodule.eq_of_le_of_finrank_le hxy (hc.trans hd)).symm ▸ hm _ hi
  obtain ⟨a,b,hv⟩ := Submodule.mem_span_pair.mp hv
  rcases bits a with h1|h1 <;> rcases bits b with h2|h2 <;> simp [h1,h2] at hv
  · exact (h.point_ne i hv.symm).elim
  · exact .inr (.inl hv.symm)
  · exact .inl hv.symm
  exact .inr (.inr hv.symm)

theorem transfer {Y} (hy : Y ∈ rows n) (hz : ∀ i ∈ support u, Y i = 0)
    {t} (ht : support w ∩ support v = {t}) : Y t = 0 := by
  obtain ⟨a,ha⟩ := h.vary.bits_on.1
  obtain ⟨a',ha'⟩ := h.vary'.bits_on.1
  have hx : x ≠ 0 := (mem_group.mp (h.gx.le ha.1)) ▸ h.point_ne a
  have hy' : y ≠ 0 := (mem_group.mp (h.gy.le ha'.1)) ▸ h.point_ne a'
  have hex : ∃ f : Vec, f ⬝ᵥ x = 1 ∧ f ⬝ᵥ y = 1 := by
    by_contra! hno
    have H : x = x + y := by
      refine (annih_eq ?_).resolve_left hx
      intro f hf
      apply (bits _).resolve_right
      intro he
      have hh := annih_iff.mp hf
      rw [add_dotProduct,he] at hh
      exact hno f ((dotProduct_comm _ _).trans he) ((dotProduct_comm _ _).trans
        (add_left_cancel (hh.trans (CharTwo.add_self_eq_zero _).symm)))
    exact hy' (add_left_cancel (H.symm.trans (add_zero _).symm))
  obtain ⟨f,hf,hf'⟩ := hex
  let e := ∑ j, f j • q j
  have he : e ∈ rows q := Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (row_mem _ _))
  have h1 (i) : e i = f ⬝ᵥ point q i := by simp [e,Finset.sum_apply,dotProduct,point]
  have hv : e * w ∈ perp (rows n) := h.prod.le (Submodule.mul_mem_mul he h.extra)
  have hh := mem_perp.mp hv Y hy
  rw [dotProduct,sum_eq_single t] at hh
  · have hm := mem_inter.mp (show t ∈ support w ∩ support v by rw [ht];simp)
    simpa [h1,mem_group.mp (h.gy.le hm.2),hf',(bits _).resolve_left (mem_support.mp hm.1)] using hh
  · intro i _ hi
    by_cases hw : w i = 0
    · simp [hw]
    rcases h.line_point (mem_support.mpr hw) with h2|h2|h2
    · simp [hz i (h.gx.ge (mem_group.mpr h2))]
    · exact (hi (mem_singleton.mp (ht ▸ mem_inter.mpr ⟨mem_support.mpr hw,h.gy.ge (mem_group.mpr h2)⟩))).elim
    simp [h1,h2,dotProduct_add,hf,hf',ZModModule.add_self]
  simp

theorem singleton_impossible (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hu : Responds b n u i) (hv : Responds b n v j) (hw : Responds b n w k)
    (huk : SilentBit b n u k) (hwj : SilentBit b n w j)
    (hti : Signal b n (w+u) i) (htk : Signal b n (w+u) k)
    (hs : (support w).card = 5) (hs' : (support (w+u)).card = 5)
    (hh : (support w ∩ support v).card = 1) : False := by
  obtain ⟨t,ht⟩ := card_eq_one.mp hh
  have hm := mem_inter.mp (show t ∈ support w ∩ support v by rw [ht];simp)
  have he : width (rows n) (support (w+u)) ≤ 3 := by have := h.toggle.two_cost;omega
  have hd : width (rows n) (support w) ≤ 3 := by have := h.two_cost;omega
  obtain ⟨l,hl⟩ := h.outputs t
  have hy : restrict F₂ (support v) (n l) ∈ puncture (rows (rowOut n j)) (support v) := by
    rw [hv.spans h.flip.left_rank]
    exact ⟨_,row_mem n l,rfl⟩
  obtain ⟨Y,hY,hy⟩ := hy
  have hz : restrict F₂ (support w) Y ∈ puncture (rows (rowOut n k)) (support w) := by
    rw [hw.spans hd]
    exact ⟨_,rowOut_le _ _ hY,rfl⟩
  obtain ⟨Z,hZ,hz⟩ := hz
  have hf : readOut b w j Z = 0 := by
    unfold readOut
    rw [hz]
    exact hwj.zero hY
  have hg := hti.cancel htk hij hik hjk he (rowOut_le _ _ hZ)
  rw [readOut_add,hf,zero_add] at hg
  have hu' : readOut b u i Z = 0 := by
    rw [readOut_three b u Z hij hik hjk,hg,huk.zero hZ,zero_add]
  have h0 := h.transfer (rowOut_le _ _ hZ) (hu.injects h.left_rank (rowOut_le _ _ hZ) hu') ht
  have h1 : Z t = Y t := congrFun hz ⟨t,hm.1⟩
  have h2 : Y t = n l t := congrFun hy ⟨t,hm.2⟩
  exact hl (h2.symm.trans (h1.symm.trans h0))

theorem split_sizes (hw : Responds b n w k) (ht : Responds b n (w+u) k)
    (hb : 5 ≤ width (rows n) (support (w+(u+v))))
    (hu : 2 ≤ (support w ∩ support u).card) :
    (support w).card = 5 ∧ (support (w+u)).card = 5 ∧ (support w ∩ support v).card = 1 := by
  have hh := h.toggle.flip.toggle.two_cost
  rw [add_assoc] at hh
  have := h.at_least_five ⟨_,hw⟩
  have := h.toggle.at_least_five ⟨_,ht⟩
  have := h.upper_pair
  have := h.weight_left
  have := h.weight_union
  have := h.total
  have := support_union_weight w (u+v)
  have he : (support (u+v)).card = 8 := by
    rw [h.united,card_union_of_disjoint h.separate,h.first,h.second]
  omega

end TwoFours

omit [DecidableEq I] in
theorem Responds.plus (hu : Responds b n u i) (hv : SilentBit b n v i) :
    Responds b n (u+v) i := by
  intro j k
  rw [answer_add,hu j k,hv j k,add_zero]

omit [DecidableEq I] in
theorem SilentBit.plus (hu : SilentBit b n u i) (hv : Responds b n v i) :
    Responds b n (u+v) i := by rw [add_comm];exact hv.plus hu

omit [DecidableEq I] in
theorem SilentBit.both (hu : SilentBit b n u i) (hv : SilentBit b n v i) :
    SilentBit b n (u+v) i := by
  intro j k
  rw [answer_add,hu j k,hv j k,add_zero]

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {s : Positions} {i j k : Axis} {x y : Vec}

abbrev PairedDigits (d : Bool) (a b c : Labels) (s : Positions) (i j k : Axis) (x y : Vec) :=
  TwoFours (outerQ d b s) (onSet (coord d a 0) sᶜ) (outerD d a s) (outerB d b s) (outerN d c s)
    (digit d a s i) (digit d a s j) (digit d a s k) x y

namespace Tripod

variable (h : Tripod d a b c s)
include h

theorem triple_width (hc : s.card = 9) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    5 ≤ width (rows (outerN d c s))
      (support (digit d a s k + (digit d a s i + digit d a s j))) := by
  have he := (outerD d a s).add_mem (h.mem k) ((outerD d a s).add_mem (h.mem i) (h.mem j))
  exact (h.signal hc he ((h.other hc hik.symm).plus ((h.basic hc i).plus (h.other hc hij.symm)))).five
    (h.signal hc he ((h.other hc hjk.symm).plus ((h.other hc hij).plus (h.basic hc j))))
    (h.signal hc he ((h.basic hc k).plus ((h.other hc hik).both (h.other hc hjk))))
    hij hik hjk

theorem no_split (hc : s.card = 9) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (H : PairedDigits d a b c s i j k x y)
    (hu : 2 ≤ (support (digit d a s k) ∩ support (digit d a s i)).card) : False := by
  have hw := (h.basic hc k).plus (h.other hc hik)
  obtain ⟨hw1,hw2,hh⟩ := H.split_sizes (h.basic hc k) hw (h.triple_width hc hij hik hjk) hu
  have he := (outerD d a s).add_mem (h.mem k) (h.mem i)
  exact H.singleton_impossible hij hik hjk (h.basic hc i) (h.basic hc j) (h.basic hc k)
    (h.other hc hik) (h.other hc hjk.symm) (h.signal hc he ((h.other hc hik.symm).plus (h.basic hc i)))
    (h.signal hc he hw) hw1 hw2 hh

theorem no_pair (hc : s.card = 9) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (H : PairedDigits d a b c s i j k x y) : False := by
  have hi := mt (h.no_split hc hij hik hjk H) id
  have hj := mt (h.no_split hc hij.symm hjk hik H.flip) id
  have := H.at_least_five ⟨k,h.basic hc k⟩
  have := H.weight_union
  have := H.total
  omega

end Tripod

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}

open TensorRank

namespace Tripod

variable (h : Tripod d a b c s)
include h

theorem span_three {i j k : Axis} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (w) (hw : w ∈ outerD d a s) :
    ∃ p q r : F₂, w = p • digit d a s i + q • digit d a s j + r • digit d a s k := by
  rw [h.digits] at hw
  obtain ⟨f,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hw
  refine ⟨f i,f j,f k,?_⟩
  have he : (univ : Finset Axis) = {i,j,k} := by revert i j k;decide
  rw [he,sum_insert (by simp [hij,hik]),sum_insert (by simp [hjk]),sum_singleton,add_assoc]

theorem ten : s.card = 10 := by
  refine h.size.resolve_left fun hc => ?_
  have H := h.nine hc
  obtain ⟨x,hx,u,hu,hu',h1⟩ := H.other 0
  obtain ⟨y,hy,v,hv,hv',h2⟩ := H.other x
  have hd : Disjoint (support u) (support v) := by
    rw [hu',hv']
    exact disjoint_left.mpr fun _ hr ht => hy ((mem_group.mp ht).symm.trans (mem_group.mp hr))
  have hy' : y ≠ 0 := by
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (support v).card by omega)
    exact (mem_group.mp (hv'.le hr)) ▸ H.point_ne r
  obtain ⟨i,rfl⟩ := h.unit_word hu (by omega)
  obtain ⟨j,rfl⟩ := h.unit_word hv (by omega)
  have hij : i ≠ j := by
    intro he
    subst j
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (support (digit d a s i)).card by omega)
    exact disjoint_left.mp hd hr hr
  obtain ⟨k,hik,hjk⟩ := (by decide : ∀ i j : Axis, ∃ k, i ≠ k ∧ j ≠ k) i j
  exact h.no_pair hc hij hik hjk
    ⟨H,hu,hv,h.mem k,hu',hv',h1,h2,hy.symm,H.varies hu' h1 hx (h.span_three hij hik hjk) hd,
      H.varies hv' h2 hy' (h.span_three hij.symm hjk hik) hd.symm⟩

end Tripod

theorem Inside.ten (h : Inside d a b c s) (hw : width (plane (trim d a)) sᶜ = 3) : s.card = 10 := by
  refine h.size.resolve_left fun hc => ?_
  obtain ⟨_,_,H⟩ := h.tripod hw (h.nine_full hc hw)
  have := H.ten
  omega

theorem rank_iff_ten_inside :
    Tensor.rank (matmulTensor 3) ≤ 22 ↔
      ∃ d a b c s, Inside d a b c s ∧ width (plane (trim d a)) sᶜ = 3 ∧ s.card = 10 := by
  rw [rank_iff_normal_inside]
  constructor
  · rintro ⟨_,_,_,_,_,h,hw⟩
    exact ⟨_,_,_,_,_,h,hw,h.ten hw⟩
  rintro ⟨_,_,_,_,_,h,hw,_⟩
  exact ⟨_,_,_,_,_,h,hw⟩

theorem rank_iff_hasTen : Tensor.rank (matmulTensor 3) ≤ 22 ↔ HasTen := by
  constructor
  · intro hr
    obtain ⟨d,a,b,c,s,h,_,hc⟩ := rank_iff_ten_inside.mp hr
    by_contra ht
    have hh := h.scheme.cycle.cycle.global (no_ten ht) _
      (show Ruling (rulingSpace d (basisVec 0)) from ⟨_,_,basisVec_ne _,rfl⟩)
    rw [← h.physical,hc] at hh
    omega
  exact fun ht => rank_iff_ten_or_nine.mpr (.inl ht)

end Lemmata.MatmulRank23.Binary
