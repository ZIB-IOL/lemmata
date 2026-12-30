module

public import Lemmata.MatmulRank23.Binary.TripodDrop

@[expose] public section

/-!
# Two private exterior supports

Compare projected outputs on a private group and its complement. For two private words of
weight four, their union with a third coordinate uses at most ten positions.
-/

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D R : Code F₂ I} {n : Axis × Axis → I → F₂} {b : PlaneRows F₂ I}
    {s : Finset I} {w : I → F₂} {x : Vec}
variable {i j k : Axis} {v u : I → F₂}
variable {y : Vec}

noncomputable def readOutAt (b : PlaneRows F₂ I) (s : Finset I) (r : Axis) :
    (s → F₂) →ₗ[F₂] Vec where
  toFun y j := restrict F₂ s (probe b (normal r) j) ⬝ᵥ y
  map_add' _ _ := funext fun _ => dotProduct_add _ _ _
  map_smul' _ _ := funext fun _ => dotProduct_smul _ _ _

noncomputable def readOut (b : PlaneRows F₂ I) (w : I → F₂) (r : Axis) (y : I → F₂) :=
  readOutAt b (support w) r (restrict F₂ (support w) y)

noncomputable def blockRank (b : PlaneRows F₂ I) (n : Axis × Axis → I → F₂) (w : I → F₂)
    (r i : Axis) := finrank F₂ (rows (fun k => readOut b w r (n (i,k))))

omit [DecidableEq I] in
theorem readOut_apply (b : PlaneRows F₂ I) (w : I → F₂) (r : Axis) (y : I → F₂) (j) :
    readOut b w r y j = (w * probe b (normal r) j) ⬝ᵥ y := by
  change restrict F₂ (support w) (probe b (normal r) j) ⬝ᵥ restrict F₂ (support w) y = _
  rw [restricted_dot,dotProduct_comm]
  have hh : y ⬝ᵥ (w * probe b (normal r) j) = (probe b (normal r) j * y) ⬝ᵥ w := by
    simp [dotProduct,mul_comm,mul_left_comm]
  rw [hh,support_dot]
  rfl

omit [DecidableEq I] in
theorem readOut_map (b : PlaneRows F₂ I) (n : Axis × Axis → I → F₂) (w : I → F₂) (r i : Axis) :
    finrank F₂ ((puncture (rows (rowOut n i)) (support w)).map (readOutAt b (support w) r)) =
      blockRank b n w r i := by
  rw [← rows_onSet,rows,Submodule.map_span,← Set.range_comp]
  rfl

omit [DecidableEq I] [Fintype I] in
theorem rowOut_le (n : Axis × Axis → I → F₂) (i : Axis) : rows (rowOut n i) ≤ rows n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact row_mem n (i,j)

omit [DecidableEq I] in
theorem Responds.rank (h : Responds b n w i) : blockRank b n w i i = 3 := by
  let f := fun k => readOut b w i (n (i,k))
  have hd (j k) : basisVec j ⬝ᵥ f k = if j = k then 1 else 0 := by
    rw [basisVec,single_dotProduct,one_mul]
    exact (readOut_apply b w i _ j).trans (h j k)
  exact (dual_dim hd).trans (Fintype.card_fin _)

omit [DecidableEq I] in
theorem Responds.compare (hi : Responds b n w i) (hj : Responds b n w j) :
    6 ≤ width (rows n) (support w) + blockRank b n w j i := by
  let N := puncture (rows n) (support w)
  let M := readOutAt b (support w) j
  have he (r) : puncture (rows (rowOut n r)) (support w) ≤ N := Submodule.map_mono (rowOut_le _ _)
  have ht : finrank F₂ ((puncture (rows (rowOut n j)) (support w)).map M) ≤ finrank F₂ (N.map M) := Submodule.finrank_mono (Submodule.map_mono (he j))
  have hu := Submodule.finrank_mono (inf_le_inf_left (LinearMap.ker M) (he i))
  rw [inf_comm,inf_comm (LinearMap.ker M) N] at hu
  have hh := map_dim N M
  have hh' := map_dim (puncture (rows (rowOut n i)) (support w)) M
  have hf : finrank F₂ (puncture (rows (rowOut n i)) (support w)) = 3 := hi.dim
  unfold M at *
  rw [readOut_map,hj.rank] at ht
  rw [readOut_map] at hh'
  change 6 ≤ finrank F₂ N + _
  omega

omit [DecidableEq I] in
theorem Responds.spans (hi : Responds b n w i) (hd : width (rows n) (support w) ≤ 3) :
    puncture (rows (rowOut n i)) (support w) = puncture (rows n) (support w) :=
  Submodule.eq_of_le_of_finrank_le (Submodule.map_mono (rowOut_le _ _)) (hd.trans_eq hi.dim.symm)

omit [DecidableEq I] in
theorem Responds.injects (hi : Responds b n w i) (hd : width (rows n) (support w) ≤ 3)
    {y} (hy : y ∈ rows n) (he : readOut b w i y = 0) : ∀ t ∈ support w, y t = 0 := by
  let C := puncture (rows n) (support w)
  let M := readOutAt b (support w) i
  have hh := map_dim C M
  have hm : finrank F₂ (C.map M) = 3 := by
    unfold C M
    rw [← hi.spans hd,readOut_map,hi.rank]
  have hz : finrank F₂ (C ⊓ LinearMap.ker M : Code F₂ ↥(support w)) = 0 := by
    change finrank F₂ C ≤ 3 at hd
    omega
  have ht : restrict F₂ (support w) y ∈ C ⊓ LinearMap.ker M := ⟨⟨_,hy,rfl⟩,he⟩
  rw [Submodule.finrank_eq_zero] at hz
  rw [hz,Submodule.mem_bot] at ht
  exact fun t ht' => congrFun ht ⟨t,ht'⟩

omit [DecidableEq I] in
theorem Responds.vanish (hi : Responds b n w i) (hd : width (rows n) (support w) ≤ 3)
    (hj : blockRank b n w j i = 0) {y} (hy : y ∈ rows n) : readOut b w j y = 0 := by
  rw [← readOut_map,hi.spans hd,Submodule.finrank_eq_zero] at hj
  have hh : readOut b w j y ∈
    (puncture (rows n) (support w)).map (readOutAt b (support w) j) :=
    ⟨_,⟨_,hy,rfl⟩,rfl⟩
  rw [hj,Submodule.mem_bot] at hh
  exact hh

omit [DecidableEq I] in
theorem readOut_add (b : PlaneRows F₂ I) (w v : I → F₂) (r) (y) :
    readOut b (w+v) r y = readOut b w r y + readOut b v r y := by
  funext j
  simp [readOut_apply,add_mul,add_dotProduct]

omit [DecidableEq I] in
theorem readOut_three (b : PlaneRows F₂ I) (w : I → F₂) (y)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    readOut b w i y = readOut b w j y + readOut b w k y := by
  have he : normal i = normal j + normal k := by revert i j k;decide
  funext t
  simp [readOut_apply,he,probe,add_smul,mul_add,add_dotProduct,add_assoc,add_left_comm]

omit [DecidableEq I] in
theorem readOut_zero (b : PlaneRows F₂ I) (w : I → F₂) (n : Axis × Axis → I → F₂) (i)
    (hh : ∀ j k, answer b n w i i j k = 0) {y} (hy : y ∈ rows (rowOut n i)) :
    readOut b w i y = 0 := by
  funext j
  rw [readOut_apply]
  exact dot_zero_rows (fun k => hh j k) hy

theorem correction_bound {a : PlaneRows F₂ I} (h : Slice a b n q)
    (X : Label) (ho : applyLabel (normal j) X i = 0)
    (t : Finset I) (hs : t ⊆ s)
    (hz : ∀ l ∈ s, l ∉ t → ∀ r, shade a X l * n (i,r) l = 0) :
    blockRank (fun r => onSet (b r) sᶜ) (onSet n sᶜ) (restrict F₂ sᶜ (shade a X)) j i ≤ t.card := by
  let f := fun l : t => fun k => probe b (normal j) k l.val
  refine le_trans (Submodule.finrank_mono (show rows _ ≤ rows f from ?_))
    ((rows_card f).trans (Fintype.card_coe _).le)
  apply Submodule.span_le.mpr
  rintro _ ⟨r,rfl⟩
  let g := fun l : t => shade a X l.val * n (i,r) l.val
  apply (Submodule.mem_span_range_iff_exists_fun F₂).mpr
  refine ⟨g,?_⟩
  funext k
  dsimp only
  rw [readOut_apply]
  have he : probe (fun r => onSet (b r) sᶜ) (normal j) k = restrict F₂ sᶜ (probe b (normal j) k) := by
    simp [probe,onSet]
  rw [he]
  change _ = restrict F₂ sᶜ (shade a X * probe b (normal j) k) ⬝ᵥ restrict F₂ sᶜ (n (i,r))
  let m := fun l => (shade a X * probe b (normal j) k) l * n (i,r) l
  have hh : ∑ l ∈ s, m l + ∑ l ∈ sᶜ, m l = 0 := by
    rw [sum_add_sum_compl]
    change (shade a X * probe b (normal j) k) ⬝ᵥ n (i,r) = 0
    rw [h.probe_read,ho,ite_self]
  rw [restricted_dot,← show ∑ l ∈ s, m l = ∑ l ∈ sᶜ, m l from
    add_right_cancel (hh.trans (ZModModule.add_self _).symm)]
  rw [← sum_subset hs (by
    intro l hl ht
    simp only [m,Pi.mul_apply,mul_right_comm (shade a X l),hz l hl ht,zero_mul])]
  rw [Finset.sum_apply,← Finset.sum_attach t m,attach_eq_univ]
  exact sum_congr rfl fun l _ => by simp [m,f,g,mul_right_comm]

structure Signal (b : PlaneRows F₂ I) (n : Axis × Axis → I → F₂) (w : I → F₂)
    (i : Axis) : Prop where
  responds : Responds b n w i
  split : ∀ {j k : Axis}, i ≠ j → i ≠ k → j ≠ k →
    blockRank b n w j i + blockRank b n w k i ≤ 3

def SilentBit (b : PlaneRows F₂ I) (n : Axis × Axis → I → F₂) (w : I → F₂)
    (i : Axis) : Prop := ∀ j k, answer b n w i i j k = 0

omit [DecidableEq I] in
theorem Signal.five (hi : Signal b n w i) (hj : Signal b n w j) (hk : Signal b n w k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    5 ≤ width (rows n) (support w) := by
  have := hi.responds.compare hj.responds
  have := hi.responds.compare hk.responds
  have := hi.split hij hik hjk
  omega

omit [DecidableEq I] in
theorem Signal.cancel (hi : Signal b n w i) (hk : Signal b n w k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hd : width (rows n) (support w) ≤ 3)
    {y} (hy : y ∈ rows n) : readOut b w j y = 0 := by
  have := hi.responds.compare hk.responds
  have := hi.split hij hik hjk
  exact hi.responds.vanish hd (by omega) hy

omit [DecidableEq I] in
theorem SilentBit.zero (h : SilentBit b n w i) {y} (hy : y ∈ rows (rowOut n i)) :
    readOut b w i y = 0 := readOut_zero _ _ _ _ h hy

omit [DecidableEq I] in
theorem answer_add (b : PlaneRows F₂ I) (n : Axis × Axis → I → F₂) (w v : I → F₂) (i j k l) :
    answer b n (w+v) i j k l = answer b n w i j k l + answer b n v i j k l := by
  simp [answer,add_mul,add_dotProduct]

theorem ExteriorNine.varies (h : ExteriorNine q z D b n)
    (hu : support u = group q x) (hc : (support u).card = 4) (hx : x ≠ 0)
    (hd : ∀ e ∈ D, ∃ a b c : F₂, e = a • u + b • v + c • w)
    (hdj : Disjoint (support u) (support v)) : Varies w u := by
  by_contra! hh
  unfold Varies at hh
  push Not at hh
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (support u).card by omega)
  have he (e) (he : e ∈ D) (j) (hj : j ∈ support u) : e j = e i := by
    obtain ⟨a,b,c,rfl⟩ := hd _ he
    have hv (l) (hl : l ∈ support u) : v l = 0 := by
      simpa using disjoint_left.mp hdj hl
    simp [hh _ hj _ hi,(bits _).resolve_left (mem_support.mp hj),
      (bits _).resolve_left (mem_support.mp hi),hv _ hi,hv _ hj]
  have hl : width D (group q x) ≤ 1 := by
    rw [← hu]
    refine le_trans (width_contract D (s := {i}) ?_) (by simpa using width_le_card D {i})
    exact fun e hm hz j hj => (he e hm j hj).trans (hz _ (mem_singleton_self _))
  obtain ⟨l,j,hj,hz⟩ := h.remote hx (by omega)
  have hh' := h.pivot.right_width h.prod x
  rw [hu] at hc
  have ht : width (rightSpace n x) (group q x)ᶜ = 0 := by omega
  rw [width,Submodule.finrank_eq_zero] at ht
  have hm : restrict F₂ (group q x)ᶜ (rectangle n l x) ∈ puncture (rightSpace n x) (group q x)ᶜ :=
    ⟨_,rectangle_in _ _,rfl⟩
  rw [ht,Submodule.mem_bot] at hm
  exact hz (congrFun hm ⟨j,mem_compl.mpr hj⟩)

theorem Pivot.line_capacity (hp : Pivot z q n) (ho : Covers n)
    (hs : width (rows q) s ≤ 2) : 3 ≤ sᶜ.card := by
  obtain ⟨w,hw,hn,hz⟩ := lost_word (hs.trans_lt (by rw [hp.q_dim];decide))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  obtain ⟨⟨j,k⟩,hj⟩ := ho i
  have hv := hp.plus_two (s := sᶜ) (by rwa [compl_compl]) (basisVec_pivot j)
  have := width_le_card (rows n) sᶜ
  by_contra! hlt
  have hh : width (rows (column n (basisVec j))) sᶜ = 0 := by omega
  rw [width,← rows_onSet,Submodule.finrank_eq_zero] at hh
  have hk := row_mem (onSet (column n (basisVec j)) sᶜ) k
  rw [hh,Submodule.mem_bot] at hk
  apply hj
  simpa [onSet,restrict,column,basisVec,Pi.single_apply,ite_mul,ite_apply] using
    congrFun hk ⟨i,mem_compl.mpr fun h => hi (hz i h)⟩

structure TwoFours (q z : Axis → I → F₂) (D : Code F₂ I) (b : PlaneRows F₂ I)
    (n : Axis × Axis → I → F₂) (u v w : I → F₂) (x y : Vec) : Prop
    extends ExteriorNine q z D b n where
  left : u ∈ D
  right : v ∈ D
  extra : w ∈ D
  gx : support u = group q x
  gy : support v = group q y
  first : (support u).card = 4
  second : (support v).card = 4
  diff : x ≠ y
  vary : Varies w u
  vary' : Varies w v

namespace TwoFours

variable (h : TwoFours q z D b n u v w x y)
include h

omit [DecidableEq I] in
theorem flip : TwoFours q z D b n v u w y x :=
  ⟨h.toExteriorNine,h.right,h.left,h.extra,h.gy,h.gx,h.second,h.first,h.diff.symm,h.vary',h.vary⟩

omit [DecidableEq I] in
theorem separate : Disjoint (support u) (support v) := by
  rw [h.gx,h.gy]
  exact disjoint_left.mpr fun _ hi hj => h.diff ((mem_group.mp hi).symm.trans (mem_group.mp hj))

theorem left_rank : width (rows n) (support u) ≤ 3 := by
  have he := private_perp h.cover h.left h.gx.le h.prod.le
  have ht := width_loss he (by intro hz;have := h.first;simp [hz,support] at this)
    (s := (support u)ᶜ) (fun i hi => by simpa using hi)
  have := shorten_lower (rows n) (support u)ᶜ
  rw [compl_compl,card_compl,h.size,h.first] at this
  have hu : width (rows n) (support u) + finrank F₂ (shorten (rows n) (support u)) = 9 :=
    (map_dim _ _).trans h.pivot.dim
  rw [← h.prod,h.four] at ht
  rw [← h.prod] at this
  omega

theorem united : support (u+v) = support u ∪ support v := by
  ext i
  have : i ∈ support u → i ∈ support v → False := fun hi hj => disjoint_left.mp h.separate hi hj
  simp only [mem_union,mem_support,Pi.add_apply] at *
  exact (by decide : ∀ a b : F₂, (a ≠ 0 → b ≠ 0 → False) → (a+b ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0)) _ _ this

theorem total : (support w ∪ support (u+v)).card ≤ 10 := by
  have ht : width (rows q) (support w ∪ support (u+v)) ≤ 2 := by
    apply le_trans _ (anchor_cost h.left h.right h.extra h.cover h.gx.le h.gy.le h.diff
      h.vary h.vary' h.four)
    apply width_contract
    intro e he hz i hi
    rw [h.united] at hi
    rcases mem_union.mp hi with hi|hi
    · exact hz _ hi
    rcases mem_union.mp hi with hi|hi
    · obtain ⟨j,hj,hj'⟩ := h.vary.bits_on.1
      exact (rows_agree ((mem_group.mp (h.gx.le hi)).trans (mem_group.mp (h.gx.le hj)).symm) he).trans
        (hz _ (mem_support.mpr hj'))
    obtain ⟨j,hj,hj'⟩ := h.vary'.bits_on.1
    exact (rows_agree ((mem_group.mp (h.gy.le hi)).trans (mem_group.mp (h.gy.le hj)).symm) he).trans
      (hz _ (mem_support.mpr hj'))
  have := h.pivot.line_capacity h.outputs ht
  rw [card_compl,h.size] at this
  omega

end TwoFours

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}

namespace Tripod

variable (h : Tripod d a b c s)
include h

theorem row_confined (hc : s.card = 9) {k} (hk : k ∈ s) (i) (hi : k ∉ atomSet d a i) (j) :
    table d c (i,j) k = 0 := by
  obtain ⟨t,ht⟩ := h.atom_cover hc hk
  have he : i ≠ t := fun e => hi (e.symm ▸ ht)
  obtain ⟨r,hr⟩ := Function.ne_iff.mp (dir_ne t)
  have H := h.scheme.priced_zero.slice.atom (v := dir t) (f := basisVec t) rfl
    (h.atom_size hc t) ((bits _).resolve_left hr) (basisVec_pivot t) (mem_support.mp ht)
  rw [H.2 i j,basisVec_apply,ite_eq_right he,zero_mul]

noncomputable abbrev rankAt (d : Bool) (b c : Labels) (s : Positions) (w : ↥(sᶜ : Positions) → F₂) :=
  blockRank (outerB d b s) (outerN d c s) w

theorem correction (hc : s.card = 9) (X : Label) (j i) (hj : applyLabel (normal j) X i = 0) :
    rankAt d b c s (restrict F₂ sᶜ (shade (trim d a) X)) j i ≤
      (atomSet d a i ∩ support (shade (trim d a) X)).card := by
  apply correction_bound h.scheme.priced_zero.slice X hj _
    (inter_subset_left.trans (h.sub i))
  intro l hl ht r
  by_cases hh : l ∈ atomSet d a i
  · have he : shade (trim d a) X l = 0 :=
      not_not.mp fun hz => ht (mem_inter.mpr ⟨hh,mem_support.mpr hz⟩)
    rw [he,zero_mul]
  rw [h.row_confined hc hl i hh r,mul_zero]

theorem split (hc : s.card = 9) (X : Label) {i j k : Axis}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : coordBit X i = 1) :
    let w := restrict F₂ sᶜ (shade (trim d a) X)
    rankAt d b c s w j i + rankAt d b c s w k i ≤ 3 := by
  intro w
  have hh (r : Axis) (hr : i ≠ r) :
      applyLabel (normal r) (X + leg i) i = applyLabel (normal r) X i + 1 := by
    have hu := unit_dir r i
    rw [ite_eq_right hr.symm] at hu
    simp only [applyLabel,Pi.add_apply,leg,simpleLabel,basisVec_pivot,mul_one,mul_add,sum_add_distrib]
    exact congrArg (_ + ·) hu
  have he : applyLabel (normal j) X i + applyLabel (normal k) X i = 1 := by
    have hn : normal i = normal j + normal k := (by decide : ∀ i j k : Axis, i ≠ j → i ≠ k → j ≠ k → normal i = normal j + normal k) i j k hij hik hjk
    rw [coordBit,hn] at hi
    simpa only [applyLabel,Pi.add_apply,add_mul,sum_add_distrib] using hi
  have heq : restrict F₂ sᶜ (shade (trim d a) (X + leg i)) = w := by
    rw [map_add,map_add]
    refine add_eq_left.mpr ?_
    exact funext fun l => h.on_atom i _ (mem_compl.mp l.property)
  let t := atomSet d a i
  let m := shade (trim d a) X
  have ht : t ∩ support (shade (trim d a) (X + leg i)) = t \ (t ∩ support m) := by
    ext l
    by_cases hl : l ∈ t
    · have h1 : shade (trim d a) (leg i) l = 1 := (bits _).resolve_left (mem_support.mp hl)
      simp [hl,map_add,h1,m,show ∀ x : F₂, x + 1 ≠ 0 ↔ x = 0 from by decide]
    simp [hl]
  have hle := card_le_card (show t ∩ support m ⊆ t from inter_subset_left)
  have hw := card_sdiff_of_subset (show t ∩ support m ⊆ t from inter_subset_left)
  have h1 (r) (hr : applyLabel (normal r) X i = 0) :
      rankAt d b c s w r i ≤ (t ∩ support m).card := h.correction hc X _ _ hr
  have h2 (r) (hr : i ≠ r) (hl : applyLabel (normal r) X i = 1) :
      rankAt d b c s w r i ≤ (t \ (t ∩ support m)).card := by
    rw [← ht,← heq]
    exact h.correction hc _ _ _ (by rw [hh _ hr,hl,ZModModule.add_self])
  have : t.card = 3 := h.atom_size hc i
  rcases bits (applyLabel (normal j) X i) with hz|hz
  · have := h1 _ hz
    have := h2 k hik (by simpa [hz] using he)
    omega
  have := h2 j hij hz
  have := h1 k (add_left_cancel ((congrArg (· + applyLabel (normal k) X i) hz.symm).trans
    (he.trans (add_zero _).symm)))
  omega

end Tripod

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {s : Positions}

namespace Tripod

variable (h : Tripod d a b c s)
include h

theorem signal (hc : s.card = 9) {w} (hw : w ∈ outerD d a s) {i}
    (hr : Responds (outerB d b s) (outerN d c s) w i) :
    Signal (outerB d b s) (outerN d c s) w i := by
  refine ⟨hr,?_⟩
  obtain ⟨v,hv,rfl⟩ := hw
  rw [← shade_range] at hv
  obtain ⟨X,rfl⟩ := hv
  have hx := hr 0 0
  rw [h.scheme.priced_zero.slice.clean_answer X i 0 0 (fun _ hk => h.clean hc hk _ _ _)] at hx
  exact fun {_ _} hij hik hjk => h.split hc X hij hik hjk (by simpa using hx)

theorem basic (hc : s.card = 9) (i) :
    Responds (outerB d b s) (outerN d c s) (digit d a s i) i :=
  h.respond hc (by rw [coord_lift,ite_eq_left rfl])

theorem other (hc : s.card = 9) {i j} (hij : i ≠ j) :
    SilentBit (outerB d b s) (outerN d c s) (digit d a s i) j := by
  intro k l
  unfold digit
  rw [h.scheme.priced_zero.slice.clean_answer (liftTest i) j k l
    (fun _ hk => h.clean hc hk _ _ _),coord_lift,ite_eq_right hij,ite_self]

end Tripod

end Lemmata.MatmulRank23.Binary
