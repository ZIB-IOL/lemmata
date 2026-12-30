module

public import Lemmata.MatmulRank23.Binary.ShortInside

@[expose] public section

/-!
# Two normal forms on the inside

The trace and triangular forms have different pencil constraints. In the triangular form,
three active positions outside the first support force at least ten positions.
-/

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {x y z : I → F₂}
    {b : PlaneRows F₂ I} {l m : Axis → I → F₂} {Q : Code F₂ I}

structure Angle (x y z : I → F₂) (b : PlaneRows F₂ I) (l m : Axis → I → F₂)
    (Q : Code F₂ I) : Prop where
  size : Fintype.card I = 9 + finrank F₂ Q
  readX : ∀ r j k, (x * b r j) ⬝ᵥ l k = if r = 0 ∧ j = k then 1 else 0
  readZ : ∀ r j k, (z * b r j) ⬝ᵥ l k = if r = 1 ∧ j = k then 1 else 0
  readY : ∀ r j k, (y * b r j) ⬝ᵥ m k = if r = 0 ∧ j = k then 1 else 0
  passX : ∀ r j k, (x * b r j) ⬝ᵥ m k = 0
  passZ : ∀ r j k, (z * b r j) ⬝ᵥ m k = 0
  passY : ∀ r j k, (y * b r j) ⬝ᵥ l k = 0
  quiet : ∀ v ∈ Q, ∀ r j, (x * b r j) ⬝ᵥ v = 0 ∧ (y * b r j) ⬝ᵥ v = 0 ∧ (z * b r j) ⬝ᵥ v = 0

def arc (x z : I → F₂) := support x ∪ support z

def stripRows (x z : I → F₂) : Fin 2 → I → F₂ := ![x,z]

def leftover (m : Axis → I → F₂) (Q : Code F₂ I) := perp (rows m ⊔ Q)

namespace Angle

variable (h : Angle x y z b l m Q)
include h

omit [DecidableEq I] in
theorem six : finrank F₂ (leftover m Q) = 6 := by
  let f (j : Axis) := y * b 0 j
  have hd (j k) : f j ⬝ᵥ m k = if j = k then 1 else 0 := by simp [f,h.readY]
  have hh (j) (v) (hv : v ∈ Q) : f j ⬝ᵥ v = 0 := (h.quiet v hv 0 j).2.1
  have ht := perp_dim (rows m ⊔ Q)
  rw [dual_extra hd hh,h.size,Fintype.card_fin] at ht
  unfold leftover;omega

omit [DecidableEq I] in
theorem reach (p t : ShortIndex) :
    (stripRows x z p.1 * l p.2) ⬝ᵥ flat b t = if p = t then 1 else 0 := by
  obtain ⟨r,j⟩ := p
  obtain ⟨u,k⟩ := t
  change (stripRows x z r * l j) ⬝ᵥ b u k = _
  rw [show (stripRows x z r * l j) ⬝ᵥ b u k = (stripRows x z r * b u k) ⬝ᵥ l j by
    simp [dotProduct,mul_right_comm]]
  fin_cases r <;> simp [stripRows,h.readX,h.readZ,eq_comm]

omit h in
theorem central (r) (i) (hi : i ∉ arc x z) : stripRows x z r i = 0 := by
  simp only [arc,mem_union,mem_support,not_or,not_not] at hi
  fin_cases r
  · exact hi.1
  exact hi.2

theorem full : width (plane b) (arc x z) = 6 := by
  rw [width_exact,dual_dim h.reach]
  · simp [ShortIndex,Axis]
  intro w hw hz
  apply dual_zero h.reach hw
  intro p
  apply sum_eq_zero
  intro i _
  by_cases hi : i ∈ arc x z
  · simp [hz i hi]
  simp [central _ _ hi]

omit h [DecidableEq I] in
theorem in_leftover {u} (hm : ∀ j, u ⬝ᵥ m j = 0) (hq : ∀ v ∈ Q, u ⬝ᵥ v = 0) :
    u ∈ leftover m Q := by
  intro v hv
  obtain ⟨w,hw,t,ht,rfl⟩ := Submodule.mem_sup.mp hv
  change (w+t) ⬝ᵥ u = 0
  rw [dotProduct_comm,dotProduct_add,dot_zero_rows hm hw,hq t ht,add_zero]

omit [DecidableEq I] in
theorem mixed : rows (stripRows x z) * plane b ≤ leftover m Q := by
  apply mul_rows_le
  intro r w hw
  obtain ⟨f,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hw
  rw [Finset.mul_sum]
  apply Submodule.sum_mem
  rintro ⟨t,j⟩ _
  rw [mul_smul_comm]
  apply Submodule.smul_mem
  fin_cases r
  · exact in_leftover (h.passX t j) (fun v hv => (h.quiet v hv t j).1)
  exact in_leftover (h.passZ t j) (fun v hv => (h.quiet v hv t j).2.2)

omit [DecidableEq I] in
theorem on_edge (j) : y * b 1 j ∈ leftover m Q :=
  in_leftover (by intro k;simp [h.readY]) (fun v hv => (h.quiet v hv _ _).2.1)

theorem agree : puncture (leftover m Q) (arc x z) = puncture (plane b) (arc x z) := by
  have hc : Covers (onSet (stripRows x z) (arc x z)) := by
    intro i
    rcases mem_union.mp i.property with hi|hi
    · exact ⟨0,show x i ≠ 0 from mem_support.mp hi⟩
    exact ⟨1,show z i ≠ 0 from mem_support.mp hi⟩
  have he := (puncture_product (stripRows x z) (plane b) (arc x z)).trans (Submodule.map_mono h.mixed)
  have ht : width (leftover m Q) (arc x z) ≤ width (plane b) (arc x z) := by
    rw [h.full];exact (width_le _ _).trans h.six.le
  rw [hc.equal ((Submodule.finrank_mono he).trans ht)] at he
  exact (Submodule.eq_of_le_of_finrank_le he ht).symm

theorem keep_z {w} (hw : w ∈ leftover m Q) : z * w ∈ leftover m Q := by
  obtain ⟨v,hv,he⟩ := mem_puncture.mp (show restrict F₂ (arc x z) w ∈ puncture (plane b) (arc x z)
    by rw [← h.agree];exact ⟨_,hw,rfl⟩)
  have ht : z * w = z * v := by
    funext i
    by_cases hi : z i = 0
    · simp [hi]
    exact congrArg (z i * ·) (he ⟨i,mem_union_right _ (mem_support.mpr hi)⟩).symm
  rw [ht]
  exact h.mixed (Submodule.mul_mem_mul (row_mem _ 1) hv)

theorem orth {v} (hv : v ∈ perp (plane b)) (hs : SupportedOn (arc x z) v)
    {w} (hw : w ∈ leftover m Q) : w ⬝ᵥ v = 0 := by
  obtain ⟨t,ht,he⟩ := mem_puncture.mp (show restrict F₂ (arc x z) w ∈ puncture (plane b) (arc x z)
    by rw [← h.agree];exact ⟨_,hw,rfl⟩)
  rw [← mem_perp.mp hv _ ht]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ arc x z
  · exact congrArg (· * v i) (he ⟨i,hi⟩).symm
  simp [hs i hi]

end Angle

noncomputable def readRow (m : Axis → I → F₂) (t : Vec) : I → F₂ := ∑ j, t j • m j

namespace Angle

variable (h : Angle x y z b l m Q)
include h

omit [DecidableEq I] in
theorem cancel (t : Vec) : x * readRow l t + y * readRow m t ∈ perp (plane b) := by
  rw [mem_perp]
  intro v hv
  rw [dotProduct_comm]
  apply dot_zero_rows _ hv
  rintro ⟨r,j⟩
  have he (f g : I → F₂) : (f * g) ⬝ᵥ flat b (r,j) = (f * b r j) ⬝ᵥ g := by
    simp [dotProduct,flat,mul_right_comm]
  rw [add_dotProduct,he,he]
  simp only [readRow,dotProduct_sum,dotProduct_smul,h.readX,h.readY,CharTwo.add_self_eq_zero]

theorem active_detect (t : Vec)
    (ht : ∀ i, x i = 0 → z i = 0 → y i ≠ 0 → readRow m t i = 0)
    (hu : ∀ i, x i = 0 → z i ≠ 0 → readRow l t i = 0) : t = 0 := by
  let v := x * readRow l t + y * readRow m t
  have hs : SupportedOn (arc x z) v := by
    intro i hi
    simp only [arc,mem_union,mem_support,not_or,not_not] at hi
    by_cases hy : y i = 0
    · simp [v,hi.1,hy]
    simp [v,hi.1,ht i hi.1 hi.2 hy]
  funext j
  have hz : z * b 1 j ∈ leftover m Q :=
    h.mixed (Submodule.mul_mem_mul (row_mem _ 1) (row_mem (flat b) (1,j)))
  have hh := h.orth (h.cancel t) hs hz
  have h1 : (z * b 1 j) ⬝ᵥ (x * readRow l t) = (z * b 1 j) ⬝ᵥ readRow l t := by
    apply sum_congr rfl
    intro i _
    by_cases hx : x i = 0
    · by_cases he : z i = 0
      · simp [he]
      simp [hu _ hx he]
    simp [(bits _).resolve_left hx]
  have h2 : (z * b 1 j) ⬝ᵥ (y * readRow m t) = 0 := by
    have hm : readRow m t ∈ rows m ⊔ Q :=
      (show rows m ≤ rows m ⊔ Q from le_sup_left)
        (Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (row_mem _ _)))
    have hh := mem_perp.mp (h.keep_z (h.on_edge j)) _ hm
    simpa [dotProduct,mul_left_comm,mul_comm,mul_assoc] using hh
  rw [dotProduct_add,h1,h2] at hh
  simpa [readRow,dotProduct_sum,dotProduct_smul,h.readZ] using hh

theorem active_three : 3 ≤ (arc y z \ support x).card := by
  let O := arc y z \ support x
  let f (i : O) : Vec := fun j => if z i = 0 then m j i else l j i
  have he : perp (rows f) = ⊥ := by
    apply eq_bot_iff.mpr
    intro t ht
    have hh (i : O) := mem_perp.mp ht _ (row_mem f i)
    apply h.active_detect t
    · intro i hi hz hy
      have ho : i ∈ O := mem_sdiff.mpr ⟨mem_union_left _ (mem_support.mpr hy),fun h => mem_support.mp h hi⟩
      simpa [readRow,Finset.sum_apply,f,hz,dotProduct,mul_comm] using hh ⟨i,ho⟩
    intro i hi hz
    have ho : i ∈ O := mem_sdiff.mpr ⟨mem_union_right _ (mem_support.mpr hz),fun h => mem_support.mp h hi⟩
    simpa [readRow,Finset.sum_apply,f,hz,dotProduct,mul_comm] using hh ⟨i,ho⟩
  have hh := perp_dim (rows f)
  rw [he,finrank_bot,zero_add,Fintype.card_fin] at hh
  exact hh.ge.trans ((rows_card f).trans (Fintype.card_coe _).le)

theorem three_off : 3 ≤ (support x)ᶜ.card :=
  h.active_three.trans (card_le_card fun _ hi => mem_compl.mpr (mem_sdiff.mp hi).2)

end Angle

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}

open TensorRank

/-- After normalizing the pivot, `s` is the silent set of column zero. Its cardinality is
also a global upper bound for the number of silent positions of any ruling. -/
structure Inside (d : Bool) (a b c : Labels) (s : Positions) : Prop where
  scheme : Oriented d a b c
  many : 9 ≤ s.card
  bound : Globally (fun a => PhysicalBound a s.card)
  exterior : Exterior (zeroColumn d b) sᶜ

namespace Inside

variable (h : Inside d a b c s)
include h

theorem physical : s = silent b (rulingSpace d (basisVec 0)) := by
  apply eq_of_subset_of_card_le _ (h.scheme.cycle.cycle.global h.bound (rulingSpace d (basisVec 0)) ⟨_,_,basisVec_ne _,rfl⟩)
  intro i hi
  rw [← compl_compl (silent _ _),← moving_eq,mem_compl,mem_movingSet,not_not,zero_eq]
  exact funext (h.exterior.off _ (notMem_compl.mpr hi))

theorem off (i) (hi : i ∈ s) (j) : zeroColumn d b j i = 0 :=
  h.exterior.off _ (notMem_compl.mpr hi) j

theorem small : s.card ≤ 10 := h.physical ▸
  h.scheme.cycle.cycle.global (fun h => h.physical_ten) _ ⟨_,_,basisVec_ne _,rfl⟩

theorem size : s.card = 9 ∨ s.card = 10 := by
  have := h.many
  have := h.small
  omega

theorem lower : 3 ≤ width (plane (trim d a)) sᶜ := by
  have hh := h.scheme.width_floor (basisVec_pivot 0) (h.scheme.global fun h => h.block_thirteen)
    (s := sᶜ) (by rw [card_compl,Fintype.card_fin];have := h.small;omega)
  rw [trim_eq] at hh
  omega

theorem change_long {M N : Axis → Vec} (hd : ∀ i j, M i ⬝ᵥ N j = if i = j then 1 else 0) :
    Inside d (colChange d N a) b (rowChange d M c) s :=
  ⟨(h.scheme.cycle.change hd).cycle.cycle,h.many,h.bound,h.exterior⟩

theorem change_short {M N : Cell} (hd : ∀ i j, M i ⬝ᵥ N j = if i = j then 1 else 0) :
    Inside d (rowChange d (liftShort M) a) (colChange d (liftShort N) b) c s :=
  ⟨h.scheme.change (liftShort_dual hd),h.many,h.bound,by rw [zero_liftShort];exact h.exterior⟩

theorem short (hw : width (plane (trim d a)) sᶜ ≤ 3) : ShortInside d a b c (basisVec 0) 0 s :=
  ⟨h.scheme,basisVec_pivot _,h.physical,h.many,by rw [trim_eq];exact le_antisymm hw h.lower⟩

end Inside

theorem rank_iff_normal_inside :
    Tensor.rank (matmulTensor 3) ≤ 22 ↔
      ∃ d a b c s, Inside d a b c s ∧ width (plane (trim d a)) sᶜ = 3 := by
  constructor
  · intro hr
    have H : ∃ d a b c u p s, ShortInside d a b c u p s ∧
        Globally (fun a => PhysicalBound a s.card) := by
      by_cases ht : HasTen
      · obtain ⟨d,a,b,c,u,p,T,s,h,he,_⟩ := ht
        refine ⟨_,_,_,_,_,_,_,⟨h.scheme,h.pivot,rfl,by rw [he];decide,?_⟩,by
          rw [he];exact fun h => h.physical_ten⟩
        have hc := (ruling_exterior d u b).cost (h.scheme.slice h.pivot) (h.scheme.pivot h.pivot)
        rw [card_compl,Fintype.card_fin,he] at hc
        have := h.scheme.width_floor h.pivot (h.scheme.global h.bound)
          (s := (silent b (rulingSpace d u))ᶜ) (by rw [card_compl,Fintype.card_fin,he];decide)
        omega
      obtain ⟨d,a,b,c,u,p,v,h⟩ := rank_iff_inside.mp hr
      have hh := h.scheme.cycle.cycle.global (no_ten ht) _
        (show Ruling (rulingSpace d u) from ⟨_,_,fun he => one_ne_zero (h.pivot.symm.trans (congrFun he _)),rfl⟩)
      have hs : v.card = 9 := le_antisymm (by rw [h.physical];exact hh) h.many
      exact ⟨_,_,_,_,_,_,_,h,by rw [hs];exact no_ten ht⟩
    obtain ⟨d,a,b,c,u,p,s,h,hb⟩ := H
    exact ⟨_,_,_,_,s,⟨h.scheme.change (dual_base h.pivot),h.many,hb,by
      rw [zero_base,h.physical];exact ruling_exterior _ _ _⟩,by rw [trim_base];exact h.width_eq⟩
  rintro ⟨_,_,_,_,_,h,hw⟩
  exact rank_iff_inside.mpr ⟨_,_,_,_,_,_,_,h.short hw.le⟩

def innerSquare (d : Bool) (a : Labels) (i : Site) : Cell :=
  fun r j => coord d a r.succ j.succ i

def dualCell (M N : Cell) := ∀ i j, M i ⬝ᵥ N j = if i = j then 1 else 0

noncomputable def actCell (M N X : Cell) : Cell :=
  fun r j => ∑ t, N j t * ∑ u, M r u * X u t

def unitCell : Cell := ![dir 0,dir 1]

theorem dualCell.symm {M N} (h : dualCell M N) : dualCell N M := by
  intro i j
  rw [dotProduct_comm,h];simp [eq_comm]

theorem normalized_cell {X : Cell} (hx : X ≠ 0) :
    ∃ M N M' N', dualCell M M' ∧ dualCell N' N ∧
      (actCell M N X = unitCell ∨ actCell M N X = tile 1 1) := by
  rcases classify_cell hx with hu|⟨i,j,rfl⟩
  · have hk := in_invertibles.mp hu
    have hn : X 0 ≠ 0 ∧ X 1 ≠ 0 ∧ X 0 ≠ X 1 := by
      unfold kind at hk;split_ifs at hk; simp_all
    let N := dualTwo (X 0) (X 1)
    have hd : dualCell N X := by
      have he : (![X 0,X 1] : Cell) = X := by funext i;fin_cases i <;> rfl
      intro i j
      simpa only [he] using dual_rule hn.1 hn.2.1 hn.2.2 i j
    refine ⟨unitCell,N,unitCell,X,by unfold dualCell;decide,hd.symm,.inl ?_⟩
    funext r j
    have he (t) : ∑ u, unitCell r u * X u t = X r t := by
      fin_cases r <;> simp [unitCell,dir]
    simp only [actCell,he]
    rw [← dotProduct,hd]
    fin_cases r <;> fin_cases j <;> decide
  let m := fun i => dualTwo (dir (i+1)) (dir i)
  let n := fun i => ![dir (i+1),dir i]
  have hd (i : Axis) : dualCell (m i) (n i) :=
    dual_rule (dir_ne _) (dir_ne _) ((by decide : ∀ i, dir (i+1) ≠ dir i) i)
  refine ⟨_,_,_,_,hd i,(hd j).symm,.inr ?_⟩
  have he (i : Axis) (r) : m i r ⬝ᵥ dir i = dir 1 r := by
    refine ((hd i) r 1).trans ?_
    fin_cases r <;> decide
  funext r k
  have hl (t) : ∑ u, m i r u * tile i j u t = dir 1 r * dir j t := by
    simp only [tile,← mul_assoc,← sum_mul]
    rw [← dotProduct,he]
  simp only [actCell,hl,mul_left_comm (m j k _),← mul_sum]
  rw [← dotProduct,he]
  rfl

theorem inner_act (d a M N i) :
    innerSquare d (colChange d (liftShort N) (rowChange d (liftShort M) a)) i =
      actCell M N (innerSquare d a i) := by
  funext r j
  simp [innerSquare,colChange,rowChange,liftShort,actCell,Fin.sum_univ_succ (n := 2),mul_add]; rfl

theorem inner_base (d a u p i) :
    innerSquare d (colChange d (firstBasis u p) a) i = cell (grid (trim d a) u p) i := by
  funext r j
  simp [innerSquare,colChange,cell,grid,crossRow,trim,firstBasis,Finset.sum_apply,basisVec,
    Pi.single_apply,add_mul,sum_add_distrib,ite_mul,mul_ite]

theorem dual_base_rev (hp : u p = 1) (i j) :
    secondBasis u p i ⬝ᵥ firstBasis u p j = if i = j then 1 else 0 := by
  rw [dotProduct_comm,dual_base hp];simp [eq_comm]

/-- The two-by-two part of every exterior label is zero or the fixed matrix `X`. -/
structure Patch (d : Bool) (a b c : Labels) (s : Positions) (X : Cell) : Prop
    extends Inside d a b c s where
  shape : ∀ i ∉ s, innerSquare d a i = 0 ∨ innerSquare d a i = X

theorem Inside.square_case (h : Inside d a b c s) (hw : width (plane (trim d a)) sᶜ = 3)
    (hn : width (rows (table d c)) s < 9) :
    ∃ a b c, Patch d a b c s unitCell ∨ Patch d a b c s (tile 1 1) := by
  obtain ⟨l,r,hr,h1⟩ := h.scheme.priced_zero.slice.grid_width hn
  obtain ⟨X,hx,he⟩ := grid_one (g := grid (trim d a) l r) (s := sᶜ) (by omega)
  obtain ⟨M,N,M',N',hM,hN,hx'⟩ := normalized_cell hx
  have H := ((h.change_long (dual_base_rev hr)).change_short hM).change_long (liftShort_dual hN)
  let a' := colChange d (liftShort N) (rowChange d (liftShort M)
    (colChange d (firstBasis l r) a))
  have hs (i) (hi : i ∉ s) : innerSquare d a' i = 0 ∨ innerSquare d a' i = actCell M N X := by
    unfold a'
    rw [inner_act,inner_base]
    rcases he i (mem_compl.mpr hi) with hh|hh
    · left;rw [hh];funext t j;simp [actCell]
    exact .inr (congrArg (actCell M N) hh)
  have ht : Patch d a' _ _ s (actCell M N X) := ⟨H,hs⟩
  rcases hx' with ht'|ht'
  · rw [ht'] at ht;exact ⟨_,_,_,.inl ht⟩
  rw [ht'] at ht;exact ⟨_,_,_,.inr ht⟩

theorem grid_inner (d a i) : cell (grid (trim d a) (basisVec 0) 0) i = innerSquare d a i := by
  funext r j
  simp [cell,grid,crossRow,innerSquare,trim]

def litJet (i j : Axis) (X : Cell) : Prop :=
  pairCell (strike i j) X ≠ 0 ∨ pairCell (tangentAt i j) X ≠ 0

def jetSet (d : Bool) (a : Labels) (i j : Axis) : Positions :=
  univ.filter (fun k => pairCell (strike i j) (innerSquare d a k) ≠ 0 ∨
    pairCell (tangentAt i j) (innerSquare d a k) ≠ 0)

@[simp] theorem mem_jetSet {i j : Axis} {k} : k ∈ jetSet d a i j ↔ litJet i j (innerSquare d a k) :=
  mem_filter.trans (and_iff_right (mem_univ _))
variable {X : Cell} {i j : Axis}

theorem Patch.jet_sub (h : Patch d a b c s X) (hx : ¬ litJet i j X) : jetSet d a i j ⊆ s := by
  intro k hk
  by_contra ht
  rw [mem_jetSet] at hk
  rcases h.shape k ht with he|he
  · simp [he,litJet,pairCell] at hk
  exact hx (he ▸ hk)

theorem Oriented.jet_width (h : Oriented d a b c) (i j) :
    9 + width (rows (coord d c 0)) (jetSet d a i j) ≤ (jetSet d a i j).card := by
  have P := h.priced_zero.slice
  let g := grid (trim d a) (basisVec 0) 0
  have hg (k) : k ∈ jetSet d a i j ↔ test g (strike i j) k ≠ 0 ∨ test g (tangentAt i j) k ≠ 0 := by
    rw [mem_jetSet,test_apply,test_apply,show g = _ from rfl,grid_inner]; rfl
  have hh := (P.grid_all (basisVec 0) 0).jet (jet_at i j) (s := jetSet d a i j)
    (fun k hk => not_not.mp fun ht => hk ((hg k).mpr (.inr ht)))
    (fun k hk => not_not.mp fun ht => hk ((hg k).mpr (.inl ht))) (fun k => (hg k).mp)
  have he := P.base_all (basisVec_pivot 0)
  rw [show column (table d c) (basisVec 0) = coord d c 0 from
    (funext (column_lost d c (basisVec 0))).trans (row_lost d c 0).symm] at he
  exact (Nat.add_le_add_left (Submodule.finrank_mono (Submodule.map_mono he)) 9).trans
    ((Nat.le_add_right _ _).trans hh)

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}
variable {X : Cell} {i j : Axis}

namespace Patch

variable (h : Patch d a b c s X)
include h

theorem jet_exact (hx : ¬litJet i j X) (hc : s.card = 9) : jetSet d a i j = s := by
  have hh := h.scheme.jet_width i j
  exact eq_of_subset_of_card_le (h.jet_sub hx) (by omega)

theorem jet_live (hx : ¬litJet i j X) (hc : s.card = 9) {k} (hk : k ∈ s) :
    litJet i j (innerSquare d a k) :=
  mem_jetSet.mp (by rw [h.jet_exact hx hc];exact hk)

theorem jet_rank (hx : ¬litJet i j X) :
    9 + width (rows (coord d c 0)) s = s.card := by
  have hh := h.scheme.jet_width i j
  have hh' := h.jet_sub hx
  have hw := width_le_card (shorten (rows (coord d c 0)) (jetSet d a i j)) (s \ jetSet d a i j)
  rw [card_sdiff_of_subset hh'] at hw
  apply le_antisymm
  · rw [width_gain _ hh']
    have := card_le_card hh'
    omega
  by_contra! hlt
  have := h.small
  have hz : width (rows (coord d c 0)) s = 0 := by omega
  rw [row_lost] at hz
  have := h.scheme.coincident_sub (basisVec_pivot 0) (basisVec_ne 0) h.many h.physical.le
    (lost_zero_width.mp hz)
  omega

end Patch

abbrev localRow (d a s) (r) := onSet (coord d a r) s
abbrev localCol (d a s) (j) := onSet (fun r => coord d a r j) s
abbrev localBit (d a s) (r j) := restrict F₂ s (coord d a r j)
abbrev localSide (d b s) := fun r : Fin 2 => localCol d b s r.succ
abbrev cornerX (d a s) := localBit d a s 1 1
abbrev cornerY (d a s) := localBit d a s 1 2
abbrev cornerZ (d a s) := localBit d a s 2 1

theorem Oriented.local_read (h : Oriented d a b c) {r j} (hoff : SupportedOn s (coord d a r j))
    (t u v k : Axis) :
    (localBit d a s r j * localCol d b s t u) ⬝ᵥ localRow d c s v k =
      if r = t ∧ j = v ∧ u = k then 1 else 0 := by
  rw [localBit,localCol,localRow,onSet,onSet,Function.comp_apply,Function.comp_apply,restricted_triple hoff]
  simpa only [Prod.mk.injEq,table] using h r t j u (v,k)

namespace Patch

variable (h : Patch d a b c s (tile 1 1))
include h

theorem corner_off {r j : Axis} (hr : r ≠ 0) (hj : j ≠ 0) (he : r = 1 ∨ j = 1) :
    SupportedOn s (coord d a r j) := by
  obtain ⟨r,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hr
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
  intro i hi
  change innerSquare d a i r j = 0
  rcases h.shape i hi with hh|hh
  · rw [hh];rfl
  rw [hh]
  fin_cases r <;> fin_cases j <;> first | decide | exact absurd he (by decide)

theorem angle : Angle (cornerX d a s) (cornerY d a s) (cornerZ d a s)
    (localSide d b s) (localRow d c s 1) (localRow d c s 2) (rows (localRow d c s 0)) := by
  have hx := h.scheme.local_read (h.corner_off (r := 1) (j := 1) (by decide) (by decide) (.inl rfl))
  have hy := h.scheme.local_read (h.corner_off (r := 1) (j := 2) (by decide) (by decide) (.inl rfl))
  have hz := h.scheme.local_read (h.corner_off (r := 2) (j := 1) (by decide) (by decide) (.inr rfl))
  constructor
  · rw [Fintype.card_coe,localRow,rows_onSet]
    exact (h.jet_rank (by unfold litJet;decide : ¬ litJet 1 1 (tile 1 1))).symm
  · intro r j k;fin_cases r <;> simp [cornerX,localSide,hx]
  · intro r j k;fin_cases r <;> simp [cornerZ,localSide,hz]
  · intro r j k;fin_cases r <;> simp [cornerY,localSide,hy]
  · intro r j k;simp [cornerX,localSide,hx]
  · intro r j k;simp [cornerZ,localSide,hz]
  · intro r j k;simp [cornerY,localSide,hy]
  intro v hv r j
  refine ⟨dot_zero_rows ?_ hv,dot_zero_rows ?_ hv,dot_zero_rows ?_ hv⟩
  all_goals intro k
  · simp [cornerX,localSide,hx]
  · simp [cornerY,localSide,hy]
  simp [cornerZ,localSide,hz]

end Patch

theorem mirror_coord (d a i j) : coord (!d) a i j = coord d a j i := by cases d <;> rfl

theorem Oriented.first_two (h : Oriented d a b c) :
    8 ≤ (support (coord d a 1 1) ∪ support (coord d a 1 2)).card := by
  have hh := h.priced_zero.pencil (Pi.single 0 1) (by decide)
    (Pi.single 1 1) (Pi.single 2 1) (by decide) (by decide) (by decide)
  rw [Fork.single_shade,Fork.single_shade] at hh
  exact hh

theorem restrict_arc {x y : Word} (hx : SupportedOn s x) (hy : SupportedOn s y) :
    (arc (restrict F₂ s x) (restrict F₂ s y)).card = (support x ∪ support y).card := by
  rw [← card_image_of_injective _ Subtype.val_injective]
  congr 1
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (show j.val ∈ support x ∪ support y from by
      simpa only [arc,mem_union,mem_support,Code.restrict,LinearMap.coe_mk,AddHom.coe_mk] using hj)
  intro hi
  have hs : i ∈ s := not_not.mp fun ht => (mem_union.mp hi).elim
    (fun h => mem_support.mp h (hx i ht)) (fun h => mem_support.mp h (hy i ht))
  refine mem_image.mpr ⟨⟨i,hs⟩,?_,rfl⟩
  simpa only [arc,mem_union,mem_support,Code.restrict,LinearMap.coe_mk,AddHom.coe_mk] using hi

namespace Patch

variable (h : Patch d a b c s (tile 1 1))
include h

theorem ruling_arcs :
    8 ≤ (arc (cornerX d a s) (cornerY d a s)).card ∧
    8 ≤ (arc (cornerX d a s) (cornerZ d a s)).card := by
  have hx := h.corner_off (r := 1) (j := 1) (by decide) (by decide) (.inl rfl)
  have hy := h.corner_off (r := 1) (j := 2) (by decide) (by decide) (.inl rfl)
  have hz := h.corner_off (r := 2) (j := 1) (by decide) (by decide) (.inr rfl)
  have hh := h.scheme.mirror.first_two
  rw [mirror_coord,mirror_coord] at hh
  exact ⟨h.scheme.first_two.trans (restrict_arc hx hy).ge,hh.trans (restrict_arc hx hz).ge⟩

theorem triangular_ten : s.card = 10 := by
  by_contra hh
  have hc := h.size.resolve_right hh
  let x := cornerX d a s
  let y := cornerY d a s
  let z := cornerZ d a s
  have he : (support x)ᶜ ⊆ (arc x y)ᶜ ∪ (arc x z)ᶜ := by
    intro k hk
    by_contra ht
    have hu := h.jet_live (by unfold litJet;decide : ¬ litJet 1 1 (tile 1 1)) hc k.property
    have hv : ∀ X : Cell, litJet 1 1 X → X 0 0 = 0 → X 0 1 = 0 ∨ X 1 0 = 0 := by
      unfold litJet;decide
    simp only [mem_union,mem_compl,not_or,arc,mem_support,not_not] at hk ht
    have hh : y k = 0 ∨ z k = 0 := hv _ hu hk
    tauto
  have hw := (card_le_card he).trans (card_union_le _ _)
  rw [card_compl,card_compl,card_compl,Fintype.card_coe,hc] at hw
  have hl : 3 ≤ (support x)ᶜ.card := h.angle.three_off
  rw [card_compl,Fintype.card_coe,hc] at hl
  obtain ⟨ha,hb⟩ := h.ruling_arcs
  unfold x y z at *
  omega

end Patch

end Lemmata.MatmulRank23.Binary
