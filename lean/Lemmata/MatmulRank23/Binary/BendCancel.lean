module

public import Lemmata.MatmulRank23.Binary.SpikeSplit

@[expose] public section

/-!
# Splitting the first support into two parts

Normalize the first input column at the distinguished position. An output relation vanishing
there is determined by its values on either part of the split.
-/

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D R : Code F₂ I} {n : Axis × Axis → I → F₂} {b : PlaneRows F₂ I}
    {s : Finset I} {w : I → F₂} {x : Vec}
variable {i j k : Axis} {v u : I → F₂}
variable {y : Vec}

abbrev blind (n : Axis × Axis → I → F₂) (w : I → F₂) (r : Axis) :=
  perp (rows (vectorAt (onSet (rowOut n r) (support w))))

omit [DecidableEq I] in
theorem mem_blind (x : Vec) (r : Axis) : x ∈ blind n w r ↔
    ∀ i ∈ support w, rectangle n (basisVec r) x i = 0 := by
  constructor
  · intro hx i hi
    rw [rect_basis]
    simpa [dotProduct,mul_comm,vectorAt,onSet,rowOut] using!
      mem_perp.mp hx _ (row_mem (vectorAt (onSet (rowOut n r) (support w))) ⟨i,hi⟩)
  intro hx v hv
  change v ⬝ᵥ x = 0
  rw [dotProduct_comm]
  apply dot_zero_rows _ hv
  intro i
  rw [dotProduct_comm]
  simpa [rect_basis,dotProduct,mul_comm,vectorAt,rowOut,onSet] using! hx _ i.property

omit [DecidableEq I] in
theorem blind_dim (n : Axis × Axis → I → F₂) (w : I → F₂) (r : Axis) :
    finrank F₂ (blind n w r) + width (rows (rowOut n r)) (support w) = 3 := by
  let m := onSet (rowOut n r) (support w)
  have he : finrank F₂ (rows (vectorAt m)) = finrank F₂ (rows m) := by
    let A : Matrix Axis (support w) F₂ := Matrix.of m
    change finrank F₂ (rows A.col) = finrank F₂ (rows A.row)
    rw [rows,rows,← Matrix.rank_eq_finrank_span_cols,← Matrix.rank_eq_finrank_span_row]
  have hh := perp_dim (rows (vectorAt m))
  rw [he,Fintype.card_fin] at hh
  rw [width,← rows_onSet]
  exact hh

omit [DecidableEq I] in
theorem scan_blind (hx : x ∈ blind n w i) (v) : scan n (w * v) x i = 0 := by
  apply sum_eq_zero
  intro k _
  by_cases hk : w k = 0
  · simp [hk]
  simp [(mem_blind _ _).mp hx _ (mem_support.mpr hk)]

omit [DecidableEq I] in
theorem blind_hit (hc : width (rows n) (support w) ≤ 2) (i) :
    ∃ x ∈ blind n w i, x ≠ 0 := by
  by_contra! hh
  have he : blind n w i = ⊥ := eq_bot_iff.mpr (fun x hx => hh x hx)
  have := blind_dim n w i
  rw [he,finrank_bot] at this
  have ht : width (rows (rowOut n i)) (support w) ≤ width (rows n) (support w) :=
    Submodule.finrank_mono (Submodule.map_mono (rowOut_le n i))
  omega

omit [DecidableEq I] in
theorem scan_full (hc : width (rows n) (support w) ≤ 2)
    (hx : ∀ y ∈ blind n w i, y = 0 ∨ y = x)
    (hz : ∀ y, scan n (w * v) y i = 0) (t : Vec) : scan n (w * v) t = 0 := by
  have hl : blind n w i ≤ Submodule.span F₂ {x} := by
    intro y hy
    rcases hx y hy with rfl|rfl
    · exact Submodule.zero_mem _
    exact Submodule.subset_span (by simp)
  have ht : finrank F₂ (blind n w i) ≤ 1 :=
    (Submodule.finrank_mono hl).trans (by
      by_cases hn : x = 0
      · rw [hn,Submodule.span_zero_singleton,finrank_bot]; decide
      rw [finrank_span_singleton hn])
  have he : puncture (rows (rowOut n i)) (support w) = puncture (rows n) (support w) := by
    apply Submodule.eq_of_le_of_finrank_le (Submodule.map_mono (rowOut_le _ _))
    have := blind_dim n w i
    unfold width puncture at *
    omega
  have hp (f) : (w * v) ⬝ᵥ f = restrict F₂ (support w) v ⬝ᵥ restrict F₂ (support w) f := by
    rw [restricted_dot]
    unfold dotProduct
    rw [← sum_subset (subset_univ (support w)) (by intro j _ hj;simp [show w j = 0 by simpa using hj])]
    apply sum_congr rfl
    intro j hj
    simp [(bits _).resolve_left (mem_support.mp hj)]
  funext k
  rw [scan,hp]
  apply dot_zero_rows (m := onSet (rowOut n i) (support w))
  · intro j
    have hh := hz (basisVec j)
    rw [scan_basis,hp] at hh
    exact hh
  rw [rows_onSet,he]
  exact ⟨_,rectangle_mem _ _,rfl⟩

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}
variable {i j : ↥s} {X Y : Label} {x y : Vec}
variable {v : ↥s}
variable {w : ↥s → F₂}

/-- Triangular case with the first input vector normalized to zero at the isolated position. -/
structure Bend (d : Bool) (a b c : Labels) (s : Positions) (v : ↥s) : Prop
    extends Patch d a b c s (tile 1 1) where
  edge : v ∈ edgeV d a s
  base : firstAt d b v = 0

def twistA : Cell := ![![1,0],![1,1]]
def twistB : Cell := ![![1,1],![0,1]]

@[simp] theorem twist_first (d a j) : coord d (rowChange d (liftShort twistA) a) 1 j = coord d a 1 j := by
  simp [rowChange,liftShort,twistA,Fin.sum_univ_three]

@[simp] theorem twist_second (d a j) :
    coord d (rowChange d (liftShort twistA) a) 2 j = coord d a 1 j + coord d a 2 j := by
  have he : liftShort twistA 2 = ![0,1,1] := by decide
  simp [rowChange,he,Fin.sum_univ_three]

theorem twist_inner (d a i) :
    innerSquare d (rowChange d (liftShort twistA) a) i =
      actCell twistA unitCell (innerSquare d a i) := by
  funext r j
  fin_cases r <;> fin_cases j <;>
    simp [innerSquare] <;> simp [innerSquare,actCell,twistA,unitCell,dir,Fin.sum_univ_succ]

namespace Patch

variable (h : Patch d a b c s (tile 1 1))
include h

theorem normalize : ∃ a b v, Bend d a b c s v := by
  obtain ⟨i,hi⟩ := h.has_edge
  obtain ⟨hx,hy,hz⟩ := h.edge_bits hi
  have he := h.split_side hi (i := i) (mem_union_right _ (mem_support.mpr (by simp [hz])))
  rw [hz,CharTwo.add_self_eq_zero,zero_smul,add_zero] at he
  rcases bits (ridge d b c i i) with ht|ht
  · exact ⟨_,_,_,h,hi,by rw [he,ht,zero_smul]⟩
  rw [ht,one_smul] at he
  let a' := rowChange d (liftShort twistA) a
  let b' := colChange d (liftShort twistB) b
  refine ⟨a',b',i,⟨h.change_short (M := twistA) (N := twistB) (by decide),?_⟩,?_,?_⟩
  · intro j hj
    unfold a'
    rw [twist_inner]
    rcases h.shape j hj with hu|hu <;> rw [hu] <;> decide
  · have hx' : cornerX d a' s = cornerX d a s := by simp [a',cornerX,localBit]
    have hy' : cornerY d a' s = cornerY d a s := by simp [a',cornerY,localBit]
    simpa [edgeV,hx',hy'] using hi
  funext k
  change coord d b' k 1 i.val = 0
  have hh : coord d b k 1 i.val = coord d b k 2 i.val := congrFun he k
  simp [b',colChange,liftShort,twistB,Fin.sum_univ_three,hh,CharTwo.add_self_eq_zero]

end Patch

abbrev panel (d : Bool) (a : Labels) (s : Positions) (e : F₂) :=
  (support (cornerX d a s)).filter (fun i => cornerZ d a s i = e)
abbrev localN (d c s) := onSet (table d c) s

/-- Linear relations among the output matrices on the inside positions. -/
abbrev cold (d c s) := perp (rows (localN d c s))

@[simp] theorem mem_panel {e} : i ∈ panel d a s e ↔ cornerX d a s i = 1 ∧ cornerZ d a s i = e := by
  simp only [panel,mem_filter,mem_support]
  exact and_congr_left' ⟨fun hn => (bits _).resolve_left hn,fun he => he.symm ▸ one_ne_zero⟩

namespace Bend

variable (h : Bend d a b c s v)
include h

theorem arm : spire d c s v ⬝ᵥ secondAt d b v = 1 := by
  simpa [secondAt] using h.spire_dual h.edge v

theorem on_panel {e} (hi : i ∈ panel d a s e) : spire d c s v ⬝ᵥ secondAt d b i = 0 := by
  have hn : i ≠ v := by
    rintro rfl
    exact one_ne_zero ((mem_panel.mp hi).1.symm.trans (h.edge_bits h.edge).1)
  simpa [secondAt,hn] using h.spire_dual h.edge i

theorem left (hi : i ∈ panel d a s 0) :
    firstAt d b i = ridge d b c v i • secondAt d b v + secondAt d b i := by
  rw [h.split_side h.edge (mem_union_left _ (mem_support.mpr (by simp [(mem_panel.mp hi).1]))),
    (mem_panel.mp hi).2,add_zero,one_smul]

omit h in
theorem cold_at (hw : w ∈ cold d c s) (r k) : localRow d c s r k ⬝ᵥ w = 0 :=
  mem_perp.mp hw _ (row_mem (localN d c s) (r,k))

omit h in
theorem cold_mem (hw : w ∈ cold d c s) :
    w ∈ leftover (localRow d c s 2) (rows (localRow d c s 0)) := by
  apply Angle.in_leftover
  · intro j;rw [dotProduct_comm];exact cold_at hw _ _
  intro t ht
  exact dot_zero_rows (by intro j;rw [dotProduct_comm];exact cold_at hw _ _) ht

theorem on_u (hi : i ∈ edgeU d a s) : secondAt d b i = 0 := by
  simp only [edgeU,mem_compl,arc,mem_union,mem_support,not_or,not_not] at hi
  funext k
  have he := ((h.off_x i hi.1).resolve_left (by simp [hi])).1
  simpa [hi,he] using h.angle.recover (h.angle.on_edge k) i

theorem cases_at (i : ↥s) :
    i ∈ edgeU d a s ∨ i = v ∨ i ∈ panel d a s 0 ∨ i ∈ panel d a s 1 := by
  rcases bits (cornerX d a s i) with hx|hx
  · rcases h.off_x i hx with hi|hi
    · exact .inr (.inl (h.edge_unique (by simp [edgeV,arc,hx,hi]) h.edge))
    exact .inl (by simp [edgeU,arc,hx,hi])
  simp [hx,bits (cornerZ d a s i)]

theorem off_u (hw : w ∈ cold d c s) (hi : i ∈ edgeU d a s) : w i = 0 := by
  simp only [edgeU,mem_compl,arc,mem_union,mem_support,not_or,not_not] at hi
  simpa [hi] using h.angle.recover (cold_mem hw) i

theorem to_second (hw : w ∈ cold d c s) (hv : w v = 0) :
    ∀ i, w i = (fun j => (cornerZ d a s * localRow d c s 1 j) ⬝ᵥ w) ⬝ᵥ secondAt d b i := by
  have hx (j) : (cornerX d a s * localRow d c s 1 j) ⬝ᵥ w = 0 := by
    rw [← cold_at hw 1 j]
    apply sum_congr rfl
    intro k _
    rcases h.cases_at k with hk|rfl|hk|hk
    · simp [h.off_u hw hk]
    · simp [hv]
    · simp [(mem_panel.mp hk).1]
    simp [(mem_panel.mp hk).1]
  intro i
  by_cases hi : i ∈ edgeU d a s
  · rw [h.off_u hw hi,h.on_u hi,dotProduct_zero]
  have hi' : ¬ (cornerX d a s i = 0 ∧ cornerZ d a s i = 0) := by
    rintro ⟨ha,hb⟩;exact hi (by simp [edgeU,arc,ha,hb])
  change w i = ∑ j, (cornerZ d a s * localRow d c s 1 j) ⬝ᵥ w * localSide d b s 1 j i
  simpa only [ite_eq_right hi',hx,zero_mul,sum_const_zero,zero_add] using h.angle.recover (cold_mem hw) i

theorem halves (hw : w ∈ cold d c s) (hv : w v = 0) {e : F₂}
    (hz : ∀ i ∈ panel d a s e, w i = 0) : w = 0 := by
  have he (j) : (cornerZ d a s * localRow d c s 1 j) ⬝ᵥ w = (1+e) * (localRow d c s 1 j ⬝ᵥ w) := by
    rw [dotProduct,dotProduct,Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    rcases h.cases_at k with hk|rfl|hk|hk
    · simp [h.off_u hw hk]
    · simp [hv]
    all_goals rcases bits e with rfl|rfl <;> first | simp [(mem_panel.mp hk).2,CharTwo.add_self_eq_zero]; done |
      simp [hz _ hk]
  funext i
  rw [h.to_second hw hv]
  simp [he,cold_at hw]

theorem right (hi : i ∈ panel d a s 1) : firstAt d b i = 0 := by
  funext j
  let w := cornerZ d a s * localSide d b s 0 j
  have hw : w ∈ cold d c s := by
    rw [mem_perp]
    intro x hx
    rw [dotProduct_comm]
    apply dot_zero_rows _ hx
    rintro ⟨r,k⟩
    change w ⬝ᵥ localRow d c s r k = 0
    fin_cases r
    · exact (h.angle.quiet _ (row_mem _ k) 0 j).2.2
    · exact h.angle.readZ 0 j k
    exact h.angle.passZ 0 j k
  have hv : w v = 0 := mul_eq_zero_of_right _ (congrFun h.base j)
  have hz := h.halves hw hv (e := 0) fun t ht => mul_eq_zero_of_left (mem_panel.mp ht).2 _
  simpa only [w, firstAt, vectorAt, Pi.zero_apply, Pi.mul_apply, (mem_panel.mp hi).2, one_mul] using congrFun hz i

end Bend

theorem dual_supported {I A : Type} [Fintype I] [Fintype A] [DecidableEq A] {f g : A → I → F₂}
    (hd : ∀ i j, f i ⬝ᵥ g j = if i = j then 1 else 0)
    {t : Finset I} (ht : ∀ i, SupportedOn t (f i)) :
    Fintype.card A = width (rows g) t := by
  have he (i j) : onSet f t i ⬝ᵥ onSet g t j = if i = j then 1 else 0 := by
    rw [onSet,onSet,Function.comp_apply,Function.comp_apply,restricted_dot,← hd]
    apply sum_subset (subset_univ _)
    intro k _ hk
    simp [ht i k hk]
  rw [width,← rows_onSet,dual_dim he]

abbrev lineRows (d : Bool) (c : Labels) (s : Positions) : ShortIndex → ↥(s : Positions) → F₂ :=
  fun p => localRow d c s p.1.succ p.2

namespace Bend

variable (h : Bend d a b c s v)
include h

theorem right_width :
    width (rows (localRow d c s 1)) (insert v (panel d a s 1)) = 3 := by
  have hd (j k) : (cornerZ d a s * localSide d b s 1 j) ⬝ᵥ localRow d c s 1 k =
      if j = k then 1 else 0 := by simp [h.angle.readZ]
  refine (dual_supported hd ?_).symm.trans (Fintype.card_fin _)
  intro j i hi
  rcases h.cases_at i with hu|rfl|hk|hk
  · have hh : localSide d b s 1 j i = 0 := congrFun (h.on_u hu) j
    simp [hh]
  · simp at hi
  · simp [(mem_panel.mp hk).2]
  exact absurd (mem_insert_of_mem hk) hi

theorem left_width :
    width (rows (lineRows d c s)) (insert v (panel d a s 1))ᶜ = 6 := by
  let f (p : ShortIndex) := stripRows (cornerX d a s) (cornerY d a s) p.1 * localSide d b s 0 p.2
  have hd (p t) : f p ⬝ᵥ lineRows d c s t = if p = t then 1 else 0 := by
    obtain ⟨r,j⟩ := p
    obtain ⟨l,k⟩ := t
    fin_cases r <;> fin_cases l
    · simpa using! h.angle.readX 0 j k
    · simpa using! h.angle.passX 0 j k
    · simpa using! h.angle.passY 0 j k
    simpa using! h.angle.readY 0 j k
  refine (dual_supported hd ?_).symm.trans (by decide)
  intro t i hi
  have ht : firstAt d b i = 0 := (mem_insert.mp (notMem_compl.mp hi)).elim
    (fun e => e.symm ▸ h.base) h.right
  exact mul_eq_zero_of_right _ (congrFun ht _)

theorem panel_width : 2 ≤ (panel d a s 1).card ∧ (panel d a s 1).card ≤ 3 := by
  have hn : v ∉ panel d a s 1 := by simp [(h.edge_bits h.edge).1]
  have hl := width_le_card (rows (lineRows d c s)) (insert v (panel d a s 1))ᶜ
  have hr := width_le_card (rows (localRow d c s 1)) (insert v (panel d a s 1))
  rw [h.left_width,card_compl,Fintype.card_coe,h.triangular_ten,card_insert_of_notMem hn] at hl
  rw [h.right_width,card_insert_of_notMem hn] at hr
  omega

end Bend

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}
variable {i j : ↥s} {X Y : Label} {x y : Vec}
variable {v : ↥s}
variable {f : Vec} {g : ↥s → F₂}
variable {e : F₂} {z : Vec}

/-- The distinguished output row has rank one on the inside, with common word `g`. -/
structure Face (d : Bool) (a b c : Labels) (s : Positions) (v : ↥s) (f : Vec) (g : ↥s → F₂) : Prop
    extends Bend d a b c s v where
  live : f ≠ 0
  mark : g ≠ 0
  last : ∀ j, localRow d c s 0 j = f j • g

theorem Bend.face (h : Bend d a b c s v) : ∃ f g, Face d a b c s v f g := by
  let l := localRow d c s 0
  have hd : finrank F₂ (rows l) = 1 := by
    have hh := h.jet_rank (i := 1) (j := 1) (by unfold litJet;decide)
    rw [h.triangular_ten,width,← rows_onSet] at hh
    exact Nat.add_left_cancel hh
  have hl : ∃ j, l j ≠ 0 := by
    by_contra! hh
    have he : rows l = ⊥ := by simp [rows,show l = 0 from funext hh]
    rw [he,finrank_bot] at hd
    contradiction
  obtain ⟨j,hj⟩ := hl
  refine ⟨fun i => if l i = 0 then 0 else 1,l j,h,fun he => ?_,hj,?_⟩
  · simpa [hj] using congrFun he j
  intro i
  by_cases hi : l i = 0
  · rw [ite_eq_left hi,zero_smul];exact hi
  rw [ite_eq_right hi,one_smul]
  exact unique_word hd.le (row_mem l i) (row_mem l j) hi hj

/-- Restriction of the test word to the inside positions `s`, complementary to `shadow`. -/
abbrev here (d a s) (X : Label) := restrict F₂ s (shade (trim d a) X)
noncomputable abbrev localProbe (d b s r t) := readRow (localSide d b s r) t
noncomputable abbrev outerProbe (d b s r t) := readRow (outerB d b s r) t
noncomputable abbrev front (d a b s) (X : Label) (r) (t) := here d a s X * localProbe d b s r t
noncomputable abbrev back (d a b s) (X : Label) (r) (t) := shadow d a s X * outerProbe d b s r t
abbrev innerScan (d c s) (w) := scan (localN d c s) w
abbrev outerScan (d c s) (w) := scan (outerN d c s) w

theorem Inside.scan (h : Inside d a b c s) (X : Label) (r) (t x : Vec) :
    outerScan d c s (back d a b s X r t) x =
      (t ⬝ᵥ x) • X r + innerScan d c s (front d a b s X r t) x :=
  h.scheme.priced_zero.slice.scan_pair X r t x s

namespace Face

variable (h : Face d a b c s v f g)
include h

theorem last_scan (w) (x) : innerScan d c s w x 0 = (x ⬝ᵥ f) * (w ⬝ᵥ g) := by
  rw [innerScan,scan_project]
  change x ⬝ᵥ (fun j => w ⬝ᵥ localRow d c s 0 j) = _
  simp only [h.last,dotProduct_smul,smul_eq_mul]
  simp [dotProduct,Finset.sum_mul,mul_assoc]

theorem through (X : Label) (r) (t x : Vec) :
    outerScan d c s (back d a b s X r t) x 0 =
      (t ⬝ᵥ x) * X r 0 + (x ⬝ᵥ f) * (front d a b s X r t ⬝ᵥ g) := by
  rw [h.scan,Pi.add_apply,Pi.smul_apply,smul_eq_mul,h.last_scan]

end Face

def cap (e : F₂) (z : Vec) : Label := ![e • z,z]
@[simp] theorem cap_first (e z) : cap e z 0 = e • z := rfl
@[simp] theorem cap_second (e z) : cap e z 1 = z := rfl

theorem shade_coords (d a X k) :
    shade (trim d a) X k =
      X 0 0 * coord d a 1 0 k + X 0 1 * coord d a 1 1 k + X 0 2 * coord d a 1 2 k +
      (X 1 0 * coord d a 2 0 k + X 1 1 * coord d a 2 1 k + X 1 2 * coord d a 2 2 k) := by
  simp [shade,flat,Fintype.sum_prod_type,Fin.sum_univ_two,Fin.sum_univ_three,trim]

namespace Patch

variable (h : Patch d a b c s (tile 1 1))
include h

theorem shadow_eq (he : X 0 0 = Y 0 0) (hh : sidePair X = sidePair Y) :
    shadow d a s X = shadow d a s Y := by
  funext k
  change shade (trim d a) X k.val = shade (trim d a) Y k.val
  have hv := mem_compl.mp k.property
  have hx := h.corner_off (r := 1) (j := 1) (by decide) (by decide) (.inl rfl) _ hv
  have hy := h.corner_off (r := 1) (j := 2) (by decide) (by decide) (.inl rfl) _ hv
  have hz := h.corner_off (r := 2) (j := 1) (by decide) (by decide) (.inr rfl) _ hv
  simp [shade_coords,hx,hy,hz,he,show X 1 0 = Y 1 0 from congrFun hh 0,
    show X 1 2 = Y 1 2 from congrFun hh 1]

theorem adjust (hv : v ∈ edgeV d a s) (hx : PrivateAt d a b s x X) (ht : X 1 0 = 1) :
    ∃ z, z 0 = 1 ∧ z 2 = X 1 2 ∧ PrivateAt d a b s x (cap (X 0 0) z) ∧
      here d a s (cap (X 0 0) z) v = 0 := by
  obtain ⟨ha,hb,hc⟩ := h.edge_bits hv
  change coord d a 1 1 v.val = 0 at ha
  change coord d a 1 2 v.val = 0 at hb
  change coord d a 2 1 v.val = 1 at hc
  let e := X 0 0
  let t := e * coord d a 1 0 v.val + coord d a 2 0 v.val + X 1 2 * coord d a 2 2 v.val
  let z : Vec := ![1,t,X 1 2]
  refine ⟨z,rfl,rfl,?_,?_⟩
  · have hh : shadow d a s X = shadow d a s (cap e z) := h.shadow_eq (by simp [e,z])
      (by simp [sidePair,z,ht])
    unfold PrivateAt at hx ⊢
    rw [hh] at hx
    exact hx
  change shade (trim d a) (cap e z) v.val = 0
  simp [shade_coords,z,ha,hb,hc,t]
  abel_nf
  simp [two_smul,CharTwo.add_self_eq_zero]

end Patch

structure High (d : Bool) (a b c : Labels) (s : Positions) (v : ↥s) (f : Vec) (g : ↥s → F₂)
    (x : Vec) (e : F₂) (z : Vec) : Prop extends Face d a b c s v f g where
  tip : z 0 = 1
  own : PrivateAt d a b s x (cap e z)
  skip : here d a s (cap e z) v = 0

theorem Face.high (h : Face d a b c s v f g) : ∃ x e z, High d a b c s v f g x e z := by
  have hh : ∃ x X, PrivateAt d a b s x X ∧ X 1 0 = 1 := by
    by_contra! hh
    have hu := h.private_span h.triangular_ten (P := fun X => X 1 0 = 0)
      (fun X he => congrFun (h.side_zero he) 0)
      (by intro X Y hx hy;simp [hx,hy]) (fun x X hx => (bits _).resolve_right (hh x X hx))
        (fun _ _ => 1)
    exact one_ne_zero hu
  obtain ⟨x,X,hx,hz⟩ := hh
  obtain ⟨z,ht,_,hp,hs⟩ := h.adjust h.edge hx hz
  exact ⟨x,_,z,h,ht,hp,hs⟩

abbrev maskAt (d a s) (e : F₂) (z) := here d a s (cap e z)
abbrev blocked (d a c s) (e z) := blind (outerN d c s) (shadow d a s (cap e z)) 0

namespace High

variable (h : High d a b c s v f g x e z)
include h

theorem bright : sidePair (cap e z) ≠ 0 := by
  intro he
  exact one_ne_zero (h.tip.symm.trans (congrFun he 0))

theorem low : width (rows (outerN d c s)) (support (shadow d a s (cap e z))) ≤ 2 := by
  have := (h.twelve h.triangular_ten).cost h.own
  rw [h.side_three h.own h.bright] at this
  omega

theorem seen (r) (t : Vec) (hy : y ∈ blocked d a c s e z) :
    (t ⬝ᵥ y) * cap e z r 0 = (y ⬝ᵥ f) * (front d a b s (cap e z) r t ⬝ᵥ g) := by
  have hh := h.through (cap e z) r t y
  rw [show outerScan d c s (back d a b s (cap e z) r t) y 0 = 0 from scan_blind hy _] at hh
  exact (show ∀ a b : F₂, 0 = a+b → a = b by decide) _ _ hh

theorem focus : ∃ y ∈ blocked d a c s e z, y ≠ 0 ∧ y ⬝ᵥ f = 1 ∧
    (∀ u ∈ blocked d a c s e z, u = 0 ∨ u = y) ∧
    ∀ t, front d a b s (cap e z) 1 t ⬝ᵥ g = t ⬝ᵥ y := by
  obtain ⟨y,hy,hn⟩ := blind_hit h.low 0
  have he (u) (hu : u ∈ blocked d a c s e z) (t) :
      t ⬝ᵥ u = (u ⬝ᵥ f) * (front d a b s (cap e z) 1 t ⬝ᵥ g) := by
    simpa [h.tip] using h.seen 1 t hu
  have ht (u) (hu : u ∈ blocked d a c s e z) (hn : u ≠ 0) : u ⬝ᵥ f = 1 := by
    apply (bits _).resolve_left
    intro hz
    obtain ⟨t,ht⟩ := hit_vector hn
    rw [dotProduct_comm,he _ hu,hz,zero_mul] at ht
    exact zero_ne_one ht
  have hh := ht y hy hn
  refine ⟨y,hy,hn,hh,?_,fun t => by rw [he y hy,hh,one_mul]⟩
  intro u hu
  apply or_iff_not_imp_left.mpr
  intro hn'
  funext k
  have hu' := he u hu (basisVec k)
  rw [ht u hu (by assumption),one_mul,← one_mul (front _ _ _ _ _ _ _ ⬝ᵥ g),← hh,← he y hy] at hu'
  simpa [basisVec] using hu'

end High

@[simp] theorem probe_first (d b s t) (i : ↥(s : Positions)) :
    localProbe d b s 0 t i = t ⬝ᵥ firstAt d b i := by
  simp [localProbe,readRow,Finset.sum_apply,dotProduct,firstAt,vectorAt]

@[simp] theorem probe_second (d b s t) (i : ↥(s : Positions)) :
    localProbe d b s 1 t i = t ⬝ᵥ secondAt d b i := by
  simp [localProbe,readRow,Finset.sum_apply,dotProduct,secondAt,vectorAt]

theorem cold_of_scan {w} (hz : ∀ t, innerScan d c s w t = 0) : w ∈ cold d c s := by
  rw [cold,mem_perp]
  intro y hy
  rw [dotProduct_comm]
  apply dot_zero_rows _ hy
  rintro ⟨i,j⟩
  unfold innerScan at hz
  rw [← scan_basis,hz];rfl

noncomputable abbrev skew (d a b s e z t) := front d a b s (cap e z) 0 t + e • front d a b s (cap e z) 1 t

theorem skew_at (d a b s e z t) (i : ↥(s : Positions)) :
    skew d a b s e z t i = maskAt d a s e z i * (t ⬝ᵥ (firstAt d b i + e • secondAt d b i)) := by
  simp [skew,front,maskAt,dotProduct_add,dotProduct_smul,mul_add,mul_left_comm]

namespace High

variable (h : High d a b c s v f g x e z)
include h

theorem tandem (t u : Vec) :
    outerScan d c s (back d a b s (cap e z) 0 t + e • back d a b s (cap e z) 1 t) u =
      innerScan d c s (skew d a b s e z t) u := by
  have hs (n : Axis × Axis → ↥(sᶜ : Positions) → F₂) (w) : scan n (e • w) u = e • scan n w u := by
    funext j;exact smul_dotProduct _ _ _
  have hs' (w) : innerScan d c s (e • w) u = e • innerScan d c s w u := by
    funext j;exact smul_dotProduct _ _ _
  have hr : innerScan d c s (skew d a b s e z t) u = _ := scan_add (localN d c s) (front d a b s (cap e z) 0 t) (e • front d a b s (cap e z) 1 t) u
  rw [hr,← innerScan,← innerScan,hs',outerScan,scan_add,hs,← outerScan,← outerScan,h.scan,h.scan,
    cap_first,cap_second,smul_add,smul_comm (t ⬝ᵥ u) e,
    add_add_add_comm,ZModModule.add_self,zero_add]

theorem skew_cold (t) : skew d a b s e z t ∈ cold d c s := by
  obtain ⟨y,hy,_,hf,hu,_⟩ := h.focus
  have hz : skew d a b s e z t ⬝ᵥ g = 0 := by
    have hh := congrFun (h.tandem t y) 0
    rw [h.last_scan,hf,one_mul] at hh
    rw [← hh]
    unfold back
    rw [← mul_smul_comm,← mul_add]
    exact scan_blind hy _
  apply cold_of_scan
  intro u
  rw [← h.tandem]
  unfold back
  rw [← mul_smul_comm,← mul_add]
  apply scan_full h.low hu
  intro l
  rw [mul_add,mul_smul_comm]
  change outerScan _ _ _ (back d a b s (cap e z) 0 t + e • back d a b s (cap e z) 1 t) l 0 = _
  rw [h.tandem,h.last_scan,hz,mul_zero]

end High

end Lemmata.MatmulRank23.Binary
