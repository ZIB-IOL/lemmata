module

public import Lemmata.MatmulRank23.Binary.ExteriorApply

@[expose] public section

/-!
# The trace case on nine positions

The cyclic pencil and three tangent pencils force a partition into triples. Their
contractions give the exterior detection needed to exclude this case.
-/

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D R : Code F₂ I} {n : Axis × Axis → I → F₂} {b : PlaneRows F₂ I}
    {s : Finset I} {w : I → F₂} {x : Vec}

def traceFirst : Label := ![![0,1,1],![0,0,1]]
def traceSecond : Label := ![![0,1,0],![0,1,1]]

theorem cyclic_pair : Costly traceFirst traceSecond := by
  refine ⟨dir 0,dir 2,?_⟩
  unfold applyLabel
  decide

theorem Slice.trace_width {a : PlaneRows F₂ I} (h : Slice a b n q) :
    9 ≤ (support (shade a traceFirst) ∪ support (shade a traceSecond)).card := by
  let t := support (shade a traceFirst) ∪ support (shade a traceSecond)
  let Y := fun w : ShortIndex => restrict F₂ t (n (w.1.succ,w.2))
  let X := fun w : ShortIndex => restrict F₂ t
    (shade a traceFirst * probe b (![dir 2,dir 1] w.1) w.2)
  have he (v w) : X v ⬝ᵥ Y w = if v = w then 1 else 0 := by
    unfold X Y
    rw [restricted_dot,sum_subset (subset_univ t) (by
      intro i _ hi
      have hh : shade a traceFirst i = 0 := not_not.mp fun ht => hi (mem_union_left _ (mem_support.mpr ht))
      simp [hh])]
    rw [← dotProduct,h.probe_read]
    revert v w
    unfold applyLabel
    decide
  have hm : rows Y ≤ puncture (rows n) t := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact ⟨_,row_mem n _,rfl⟩
  have hu := Submodule.finrank_mono hm
  rw [dual_dim he,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hu
  have hh := h.costly_price cyclic_pair
  dsimp only at hh
  unfold width t at *
  omega

omit [DecidableEq I] in
theorem triple_zero {X Y : Axis → I → F₂}
    (hd : ∀ i j, X i ⬝ᵥ Y j = if i = j then 1 else 0)
    (hc : Fintype.card I = 3) (hz : ∀ i, X i ⬝ᵥ w = 0) : w = 0 := by
  apply dual_zero hd _ hz
  have he : rows Y = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [dual_dim hd,finrank_pi,hc];rfl)
  rw [he]
  trivial
variable {a : PlaneRows F₂ I} {f : Vec} {v : Pair}
omit [DecidableEq I] in
theorem Slice.atom_dual (h : Slice a b n q) (he : w = shade a (simpleLabel v f))
    (r i j k) : restrict F₂ (support w) (b r j) ⬝ᵥ restrict F₂ (support w) (n (i,k)) =
      if j = k then v r * f i else 0 := by
  have hw : w ∈ plane a := he.symm ▸ (shade_range ▸ LinearMap.mem_range_self _ _)
  have hh := h.paint_apply hw r i j k
  have hp : paint b n w = simpleLabel v f := by rw [he,h.paint_shade]
  rw [hp] at hh
  rw [restricted_dot,← show (w * b r j) ⬝ᵥ n (i,k) = if j = k then v r * f i else 0 from hh]
  rw [dotProduct,← sum_subset (subset_univ (support w)) (by
    intro l _ hl; simp [show w l = 0 by simpa using hl])]
  apply sum_congr rfl
  intro l hl
  simp [(bits _).resolve_left (mem_support.mp hl)]

omit [DecidableEq I] in
theorem Slice.atom (h : Slice a b n q) (he : w = shade a (simpleLabel v f))
    (hc : (support w).card = 3) {r : Fin 2} {t : Axis} (hr : v r = 1) (ht : f t = 1)
    {i} (hi : w i ≠ 0) :
    (∀ p j, b p j i = v p * b r j i) ∧ (∀ k j, n (k,j) i = f k * n (t,j) i) := by
  let X := fun j => restrict F₂ (support w) (b r j)
  let Y := fun j => restrict F₂ (support w) (n (t,j))
  have hd (j k) : X j ⬝ᵥ Y k = if j = k then 1 else 0 := by
    simp [X,Y,h.atom_dual he,hr,ht]
  have hd' (j k) : Y j ⬝ᵥ X k = if j = k then 1 else 0 := by rw [dotProduct_comm,hd];simp [eq_comm]
  have hh : Fintype.card ↥(support w) = 3 := (Fintype.card_coe _).trans hc
  constructor
  · intro p j
    have hz : restrict F₂ (support w) (b p j) - v p • X j = 0 := by
      apply triple_zero hd' hh
      intro k
      rw [dotProduct_comm,sub_dotProduct,smul_dotProduct,hd]
      simp [Y,h.atom_dual he,ht,mul_ite]
    exact congrFun (sub_eq_zero.mp hz) ⟨i,mem_support.mpr hi⟩
  intro k j
  have hz : restrict F₂ (support w) (n (k,j)) - f k • Y j = 0 := by
    apply triple_zero hd hh
    intro l
    rw [dotProduct_sub,dotProduct_smul,hd]
    simp [X,h.atom_dual he,hr,mul_ite]
  exact congrFun (sub_eq_zero.mp hz) ⟨i,mem_support.mpr hi⟩

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D R : Code F₂ I} {n : Axis × Axis → I → F₂} {b : PlaneRows F₂ I}
    {s : Finset I} {w : I → F₂} {x : Vec}

theorem three_atoms {f : Axis → I → F₂} (hc : s.card = 9)
    (hs : ∀ i, support (f i) ⊆ s) (hm : ∀ i, 3 ≤ (support (f i)).card)
    (hd : ∀ i j k, f i k ≠ 0 → f j k ≠ 0 → i = j) :
    (∀ i, (support (f i)).card = 3) ∧ (∀ k ∈ s, ∃ i, f i k ≠ 0) := by
  let t := univ.biUnion (fun i => support (f i))
  have ht : t ⊆ s := biUnion_subset.mpr fun i _ => hs i
  have he : t.card = ∑ i, (support (f i)).card := card_biUnion (by
    intro i _ j _ hij
    exact disjoint_left.mpr fun k hi hj => hij (hd i j k (mem_support.mp hi) (mem_support.mp hj)))
  have hu := card_le_card ht
  rw [Fin.sum_univ_three] at he
  have := hm 0
  have := hm 1
  have := hm 2
  constructor
  · intro i
    fin_cases i <;> first | omega | (simp;omega)
  intro k hk
  rw [← eq_of_subset_of_card_le ht (by omega)] at hk
  simpa [t] using hk

omit [Fintype I] [DecidableEq I] in
theorem rect_basis (n : Axis × Axis → I → F₂) (r : Axis) (x : Vec) (i : I) :
    rectangle n (basisVec r) x i = ∑ j, x j * n (r,j) i := by
  simp [rectangle,column,basisVec,Pi.single_apply,ite_smul,Finset.sum_apply]
variable {a : PlaneRows F₂ I}

omit [DecidableEq I] in
theorem Slice.trace_out (h : Slice a b n q) (hw : w ∈ plane a) (x : Vec) (j : Axis)
    (ht : ∀ i ∉ s, ∀ l, b 0 j i * n (1,l) i + b 1 j i * n (2,l) i = 0) :
    (restrict F₂ s w * onSet (b 0) s j) ⬝ᵥ rectangle (onSet n s) (basisVec 1) x +
      (restrict F₂ s w * onSet (b 1) s j) ⬝ᵥ rectangle (onSet n s) (basisVec 2) x =
      x j * (paint b n w 0 1 + paint b n w 1 2) := by
  have he (r : Fin 2) (t : Axis) : (w * b r j) ⬝ᵥ rectangle n (basisVec t) x =
      x j * paint b n w r t := by rw [h.read_rect hw];simp [basisVec,dotProduct,Pi.single_apply,mul_ite]
  rw [mul_add,← he,← he,rect_restrict,rect_restrict]
  change restrict F₂ s (w * b 0 j) ⬝ᵥ _ + restrict F₂ s (w * b 1 j) ⬝ᵥ _ = _
  rw [restricted_dot,restricted_dot,dotProduct,dotProduct,← sum_add_distrib,← sum_add_distrib]
  apply sum_subset (subset_univ s)
  intro i _ hi
  rw [rect_basis,rect_basis,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  apply sum_eq_zero
  intro l _
  simp only [Pi.mul_apply]
  rw [← mul_zero (w i * x l),← ht i hi l]
  ring

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}

theorem equations_property {A B : Label} {P : Label → Prop} (h : Oriented d a b c)
    (hs : s.card = 13) (he : EquationsOn (trim d a) s A B) (_h0 : P 0)
    (ha : ∀ X Y, P X → P Y → P (X + Y)) (hp : ∀ i ∉ s, P (label (trim d a) i)) : P A := by
  by_contra hn
  have hh (X : Label) (hv : ∀ i ∉ s, label (trim d a) i = 0 ∨ label (trim d a) i = X) : False := by
    have hc : sᶜ.card = 9 := by rw [card_compl,Fintype.card_fin,hs]
    by_cases hx : X = 0
    · have := h.trim_zero (s := sᶜ) (fun i hi => (hv _ (mem_compl.mp hi)).elim id (·.trans hx))
      omega
    have ht : sᶜ ⊆ zone (trim d a) X := fun i hi => mem_filter.mpr ⟨mem_univ _,hv i (mem_compl.mp hi)⟩
    have := (card_le_card ht).trans (h.zone_trim hx).1
    omega
  by_cases hb : P B
  · apply hh B
    intro i hi
    have hv := hp i hi
    rcases he i hi with e|e|e|e
    · exact .inl e
    · exact (hn (e ▸ hv)).elim
    · exact .inr e
    apply False.elim
    apply hn
    rw [e] at hv
    simpa [add_assoc,ZModModule.add_self] using ha _ _ hv hb
  apply hh (A+B)
  intro i hi
  have hv := hp i hi
  rcases he i hi with e|e|e|e
  · exact .inl e
  · exact (hn (e ▸ hv)).elim
  · exact (hb (e ▸ hv)).elim
  exact .inr e

theorem Inside.drop_weight (h : Inside d a b c s) (hw : width (plane (trim d a)) sᶜ ≤ 3)
    {w} (he : w ∈ outerD d a s) (ht : (support w).card + s.card = 13)
    {P : Label → Prop} (ha : ∀ X Y, P X → P Y → P (X + Y))
    (hp : ∀ i ∉ s, P (label (trim d a) i)) (h0 : P 0) :
    ∃ (y z : Pair) (l m : Vec), P (simpleLabel y l) ∧ P (simpleLabel z m) ∧
      ∀ i : ↥(sᶜ : Positions), w i = 0 →
        inTwo (simpleLabel y l) (simpleLabel z m) (label (trim d a) i.val) := by
  let t := (support w)ᶜ
  let u := (t.image Subtype.val)ᶜ
  have hn : w ≠ 0 := by
    rintro rfl
    simp [support] at ht
    have := h.small;omega
  have hu : u.card = 13 := by
    unfold u t
    rw [card_compl,Fintype.card_fin,card_image_of_injective _ Subtype.val_injective,card_compl,
      Fintype.card_coe,card_compl,Fintype.card_fin]
    omega
  have hl := width_loss he hn (s := t) (fun i hi => by simpa [t] using hi)
  have hh : width (plane (trim d a)) uᶜ ≤ 2 := by
    unfold u
    rw [compl_compl]
    apply (width_image _ _ _).trans
    change width (outerD d a s) t ≤ 2
    change finrank F₂ (outerD d a s) ≤ 3 at hw
    omega
  have H := h.scheme.thirteen_support (basisVec_pivot 0) hu (by rw [trim_eq];exact hh)
  obtain ⟨y,z,l,m,_,_,_,_,_,hf⟩ := H.dyads
  rw [trim_eq] at hf
  have hp' : ∀ i ∉ u, P (label (trim d a) i) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (notMem_compl.mp hi)
    exact hp _ (mem_compl.mp j.property)
  refine ⟨_,_,_,_,equations_property h.scheme H.size hf h0 ha hp',
    equations_property h.scheme H.size hf.flip h0 ha hp',fun i hi => hf _ ?_⟩
  exact notMem_compl.mpr (mem_image_of_mem _ (mem_compl.mpr (mt mem_support.mp (not_not.mpr hi))))

def traceAxis (i : Axis) : Vec := ![0,normal i 0,normal i 1]
def traceTest (i : Axis) : Label := simpleLabel (dir i) (traceAxis i)

def innerPair (X : Label) (Y : Cell) := pairCell (fun r j => X r j.succ) Y

theorem inner_pair (X : Label) (hx : ∀ r, X r 0 = 0) (k) :
    shade (trim d a) X k = innerPair X (innerSquare d a k) := by
  rw [shade_at]
  simp [pairLabel,dotProduct,label,trim,innerPair,innerSquare,pairCell,Fin.sum_univ_succ,hx,add_assoc]

set_option synthInstance.maxSize 4096 in
theorem trace_atom (Y : Cell) (h1 : litJet 0 1 Y) (h2 : litJet 1 0 Y) (h3 : litJet 2 2 Y)
    (h4 : innerPair traceFirst Y ≠ 0 ∨ innerPair traceSecond Y ≠ 0) :
    ∃! i, innerPair (traceTest i) Y ≠ 0 := by
  -- Each tangent pencil sees one evaluation and the sum of the other two.
  -- The cyclic pencil rules out the all-ones vector.
  have test : ∀ v : Vec,
      (v 1 ≠ 0 ∨ v 0 + v 2 ≠ 0) →
      (v 0 ≠ 0 ∨ v 1 + v 2 ≠ 0) →
      (v 2 ≠ 0 ∨ v 0 + v 1 ≠ 0) →
      (v 1 + v 2 ≠ 0 ∨ v 0 + v 2 ≠ 0) → ∃! i, v i ≠ 0 := by
    unfold ExistsUnique; decide
  let F : Axis → Cell := fun i r j => traceTest i r j.succ
  have add (A B : Cell) : pairCell (A+B) Y = pairCell A Y + pairCell B Y := by
    simp [pairCell,add_mul,sum_add_distrib]
  apply test (fun i => pairCell (F i) Y)
  · rwa [litJet,show strike 0 1 = F 1 by decide,show tangentAt 0 1 = F 0 + F 2 by decide,add] at h1
  · rwa [litJet,show strike 1 0 = F 0 by decide,show tangentAt 1 0 = F 1 + F 2 by decide,add] at h2
  · rwa [litJet,show strike 2 2 = F 2 by decide,show tangentAt 2 2 = F 0 + F 1 by decide,add] at h3
  unfold innerPair at h4
  rwa [show (fun r j => traceFirst r j.succ) = F 1 + F 2 by decide,
    show (fun r j => traceSecond r j.succ) = F 0 + F 2 by decide,add,add] at h4

namespace Patch

variable (h : Patch d a b c s unitCell)
include h

theorem cyclic_hits (hc : s.card = 9) {k} (hk : k ∈ s) :
    innerPair traceFirst (innerSquare d a k) ≠ 0 ∨ innerPair traceSecond (innerSquare d a k) ≠ 0 := by
  have hh := h.scheme.priced_zero.slice.trace_width
  have he : support (shade (trim d a) traceFirst) ∪ support (shade (trim d a) traceSecond) = s := by
    refine eq_of_subset_of_card_le ?_ (hc.le.trans hh)
    intro i hi
    by_contra ht
    simp only [mem_union,mem_support,inner_pair traceFirst (by decide),inner_pair traceSecond (by decide)] at hi
    rcases h.shape _ ht with hz|hz <;> rw [hz] at hi <;> exact absurd hi (by decide)
  rw [← he] at hk
  simpa only [mem_union,mem_support,inner_pair traceFirst (by decide),inner_pair traceSecond (by decide)] using hk

theorem trace_unique (hc : s.card = 9) {k} (hk : k ∈ s) :
    ∃! i, shade (trim d a) (traceTest i) k ≠ 0 := by
  have hz : ∀ i r, traceTest i r 0 = 0 := by decide
  simp only [inner_pair _ (hz _)]
  exact trace_atom _ (h.jet_live (by unfold litJet;decide) hc hk)
    (h.jet_live (by unfold litJet;decide) hc hk) (h.jet_live (by unfold litJet;decide) hc hk) (h.cyclic_hits hc hk)

theorem trace_sub (i) : support (shade (trim d a) (traceTest i)) ⊆ s := by
  intro k hk
  by_contra ht
  apply mem_support.mp hk
  rw [inner_pair _ ((by decide : ∀ i r, traceTest i r 0 = 0) i)]
  rcases h.shape _ ht with hz|hz <;> rw [hz] <;> clear hk <;> revert i <;> decide

end Patch

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {s : Positions}

namespace Patch

variable (h : Patch d a b c s unitCell)
include h

theorem trace_three (hc : s.card = 9) (i) :
    (support (shade (trim d a) (traceTest i))).card = 3 := by
  apply (three_atoms (f := fun i => shade (trim d a) (traceTest i)) hc h.trace_sub ?_ ?_).1
  · intro i
    exact h.scheme.priced_zero.three ((by decide : ∀ i, traceTest i ≠ 0) i)
  intro i j k hi hj
  exact (h.trace_unique hc (h.trace_sub _ (mem_support.mpr hi))).unique hi hj

theorem trace_zero (hc : s.card = 9) {k} (hk : k ∈ s) (j l : Axis) :
    sideRows d b 0 j k * table d c (1,l) k + sideRows d b 1 j k * table d c (2,l) k = 0 := by
  obtain ⟨i,hi,_⟩ := h.trace_unique hc hk
  obtain ⟨r,hr⟩ := Function.ne_iff.mp (dir_ne i)
  obtain ⟨t,ht⟩ := Function.ne_iff.mp ((by decide : ∀ i, traceAxis i ≠ 0) i)
  obtain ⟨hb,hn⟩ := h.scheme.priced_zero.slice.atom (v := dir i) (f := traceAxis i) rfl
    (h.trace_three hc i) ((bits _).resolve_left hr) ((bits _).resolve_left ht) hi
  rw [hb 0,hb 1,hn 1,hn 2]
  exact (by decide : ∀ (i : Axis) (x y : F₂), dir i 0 * x * (traceAxis i 1 * y) +
    dir i 1 * x * (traceAxis i 2 * y) = 0) i _ _

theorem trace_off (hc : s.card = 9) :
    ∀ j k, k ∉ sᶜ → column (table d c) (basisVec 0) j k = 0 := by
  have hh := h.jet_rank (i := 0) (j := 1) (by unfold litJet;decide)
  have he : width (rows (coord d c 0)) s = 0 := by omega
  rw [width,← rows_onSet,Submodule.finrank_eq_zero] at he
  intro j k hk
  rw [column_lost,← row_lost]
  have hv := row_mem (onSet (coord d c 0) s) j
  rw [he,Submodule.mem_bot] at hv
  exact congrFun hv ⟨k,notMem_compl.mp hk⟩

theorem trace_read (hc : s.card = 9) : ReadsColumn (outerD d a s) (outerB d b s) (outerN d c s) := by
  intro w hw _ hl
  have H := h.scheme.priced_zero.slice
  exact ⟨_,_,H.supply (basisVec_pivot 0) (h.trace_off hc),
    fun r => ⟨_,row_mem (flat _) (r,_),rfl⟩,
    H.missing_word (basisVec_pivot 0) (h.trace_off hc) hw (hl _ (basisVec_ne _))⟩

end Patch

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}

namespace Patch

variable (h : Patch d a b c s unitCell)
include h

theorem trace_detect (hc : s.card = 9) :
    Detects (outerD d a s) (outerB d b s) (outerN d c s) := by
  rintro _ ⟨w,hw,rfl⟩ hn x hx
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  have hj : x j = 1 := (bits _).resolve_left hj
  have H := h.scheme.priced_zero.slice
  let X := paint (sideRows d b) (table d c) w
  by_contra! hh
  have hz (r) : X r 0 = 0 := by
    have hu := H.outside_column (h.trace_off hc) hw x r j
    rw [show (restrict F₂ sᶜ w * _ ) ⬝ᵥ _ = 0 from hh r j (basisVec 0)] at hu
    simpa [X,hj,basisVec,dotProduct,Pi.single_apply,mul_ite] using hu.symm
  have ht : X 0 1 + X 1 2 = 0 := by
    have hu := H.trace_out hw x j (s := sᶜ)
      (fun _ hi k => h.trace_zero hc (notMem_compl.mp hi) j k)
    rw [show (restrict F₂ sᶜ w * _) ⬝ᵥ _ = 0 from hh 0 j (basisVec 1),
      show (restrict F₂ sᶜ w * _) ⬝ᵥ _ = 0 from hh 1 j (basisVec 2),hj,one_mul,zero_add] at hu
    exact hu.symm
  apply hn
  funext i
  change w i.val = 0
  rw [← H.recover_paint hw,inner_pair X hz]
  rcases h.shape i.val (mem_compl.mp i.property) with he|he
  · simp [he,innerPair,pairCell]
  rw [he]
  simpa [innerPair,pairCell,unitCell,dir,Fin.sum_univ_two] using ht

theorem trace_width (hc : s.card = 9) : width (plane (trim d a)) sᶜ ≤ 3 := by
  have hh := h.jet_rank (i := 0) (j := 1) (by unfold litJet;decide)
  have he : width (rows (coord d c 0)) s = 0 := by omega
  rw [row_lost] at he
  rw [← trim_eq]
  exact (h.scheme.coincident (basisVec_pivot 0) (basisVec_ne 0) h.many h.physical.le
    (lost_zero_width.mp he) h.physical).2.le

end Patch

def traceShape (Z : Label) := Z 0 1 = Z 1 2 ∧ Z 0 2 = 0 ∧ Z 1 1 = 0

theorem trace_dyad (y : Pair) (l : Vec) (hy : traceShape (simpleLabel y l)) :
    simpleLabel y l 0 1 = 0 := by
  rcases hy with ⟨he,h1,_⟩
  rcases mul_eq_zero.mp h1 with hz|hz
  · exact mul_eq_zero_of_left hz _
  exact he.trans (mul_eq_zero_of_right _ hz)

namespace Patch

variable (h : Patch d a b c s unitCell)
include h

theorem trace_shape (k) (hk : k ∉ s) : traceShape (label (trim d a) k) := by
  change innerSquare d a k 0 0 = innerSquare d a k 1 1 ∧
    innerSquare d a k 0 1 = 0 ∧ innerSquare d a k 1 0 = 0
  rcases h.shape k hk with he|he <;> rw [he] <;> decide

theorem trace_drop (hc : s.card = 9) {w} (he : w ∈ outerD d a s) (ht : (support w).card = 4)
    {i : ↥(sᶜ : Positions)} (hi : w i = 0) : label (trim d a) i.val 0 1 = 0 := by
  obtain ⟨y,z,l,m,hy,hz,hf⟩ := h.toInside.drop_weight (h.trace_width hc) he (by omega)
    (P := traceShape) (by
      rintro X Y ⟨hx,hx',hx''⟩ ⟨hy,hy',hy''⟩
      simp [traceShape,hx,hx',hx'',hy,hy',hy'']) h.trace_shape (by unfold traceShape;decide)
  rcases hf i hi with H|H|H|H <;> simp [H,trace_dyad _ _ hy,trace_dyad _ _ hz]

theorem trace_ten : s.card = 10 := by
  refine h.size.resolve_left fun hc => ?_
  have H := h.toInside.outside_nine hc (h.trace_width hc) (h.trace_detect hc) (h.trace_read hc)
  obtain ⟨x,_,u,hu,hs,hc'⟩ := H.other 0
  obtain ⟨y,hy,v,hv,ht,hv'⟩ := H.other x
  have he (i : ↥(sᶜ : Positions)) : label (trim d a) i.val 0 1 = 0 := by
    by_cases hi : u i = 0
    · exact h.trace_drop hc hu hc' hi
    apply h.trace_drop hc hv hv'
    by_contra hj
    exact hy ((mem_group.mp (ht ▸ mem_support.mpr hj)).symm.trans (mem_group.mp (hs ▸ mem_support.mpr hi)))
  have hh : width (plane (trim d a)) sᶜ ≤ 2 := by
    apply plane_width_two (x := simpleLabel (dir 0) (basisVec 0)) (y := simpleLabel (dir 1) (basisVec 0))
    intro i hi
    let Z := label (trim d a) i
    have hz : Z 0 1 = 0 := he ⟨i,hi⟩
    obtain ⟨h1,h2,h3⟩ := h.trace_shape i (mem_compl.mp hi)
    refine ⟨Z 0 0,Z 1 0,?_⟩
    change Z = _
    change Z 0 1 = Z 1 2 at h1
    change Z 0 2 = 0 at h2
    change Z 1 1 = 0 at h3
    funext r j
    fin_cases r <;> fin_cases j <;> simp [simpleLabel,dir,basisVec,← h1,hz,h2,h3]
  have := h.lower
  omega

end Patch

end Lemmata.MatmulRank23.Binary
