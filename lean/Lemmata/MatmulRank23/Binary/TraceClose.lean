module

public import Lemmata.MatmulRank23.Binary.TwoFours

@[expose] public section

/-!
# Trace zero on ten positions

The twelve exterior positions admit private words. Their sizes and the three inside tests
force incompatible support bounds in the trace case.
-/

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D R : Code F₂ I} {n : Axis × Axis → I → F₂} {b : PlaneRows F₂ I}
    {s : Finset I} {w : I → F₂} {x : Vec}
variable {i j k : Axis} {v u : I → F₂}
variable {y : Vec}

/-- Data on the twelve positions outside a silent ten. The test code `D` is now the
full space of output relations and is stable under the lost coordinates. -/
structure ExteriorTen (q z : Axis → I → F₂) (D : Code F₂ I)
    (n : Axis × Axis → I → F₂) : Prop where
  size : Fintype.card I = 12
  pivot : Pivot z q n
  dim : finrank F₂ D = 3
  stable : Stable q D
  dual : D = perp (rows n)
  cover : Covers q
  outputs : Covers n
  different : ∀ x, DistinctOn n (group q x)
  big : ∀ w ∈ D, w ≠ 0 → 3 ≤ (support w).card
  four : ∀ x, (group q x).card ≤ 4

/-- A nonzero word of the exterior code supported entirely on positions with lost vector `x`. -/
structure LocalWord (q : Axis → I → F₂) (D : Code F₂ I) (x : Vec) (w : I → F₂) : Prop where
  mem : w ∈ D
  nz : w ≠ 0
  sub : support w ⊆ group q x

namespace LocalWord

variable (h : LocalWord q D x w)
include h

omit [DecidableEq I] in
theorem hit : ∃ t ∈ support w, point q t = x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h.nz
  exact ⟨_,mem_support.mpr hi,mem_group.mp (h.sub (mem_support.mpr hi))⟩

end LocalWord

namespace ExteriorTen

variable (h : ExteriorTen q z D n)
include h

omit [DecidableEq I] in
theorem unit (hu : LocalWord q D x u) : x ≠ 0 := by
  obtain ⟨i,_,he⟩ := hu.hit
  obtain ⟨j,hj⟩ := h.cover i
  exact fun hz => hj (congrFun (he.trans hz) j)

theorem one (x : Vec) : width D (group q x) ≤ 1 := by
  by_cases hh : ∃ w ∈ D, ∃ i ∈ group q x, w i ≠ 0
  · obtain ⟨w,hw,i,hi,hi'⟩ := hh
    refine le_trans (width_contract D (s := {i}) ?_) (by simpa using width_le_card D {i})
    intro v hv hz j hj
    by_contra ht
    let a := mask (group q x) w
    let b := mask (group q x) v
    have ha := h.stable.localize x hw
    have hb := h.stable.localize x hv
    have h1 := h.big a ha (fun e => hi' (by simpa [a,mask,hi] using congrFun e i))
    have h2 := h.big b hb (fun e => ht (by simpa [b,mask,hj] using congrFun e j))
    have h3 := h.big (a+b) (D.add_mem ha hb) (fun e => hi' (by simpa [a,b,mask,hi,hz i (by simp)] using congrFun e i))
    have h4 : support a ∪ support b ⊆ group q x := by
      simp only [a,b,mask_support]
      exact union_subset inter_subset_right inter_subset_right
    have h5 := (card_le_card h4).trans (h.four x)
    have h6 := support_union_weight a b
    omega
  push Not at hh
  refine le_trans (width_contract D (s := ∅) (fun v hv _ => hh v hv)) ?_
  simpa using (width_le_card D ∅).trans (show (∅ : Finset I).card ≤ 1 by simp)

theorem avoid (x y : Vec) : ∃ t w, t ≠ x ∧ t ≠ y ∧ LocalWord q D t w := by
  have he := (width_union D (group q x) (group q y)).trans (Nat.add_le_add (h.one _) (h.one _))
  obtain ⟨w,hw,hn,hz⟩ := lost_word (he.trans_lt (by rw [h.dim];decide))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  refine ⟨point q i,_,fun e => hi (hz i (mem_union_left _ (mem_group.mpr e))),
    fun e => hi (hz i (mem_union_right _ (mem_group.mpr e))),h.stable.localize (point q i) hw,?_,?_⟩
  · exact fun e => hi (by simpa [mask] using congrFun e i)
  rw [mask_support]
  exact inter_subset_right

theorem mask_word (hw : LocalWord q D x w) (hu : u ∈ D) :
    mask (group q x) u = 0 ∨ mask (group q x) u = w := by
  refine or_iff_not_imp_left.mpr fun hn => ?_
  have h1 := h.big _ (h.stable.localize x hu) hn
  have h2 := h.big _ hw.mem hw.nz
  by_contra ht
  have hh := h.big _ (D.add_mem (h.stable.localize x hu) hw.mem)
    (fun e => ht (add_right_cancel (e.trans (ZModModule.add_self w).symm)))
  have he := support_union_weight (mask (group q x) u) w
  have hu' := (card_le_card (union_subset (show support (mask (group q x) u) ⊆ group q x by
    rw [mask_support];exact inter_subset_right) hw.sub)).trans (h.four x)
  omega

theorem single (hw : LocalWord q D x w) (hv : LocalWord q D x v) : v = w := by
  have he : mask (group q x) v = v := by
    funext i
    by_cases hi : i ∈ group q x
    · simp [mask,hi]
    have hz : v i = 0 := not_not.mp fun ht => hi (hv.sub (mem_support.mpr ht))
    simp [mask,hz]
  exact he.symm.trans ((h.mask_word hw hv.mem).resolve_left (he.trans_ne hv.nz))

omit [DecidableEq I] in
theorem stable_out : Stable q (rows n) := by
  have he := h.stable.perp_stable
  rw [h.dual,perp_perp] at he
  exact he

omit [DecidableEq I] in
theorem cost (hw : LocalWord q D x w) : width (rows n) (support w) + 1 ≤ (support w).card := by
  have he := hw.mem
  rw [h.dual] at he
  have ht : 1 ≤ finrank F₂ (perp (puncture (rows n) (support w))) := by
    by_contra! hh
    have hl := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hh))
    have hm : restrict F₂ (support w) w ∈ perp (puncture (rows n) (support w)) := by
      rintro _ ⟨v,hv,rfl⟩
      change restrict F₂ (support w) v ⬝ᵥ restrict F₂ (support w) w = 0
      rw [restricted_dot,sum_subset (subset_univ _) (by
        intro i _ hi; simp [show w i = 0 by simpa using hi])]
      exact mem_perp.mp he v hv
    rw [hl,Submodule.mem_bot] at hm
    obtain ⟨i,hi,_⟩ := hw.hit
    exact mem_support.mp hi (congrFun hm ⟨i,hi⟩)
  have := perp_dim (puncture (rows n) (support w))
  rw [Fintype.card_coe] at this
  unfold width
  omega

theorem kills (hx : (group q x).card = 4) (l : Vec) :
    ∀ i ∉ group q x, rectangle n l x i = 0 := by
  apply h.pivot.kill_other h.stable_out
  have := distinct_bound (h.different x) (fun i _ => h.outputs i)
  by_contra! hlt
  have : 2 ^ width (rows n) (group q x) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

omit [DecidableEq I] in
theorem prod : rows q * D = perp (rows n) := by
  rw [← h.dual]
  have hl : rows q * D ≤ D := mul_rows_le (fun i w hw => h.stable i w hw)
  exact h.cover.equal (Submodule.finrank_mono hl)

theorem remote_width (hw : LocalWord q D x w) :
    width (rightSpace n x) (group q x)ᶜ + (group q x).card ≤ 4 := by
  have := h.pivot.right_width h.prod x
  have := h.one x
  have := hw.sub
  omega

theorem point_kills (hw : LocalWord q D x w) (hc : 4 ≤ (support w).card) (l : Vec) :
    ∀ i ∉ group q x, rectangle n l x i = 0 :=
  h.kills (le_antisymm (h.four x) (hc.trans (card_le_card hw.sub))) l

theorem match_at (hu : LocalWord q D x u) (hw : w ∈ D)
    {t} (ht : t ∈ support u) (hz : w t = 0) : ∀ i ∈ group q x, w i = 0 := by
  rcases h.mask_word hu hw with he|he
  · intro i hi
    simpa [mask,hi] using congrFun he i
  exact False.elim (mem_support.mp ht (by simpa [mask,hu.sub ht,hz] using (congrFun he t).symm))

theorem vanish_off (hu : LocalWord q D x u) (hv : LocalWord q D y v)
    (hw : w ∈ D) :
    ∃ a b : F₂, (∀ i ∈ group q x, w i = a * u i) ∧ (∀ i ∈ group q y, w i = b * v i) := by
  have he {t m} (ht : LocalWord q D t m) : ∃ a : F₂, ∀ i ∈ group q t, w i = a * m i := by
    rcases h.mask_word ht hw with hh|hh
    · exact ⟨0,fun i hi => by simpa [mask,hi] using congrFun hh i⟩
    exact ⟨1,fun i hi => by simpa [mask,hi] using congrFun hh i⟩
  obtain ⟨a,ha⟩ := he hu
  obtain ⟨b,hb⟩ := he hv
  exact ⟨a,b,ha,hb⟩

end ExteriorTen

theorem Slice.cyclic_cost {a : PlaneRows F₂ I} (h : Slice a b n q) :
    let t := support (shade a traceFirst) ∪ support (shade a traceSecond)
    9 + width (rows (rowOut n 0)) t ≤ t.card := by
  intro t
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
  let Q := puncture (rows (rowOut n 0)) t
  have hm : rows Y ⊔ Q ≤ puncture (rows n) t := by
    refine sup_le (Submodule.span_le.mpr ?_) (Submodule.map_mono (rowOut_le _ _))
    rintro _ ⟨w,rfl⟩
    exact ⟨_,row_mem n _,rfl⟩
  have hz (v) : ∀ w ∈ Q, X v ⬝ᵥ w = 0 := by
    unfold Q
    rw [← rows_onSet]
    apply dot_zero_rows
    intro k
    unfold X onSet rowOut
    rw [Function.comp_apply,restricted_dot,sum_subset (subset_univ t) (by
      intro i _ hi
      have hh : shade a traceFirst i = 0 := not_not.mp fun ht => hi (mem_union_left _ (mem_support.mpr ht))
      simp [hh])]
    rw [← dotProduct,h.probe_read]
    have h0 : ∀ v, applyLabel v traceFirst 0 = 0 := by decide
    rw [h0,ite_self]
  have hu := Submodule.finrank_mono hm
  rw [dual_extra he hz,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hu
  have hh := h.costly_price cyclic_pair
  change width (rows n) t + 3 + width (rows q) t ≤ t.card at hh
  unfold Q at hu
  unfold width at *
  omega

omit [DecidableEq I] in
theorem Slice.atom_cost {a : PlaneRows F₂ I} (h : Slice a b n q) {p : Pair} {f : Vec}
    (hp : p ≠ 0) (hf : f ≠ 0) (he : w = shade a (simpleLabel p f)) (hz : f i = 0) :
    3 + width (rows (rowOut n i)) (support w) ≤ width (rows n) (support w) := by
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hp
  obtain ⟨t,ht⟩ := Function.ne_iff.mp hf
  let X := onSet (b r) (support w)
  let Y := onSet (rowOut n t) (support w)
  let Q := puncture (rows (rowOut n i)) (support w)
  have hd (j k) : X j ⬝ᵥ Y k = if j = k then 1 else 0 := by
    change restrict F₂ (support w) (b r j) ⬝ᵥ restrict F₂ (support w) (n (t,k)) = _
    rw [h.atom_dual he,(bits _).resolve_left hr,(bits _).resolve_left ht,one_mul]
  have hh (j) : ∀ z ∈ Q, X j ⬝ᵥ z = 0 := by
    unfold Q
    rw [← rows_onSet]
    apply dot_zero_rows
    intro k
    change restrict F₂ (support w) (b r j) ⬝ᵥ restrict F₂ (support w) (n (i,k)) = _
    rw [h.atom_dual he,hz,mul_zero,ite_self]
  have hm : rows Y ⊔ Q ≤ puncture (rows n) (support w) := by
    unfold Y
    rw [rows_onSet]
    exact sup_le (Submodule.map_mono (rowOut_le _ _)) (Submodule.map_mono (rowOut_le _ _))
  have := Submodule.finrank_mono hm
  rw [dual_extra hd hh,Fintype.card_fin] at this
  exact this

theorem atom_spare {g : Axis → I → F₂} (hc : s.card = 10)
    (hs : ∀ i, support (g i) ⊆ s) (hm : ∀ i, 3 ≤ (support (g i)).card)
    (hd : ∀ i j k, g i k ≠ 0 → g j k ≠ 0 → i = j) :
    (∀ i, (support (g i)).card ≤ 4) ∧
    ∀ i j, 4 ≤ (support (g i)).card → 4 ≤ (support (g j)).card → i = j := by
  let t := univ.biUnion (fun i => support (g i))
  have ht : t ⊆ s := biUnion_subset.mpr fun i _ => hs i
  have he : t.card = ∑ i, (support (g i)).card := card_biUnion (by
    intro i _ j _ hij
    exact disjoint_left.mpr fun k hi hj => hij (hd i j k (mem_support.mp hi) (mem_support.mp hj)))
  have hu := card_le_card ht
  rw [Fin.sum_univ_three] at he
  have := hm 0
  have := hm 1
  have := hm 2
  constructor
  · intro i
    fin_cases i <;> simp <;> omega
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> omega

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {s : Positions}

abbrev AtPoint (d : Bool) (a b : Labels) (s : Positions) :=
  LocalWord (outerQ d b s) (outerD d a s)

theorem Inside.twelve (h : Inside d a b c s) (hc : s.card = 10) :
    ExteriorTen (outerQ d b s) (onSet (coord d a 0) sᶜ) (outerD d a s) (outerN d c s) := by
  have he : sᶜ.card = 12 := by rw [card_compl,Fintype.card_fin,hc]
  have H := h.scheme.priced_zero.slice
  have hp := h.scheme.pivot (basisVec_pivot 0)
  rw [zero_eq] at hp
  have hw : width (plane (trim d a)) sᶜ = 3 := by
    have := (h.exterior.cost H hp).1.trans (h.exterior.cost H hp).2
    have := h.lower
    omega
  obtain ⟨hs,hd,_⟩ := h.exterior.tight H hp (by omega)
  refine ⟨(Fintype.card_coe _).trans he,hp.restrict_to h.exterior.off,hw,hs,hd,
    h.exterior.cover,h.scheme.table_cover _,?_,?_,?_⟩
  · unfold outerQ
    rw [← zero_eq]
    exact h.scheme.exterior_unique (s := sᶜ) (basisVec_ne 0)
      (by rw [show 22 - sᶜ.card = s.card by omega];exact h.bound) (by rw [moving_eq,← h.physical])
  · intro w hw' hn
    have := h.scheme.exterior_min (w := w) (basisVec_pivot 0) (h.scheme.global (fun h => h.block_thirteen))
      (s := sᶜ) (by rw [trim_eq];exact hw.le) (by rw [trim_eq];exact hw') hn
    omega
  intro x
  have hq := h.exterior
  rw [← zero_eq] at hq
  have hh := (h.scheme.cycle.cycle.global (fun h => h.pencil_eight)).group_size (basisVec_ne _) hq x
  rw [zero_eq] at hh
  unfold outerQ
  omega

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {s : Positions} {x : Vec}

/-- Restriction of the test word to the exterior of `s`. -/
def shadow (d : Bool) (a : Labels) (s : Positions) (X : Label) :=
  restrict F₂ sᶜ (shade (trim d a) X)

theorem shadow_mem (d a s X) : shadow d a s X ∈ outerD d a s :=
  ⟨_,shade_range ▸ LinearMap.mem_range_self _ X,rfl⟩

def rowSites (d : Bool) (c : Labels) (s : Positions) :=
  s.filter (fun t => ∃ j, coord d c 0 j t ≠ 0)

def Forces (d : Bool) (a b c : Labels) (s : Positions) (x : Vec) : Prop :=
  ∀ X, (∀ i ∈ group (outerQ d b s) x, shadow d a s X i = 0) →
    ∀ r j, x j * X r 0 = ∑ t ∈ rowSites d c s, shade (trim d a) X t * sideRows d b r j t *
      rectangle (table d c) (basisVec 0) x t

theorem Inside.forces (h : Inside d a b c s) (hc : s.card = 10)
    (hx : (group (outerQ d b s) x).card = 4) : Forces d a b c s x := by
  intro X hx' r j
  have he := h.scheme.priced_zero.slice.read_rect
    (show shade (trim d a) X ∈ plane (trim d a) from shade_range ▸ LinearMap.mem_range_self _ _)
    (basisVec 0) x r j
  rw [h.scheme.priced_zero.slice.paint_shade,basisVec,dotProduct_single,mul_one] at he
  rw [← he,dotProduct]
  symm
  apply sum_subset (subset_univ _)
  intro t _ ht
  by_cases hs : t ∈ s
  · have hh (k) : coord d c 0 k t = 0 := not_not.mp fun hk => ht (mem_filter.mpr ⟨hs,k,hk⟩)
    rw [rect_basis]
    simp [table,hh]
  let i : ↥(sᶜ : Positions) := ⟨t,mem_compl.mpr hs⟩
  by_cases hi : i ∈ group (outerQ d b s) x
  · simp [show shade (trim d a) X t = 0 from hx' i hi]
  have hh := (h.twelve hc).kills hx (basisVec 0) i hi
  unfold outerN at hh
  rw [rect_restrict] at hh
  exact mul_eq_zero_of_right _ hh

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}

structure LargePair (d : Bool) (a b c : Labels) (s : Positions) (x y : Vec) : Prop
    extends Inside d a b c s where
  ten : s.card = 10
  first : ∃ u, AtPoint d a b s x u ∧ (support u).card = 4
  second : ∃ v, AtPoint d a b s y v ∧ (support v).card = 4
  diff : x ≠ y
variable {x y : Vec}

namespace LargePair

variable (h : LargePair d a b c s x y)
include h

theorem flip : LargePair d a b c s y x :=
  ⟨h.toInside,h.ten,h.second,h.first,h.diff.symm⟩

theorem nonzero : x ≠ 0 := by
  obtain ⟨u,hu,_⟩ := h.first
  exact (h.twelve h.ten).unit hu

theorem read : Forces d a b c s x := by
  obtain ⟨u,hu,he⟩ := h.first
  apply h.toInside.forces h.ten
  exact le_antisymm ((h.twelve h.ten).four x) (he.ge.trans (card_le_card hu.sub))

theorem through : ∃ p : Pair, p ≠ 0 ∧ ∃ f : Word, ∀ r j,
    x j * p r = ∑ t ∈ rowSites d c s, f t * sideRows d b r j t := by
  obtain ⟨u,hu,_⟩ := h.first
  obtain ⟨i,hi,_⟩ := hu.hit
  obtain ⟨p,hp,he⟩ := (by decide : ∀ v : Pair, ∃ p : Pair, p ≠ 0 ∧ p ⬝ᵥ v = 0)
    (fun r => trim d a r 0 i.val)
  let X := simpleLabel p (basisVec 0)
  have hz : shadow d a s X i = 0 := (shade_basis _ 0 p i.val).trans he
  have hh := h.read X ((h.twelve h.ten).match_at hu (shadow_mem _ _ _ X) hi hz)
  refine ⟨p,hp,fun t => shade (trim d a) X t * rectangle (table d c) (basisVec 0) x t,fun r j => ?_⟩
  simpa [X,simpleLabel,mul_right_comm] using hh r j

theorem many_sites : 2 ≤ (rowSites d c s).card := by
  obtain ⟨p,hp,f,hf⟩ := h.through
  obtain ⟨q,hq,g,hg⟩ := h.flip.through
  by_contra! hh
  have hit {p : Pair} {x : Vec} (hn : x ≠ 0) (hp : p ≠ 0) {f : Word}
      (he : ∀ r j, x j * p r = ∑ t ∈ rowSites d c s, f t * sideRows d b r j t) :
      ∃ t, rowSites d c s = {t} ∧ f t = 1 := by
    obtain ⟨r,hr⟩ := Function.ne_iff.mp hp
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
    obtain ⟨i,hi,h1⟩ := exists_ne_zero_of_sum_ne_zero (show
        ∑ t ∈ rowSites d c s, f t * sideRows d b r j t ≠ 0 by rw [← he]; exact mul_ne_zero hj hr)
    exact ⟨_,(eq_of_subset_of_card_le (singleton_subset_iff.mpr hi) (by rw [card_singleton];omega)).symm,
      (bits _).resolve_left fun hz => h1 (by simp [hz])⟩
  obtain ⟨i,hi,h1⟩ := hit h.nonzero hp hf
  obtain ⟨j,hj,h2⟩ := hit h.flip.nonzero hq hg
  have he : i = j := singleton_inj.mp (hi.symm.trans hj)
  subst j
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hp
  have hh (k) : x k = y k * q r := by
    simpa [hi,h1,h2,(bits _).resolve_left hr] using
      (show x k * p r = y k * q r by rw [hf,hg,hi];simp [h1,h2])
  rcases bits (q r) with hq|hq
  · exact h.nonzero (funext fun k => by simpa [hq] using hh k)
  exact h.diff (funext fun k => by simpa [hq] using hh k)

end LargePair

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}
variable {x y : Vec}

namespace LargePair

variable (h : LargePair d a b c s x y)
include h

theorem must_hit (v : Pair)
    (hz : ∀ t ∈ rowSites d c s, ∀ j, probe (sideRows d b) v j t = 0)
    (X : Label) (hh : ∀ i ∈ group (outerQ d b s) x, shadow d a s X i = 0) :
    applyLabel v X 0 = 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h.nonzero
  have he := (bits _).resolve_left hj
  rw [← one_mul (applyLabel v X 0),← he]
  simp only [applyLabel,Finset.mul_sum,mul_left_comm (x j),h.read X hh]
  rw [sum_comm]
  apply sum_eq_zero
  intro t ht
  have h0 := hz t ht j
  simp only [probe,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h0
  have H := congrArg (fun z => shade (trim d a) X t * z * rectangle (table d c) (basisVec 0) x t) h0
  simpa only [Finset.mul_sum,Finset.sum_mul,mul_zero,zero_mul,mul_comm,mul_left_comm,mul_assoc] using H

theorem no_axis (v : Pair) (hv : v ≠ 0)
    (hz : ∀ t ∈ rowSites d c s, ∀ j, probe (sideRows d b) v j t = 0) : False := by
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hv
  let X := simpleLabel (Pi.single r 1) (basisVec 0)
  have he : applyLabel v X 0 = 1 := by
    simpa [applyLabel,X,simpleLabel,Pi.single_apply,mul_ite] using (bits _).resolve_left hr
  obtain ⟨u,hu,_⟩ := h.first
  obtain ⟨w,hw,_⟩ := h.second
  obtain ⟨α,_,hα,_⟩ := (h.twelve h.ten).vanish_off hu hw (shadow_mem d a s X)
  obtain ⟨Y,hY,hy⟩ := hu.mem
  rw [← shade_range] at hY
  obtain ⟨Z,rfl⟩ := hY
  have hm : applyLabel v Z 0 = 0 := h.flip.must_hit v hz Z (by
    intro i hi
    change restrict F₂ sᶜ (shade (trim d a) Z) i = 0
    rw [hy]
    exact not_not.mp fun ht => h.diff ((mem_group.mp (hu.sub (mem_support.mpr ht))).symm.trans (mem_group.mp hi)))
  have ht := h.must_hit v hz (X + α • Z) (by
    intro i hi
    simp only [shadow,map_add,map_smul,hy,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact (congrArg (· + α * u i) (hα _ hi)).trans (ZModModule.add_self _))
  have hl : applyLabel v (X + α • Z) 0 = applyLabel v X 0 + α * applyLabel v Z 0 := by
    simp [applyLabel,mul_add,mul_left_comm,add_assoc,add_comm,add_left_comm]
  rw [hl,he,hm,mul_zero,add_zero] at ht
  exact one_ne_zero ht

theorem covered {t : Positions} (ht : t ⊆ s)
    (hc : 9 + width (rows (coord d c 0)) t ≤ t.card) : t = s := by
  apply eq_of_subset_of_card_le ht
  by_contra! hh
  have := h.ten
  have hz : width (rows (coord d c 0)) t = 0 := by omega
  rw [width,← rows_onSet,Submodule.finrank_eq_zero] at hz
  have he : rowSites d c s ⊆ s \ t := by
    intro i hi
    obtain ⟨hi,j,hj⟩ := mem_filter.mp hi
    refine mem_sdiff.mpr ⟨hi,fun hh => hj ?_⟩
    have hu := row_mem (onSet (coord d c 0) t) j
    rw [hz,Submodule.mem_bot] at hu
    exact congrFun hu ⟨i,hh⟩
  have := h.many_sites
  have hu := card_le_card he
  rw [card_sdiff_of_subset ht] at hu
  omega

theorem trace_all (H : Patch d a b c s unitCell) {k} (hk : k ∈ s) :
    ∃! i, shade (trim d a) (traceTest i) k ≠ 0 := by
  have hz : ∀ i r, traceTest i r 0 = 0 := by decide
  simp only [inner_pair _ (hz _)]
  have he (i j) (ht : ¬ litJet i j unitCell) : litJet i j (innerSquare d a k) :=
    mem_jetSet.mp (by rw [h.covered (H.jet_sub ht) (h.scheme.jet_width i j)];exact hk)
  refine trace_atom _ (he 0 1 (by unfold litJet;decide)) (he 1 0 (by unfold litJet;decide))
    (he 2 2 (by unfold litJet;decide)) ?_
  have hh := h.scheme.priced_zero.slice.cyclic_cost
  have ht : support (shade (trim d a) traceFirst) ∪ support (shade (trim d a) traceSecond) = s := by
    refine h.covered ?_ hh
    intro i hi
    by_contra ht
    simp only [mem_union,mem_support,inner_pair traceFirst (by decide),inner_pair traceSecond (by decide)] at hi
    rcases H.shape _ ht with hz|hz <;> rw [hz] at hi <;> exact absurd hi (by decide)
  rw [← ht] at hk
  simpa only [mem_union,mem_support,inner_pair traceFirst (by decide),inner_pair traceSecond (by decide)] using hk

theorem no_trace (H : Patch d a b c s unitCell) : False := by
  let g := fun i => shade (trim d a) (traceTest i)
  have he : ∀ i j k, g i k ≠ 0 → g j k ≠ 0 → i = j := by
    intro i j k hi hj
    exact (h.trace_all H (H.trace_sub i (mem_support.mpr hi))).unique hi hj
  have hm (i) : 3 ≤ (support (g i)).card :=
    h.scheme.priced_zero.three ((by decide : ∀ i, traceTest i ≠ 0) i)
  obtain ⟨hl,hu⟩ := atom_spare h.ten H.trace_sub hm he
  have hh (t) (ht : t ∈ rowSites d c s) :
      ∃ i, 4 ≤ (support (g i)).card ∧ ∀ j, probe (sideRows d b) (normal i) j t = 0 := by
    obtain ⟨hs,j,hj⟩ := mem_filter.mp ht
    obtain ⟨i,hi,_⟩ := h.trace_all H hs
    have hc : 0 < width (rows (rowOut (table d c) 0)) (support (g i)) := by
      by_contra! hz
      have hh := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hz)
      have hr : restrict F₂ (support (g i)) (coord d c 0 j) ∈
          puncture (rows (rowOut (table d c) 0)) (support (g i)) :=
        ⟨_,row_mem (rowOut (table d c) 0) j,rfl⟩
      rw [hh,Submodule.mem_bot] at hr
      exact hj (congrFun hr ⟨t,mem_support.mpr hi⟩)
    have ht' := h.scheme.priced_zero.slice.atom_cost (dir_ne i)
      ((by decide : ∀ i, traceAxis i ≠ 0) i) (w := g i) rfl (i := 0) rfl
    have := width_le_card (rows (table d c)) (support (g i))
    have : (support (g i)).card ≤ 4 := hl i
    refine ⟨i,by omega,fun k => ?_⟩
    have hz : g i * probe (sideRows d b) (normal i) k ∈ perp (rows (table d c)) :=
      h.scheme.priced_zero.slice.transverse (i := i) (f := traceAxis i) (.inl k)
    have hz' := supported_zero hz (s := support (g i))
      (fun l h1 => mul_eq_zero_of_left (by simpa using h1) _) (by omega)
    exact (mul_eq_zero.mp (show g i t * _ = 0 from congrFun hz' t)).resolve_left hi
  obtain ⟨t,ht⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) h.many_sites)
  obtain ⟨i,hi,_⟩ := hh _ ht
  apply h.no_axis (normal i) ((by decide : ∀ i, normal i ≠ 0) i)
  intro k hk
  obtain ⟨j,hj,h1⟩ := hh k hk
  rw [hu i j hi hj]
  exact h1

end LargePair

namespace Patch

variable (h : Patch d a b c s unitCell)
include h

theorem trace_live : ∃ i : ↥(sᶜ : Positions), label (trim d a) i.val 0 1 ≠ 0 := by
  by_contra! he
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

theorem trace_impossible : False := by
  have hc := h.trace_ten
  have H := h.twelve hc
  obtain ⟨i,hi⟩ := h.trace_live
  let t := point (outerQ d b s) i
  have hu {x w} (hw : AtPoint d a b s x w) (hx : x ≠ t) : (support w).card = 4 := by
    have := (card_le_card hw.sub).trans (H.four _)
    have := H.big _ hw.mem hw.nz
    by_contra ht
    have hz' : w i = 0 := not_not.mp fun hn => hx (mem_group.mp (hw.sub (mem_support.mpr hn))).symm
    apply hi
    obtain ⟨y,z,l,m,hy,hz,hf⟩ := h.toInside.drop_weight (show width (plane (trim d a)) sᶜ ≤ 3 from H.dim.le) hw.mem (by omega)
      (P := traceShape) (by
        rintro X Y ⟨hx,hx',hx''⟩ ⟨hy,hy',hy''⟩
        simp [traceShape,hx,hx',hx'',hy,hy',hy'']) h.trace_shape (by unfold traceShape;decide)
    rcases hf i hz' with H|H|H|H <;> simp [H,trace_dyad _ _ hy,trace_dyad _ _ hz]
  obtain ⟨x,u,hx,_,hw⟩ := H.avoid t t
  obtain ⟨y,v,hy,hd,hv⟩ := H.avoid t x
  exact LargePair.no_trace (x := y) (y := x)
    ⟨h.toInside,hc,⟨_,hv,hu hv hy⟩,⟨_,hw,hu hw hx⟩,hd⟩ h

end Patch

end Lemmata.MatmulRank23.Binary
