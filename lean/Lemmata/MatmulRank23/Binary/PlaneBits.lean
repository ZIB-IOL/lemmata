module

public import Lemmata.MatmulRank23.Binary.CostlyTriple

@[expose] public section

/-!
# Two equations on the complement

Tests orthogonal to the two generators are supported inside. A triple costing thirteen
positions must hit every position of an exact thirteen.
-/

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂}
    {s : Finset I} {X Y Z : Label}

/-- Two independent dyads with a common short direction use at least eight positions. -/
def EightLine (a : PlaneRows F₂ I) : Prop :=
  ∀ (z : Pair), z ≠ 0 → ∀ f g : Vec, f ≠ 0 → g ≠ 0 → f ≠ g →
    8 ≤ (support (shade a (simpleLabel z f)) ∪ support (shade a (simpleLabel z g))).card

/-- The contraction identities together with the physical bound ten and pencil bound eight. -/
structure Priced (a b : PlaneRows F₂ I) (n : Axis × Axis → I → F₂)
    (q : Axis → I → F₂) : Prop where
  slice : Slice a b n q
  physical : ∀ s : Finset I, 10 < s.card → 0 < width (rows q) s
  pencil : EightLine a

omit [DecidableEq I] [Fintype I] in
theorem shade_simple_frame (e : Frame) (a : PlaneRows F₂ I) (z : Pair) (f : Vec) :
    shade (reframe e a) (simpleLabel z f) =
      shade a (simpleLabel z (∑ i, f i • covec e i)) := by
  simp only [shade,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_prod_type,flat,
    simpleLabel,reframe,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,Finset.mul_sum,
    Finset.sum_smul,smul_smul,mul_assoc]
  exact sum_congr rfl fun _ _ => sum_comm

omit [DecidableEq I] [Fintype I] in
theorem readFrame_injective (e : Frame) :
    Function.Injective (fun f : Vec => ∑ i, f i • covec e i) := by
  intro f g he
  funext j
  simpa [sum_dotProduct,smul_dotProduct,covec_pair] using congrArg (· ⬝ᵥ e j) he

theorem Priced.reframe (h : Priced a b n q) (e : Frame) :
    Priced (Code.reframe e a) b (reindexRows e n) q := by
  refine ⟨h.slice.reframe e,h.physical,fun z hz f g hf hg hfg => ?_⟩
  rw [shade_simple_frame,shade_simple_frame]
  exact h.pencil z hz _ _ (fun he => hf (readFrame_injective e (he.trans (by simp))))
    (fun he => hg (readFrame_injective e (he.trans (by simp)))) (fun he => hfg (readFrame_injective e he))

noncomputable def pairLabel (X Y : Label) : F₂ := X 0 ⬝ᵥ Y 0 + X 1 ⬝ᵥ Y 1

omit [DecidableEq I] [Fintype I] in
theorem shade_at (a : PlaneRows F₂ I) (X : Label) (j : I) :
    shade a X j = pairLabel X (label a j) := by
  simp [shade,Finset.sum_apply,Fintype.sum_prod_type,flat,pairLabel,label,dotProduct]

theorem Priced.nonzero (h : Priced a b n q) (hx : X ≠ 0) : shade a X ≠ 0 := by
  intro hz
  exact hx (by rw [← h.slice.paint_shade X,hz,map_zero])

theorem Priced.three (h : Priced a b n q) (hx : X ≠ 0) : 3 ≤ (support (shade a X)).card := by
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hr
  have hw : shade a X ∈ plane a := shade_range ▸ LinearMap.mem_range_self _ _
  apply le_trans _ (width_le_card (rows (column n (Pi.single i 1))) _)
  apply h.slice.respond_width hw (v := Pi.single r 1)
  · change (shade a X * probe b (Pi.single r 1) 0) ⬝ᵥ column n (Pi.single i 1) 0 ≠ 0
    rw [h.slice.probe_column hw,h.slice.paint_shade]
    simpa [applyLabel,Pi.single_apply,ite_mul] using hi
  intro j hj k
  exact mul_eq_zero_of_left (not_not.mp (mt mem_support.mpr hj)) _

theorem Priced.price (h : Priced a b n q) (hc : Costly X Y) (hf : FullTriple X Y Z) :
    13 ≤ (tripleSet a X Y Z).card := h.slice.triple_price hc hf h.physical

def inTwo (A B Z : Label) := Z = 0 ∨ Z = A ∨ Z = B ∨ Z = A+B

/-- Outside `s` every label is in the span of `A,B`. Thus each test orthogonal to both
generators has its entire support in `s`. -/
def EquationsOn {I : Type} (a : PlaneRows F₂ I) (s : Finset I) (A B : Label) :=
  ∀ i ∉ s, inTwo A B (label a i)

/-- The test `X` annihilates both generators under entrywise pairing. -/
def Cuts (A B X : Label) := pairLabel X A = 0 ∧ pairLabel X B = 0

def Hits (X Y Z R : Label) :=
  pairLabel X R ≠ 0 ∨ pairLabel Y R ≠ 0 ∨ pairLabel Z R ≠ 0
variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂}
    {s : Finset I} {A B X Y Z : Label}

omit [Fintype I] [DecidableEq I] in
theorem Cuts.silent (h : Cuts A B X) (he : EquationsOn a s A B) : SupportedOn s (shade a X) := by
  intro i hi
  rw [shade_at]
  rcases he i hi with hh|hh|hh|hh
  · simp [hh,pairLabel]
  · rw [hh];exact h.1
  · rw [hh];exact h.2
  rw [hh,show pairLabel X (A+B) = pairLabel X A + pairLabel X B by
    simp [pairLabel,dotProduct_add,add_add_add_comm],h.1,h.2,add_zero]

omit [DecidableEq I] in
theorem Cuts.sub (h : Cuts A B X) (he : EquationsOn a s A B) : support (shade a X) ⊆ s :=
  fun i hi => not_not.mp fun ht => mem_support.mp hi (h.silent he i ht)

theorem Priced.hits (h : Priced a b n q) (hs : s.card = 13) (he : EquationsOn a s A B)
    (hx : Cuts A B X) (hy : Cuts A B Y) (hz : Cuts A B Z)
    (hc : Costly X Y) (hf : FullTriple X Y Z) {i} (hi : i ∈ s) :
    Hits X Y Z (label a i) := by
  have hh : tripleSet a X Y Z = s :=
    eq_of_subset_of_card_le (union_subset (union_subset (hx.sub he) (hy.sub he)) (hz.sub he))
      (hs.le.trans (h.price hc hf))
  rw [← hh] at hi
  simpa only [Hits,tripleSet,mem_union,mem_support,shade_at,or_assoc] using hi

theorem Priced.blank (h : Priced a b n q) (he : EquationsOn a s A B)
    (hx : Cuts A B X) (hn : X ≠ 0) (hh : ∀ i ∈ s, pairLabel X (label a i) = 0) : False := by
  apply h.nonzero hn
  funext i
  by_cases hi : i ∈ s
  · exact (shade_at _ _ _).trans (hh i hi)
  exact hx.silent he i hi

theorem Priced.disjoint (h : Priced a b n q) (hs : s.card = 13) (he : EquationsOn a s A B)
    {z : Pair} {f g : Vec} (hz : z ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f ≠ g)
    (hx : Cuts A B X) (hy : Cuts A B Y) (hn : X ≠ 0) (hm : Y ≠ 0)
    (h1 : Cuts A B (simpleLabel z f)) (h2 : Cuts A B (simpleLabel z g))
    (hh : ∀ i ∈ s, let R := label a i
      (pairLabel X R ≠ 0 → pairLabel Y R = 0) ∧
      (pairLabel X R ≠ 0 ∨ pairLabel Y R ≠ 0 →
        pairLabel (simpleLabel z f) R = 0 ∧ pairLabel (simpleLabel z g) R = 0)) : False := by
  have hd : Disjoint (support (shade a X)) (support (shade a Y)) := by
    apply disjoint_left.mpr
    intro i hi hj
    have hu := (hh i (hx.sub he hi)).1
    rw [← shade_at,← shade_at] at hu
    exact mem_support.mp hj (hu (mem_support.mp hi))
  have hd' : Disjoint (support (shade a X) ∪ support (shade a Y))
      (support (shade a (simpleLabel z f)) ∪ support (shade a (simpleLabel z g))) := by
    apply disjoint_left.mpr
    intro i hi hj
    have hu := (hh i (union_subset (hx.sub he) (hy.sub he) hi)).2
    simp only [← shade_at] at hu
    simp only [mem_union,mem_support] at hi hj
    exact hj.elim (fun h => h (hu hi).1) (fun h => h (hu hi).2)
  have hc := card_le_card (union_subset (union_subset (hx.sub he) (hy.sub he))
    (union_subset (h1.sub he) (h2.sub he)))
  rw [card_union_of_disjoint hd',card_union_of_disjoint hd] at hc
  have := h.pencil z hz f g hf hg hfg
  have := h.three hn
  have := h.three hm
  omega

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

scoped instance vecForall (P : Vec → Prop) [DecidablePred P] : Decidable (∀ R, P R) :=
  decidable_of_iff (∀ a b c : F₂, P ![a,b,c]) (by
    constructor
    · intro h R
      have hh : ![R 0,R 1,R 2] = R := by funext i; fin_cases i <;> rfl
      exact hh ▸ h (R 0) (R 1) (R 2)
    · exact fun h _ _ _ => h _)

/-- The two rows, in order, from the low and high three bits. -/
def bitLabel (k : ℕ) : Label := fun i j => ((k / 2^(3*i.val+j.val)) % 2 : ℕ)

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis}

theorem Oriented.priced (h : Oriented d a b c) (hp : u p = 1) :
    Priced (projected d a u p) (shortSide d b p) (table d c) (lost d b u) := by
  have hu : u ≠ 0 := fun e => one_ne_zero (hp.symm.trans (congrFun e p))
  refine ⟨h.slice hp,fun _ => (h.cycle.cycle.global (fun h => h.physical_ten)).lost_positive d hu,?_⟩
  intro z hz f g hf hg hfg
  rw [shade_lift,shade_lift]
  let L := lineMap (!d) (liftPair u p z)
  have hi := lineMap_injective (!d) (liftPair_ne u p hz)
  let t := support (encode a (L f)) ∪ support (encode a (L g))
  let T := LinearMap.range L ⊓ K a tᶜ
  have hd : 2 ≤ dim T := by
    by_contra! hlt
    have hm (x) (hx : support (encode a (L x)) ⊆ t) : L x ∈ T :=
      ⟨LinearMap.mem_range_self _ _,mem_K.mpr fun j hj => not_not.mp fun ht =>
        mem_compl.mp hj (hx (mem_support.mpr ht))⟩
    have hn (x) (hx : x ≠ 0) : L x ≠ 0 := fun h => hx (hi (h.trans (map_zero L).symm))
    exact hfg (hi (unique_word (C := T) (by change dim T ≤ 1;omega)
      (hm f subset_union_left) (hm g subset_union_right) (hn f hf) (hn g hg)))
  have hh := h.global (fun h => h.pencil_eight) _ ⟨!d,_,liftPair_ne u p hz,rfl⟩ T inf_le_left hd
  have hl := card_le_card ((subset_silent a tᶜ).trans (silent_anti (show T ≤ K a tᶜ from inf_le_right)))
  rw [card_compl,Fintype.card_fin] at hl
  change 8 ≤ t.card
  omega

end Lemmata.MatmulRank23.Binary
