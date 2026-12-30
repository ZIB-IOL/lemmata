module

public import Lemmata.MatmulRank23.Binary.CentralNine
public import Lemmata.MatmulRank23.Binary.WideAxes

@[expose] public section

/-!
# Two possible shapes of a wide thirteen

The previous estimates apply to the two central coordinates and two diagonal coordinates.
The two dyads can share their short direction or have independent directions in both
factors.
-/

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂}
    {s : Finset I} {A B : Label}

theorem inTwo_add_smul (A B : Label) (c d : F₂) : inTwo A B (c • A + d • B) := by
  rcases bits c with rfl|rfl <;> rcases bits d with rfl|rfl <;> simp [inTwo]

theorem axes_iff {R : Label} : inTwo (bitLabel 4) (bitLabel 16) R ↔
    ∀ r : Fin 2, R r 0 = 0 ∧ R r r.succ = 0 := by
  constructor
  · rintro (rfl|rfl|rfl|rfl) <;> decide
  intro h
  have he : R = R 0 2 • bitLabel 4 + R 1 1 • bitLabel 16 := by
    funext r j
    have hz := (h r).1
    have hd := (h r).2
    fin_cases r <;> fin_cases j <;> simp [bitLabel] <;> assumption
  rw [he]
  exact inTwo_add_smul _ _ _ _

def middle (a : PlaneRows F₂ I) (s : Finset I) (r : Fin 2) : s → F₂ :=
  restrict F₂ s (a r 0)

def lateral (a : PlaneRows F₂ I) (s : Finset I) (r : Fin 2) : s → F₂ :=
  restrict F₂ s (a r r.succ)

def rootRows (n : Axis × Axis → I → F₂) (s : Finset I) (j : Axis) : s → F₂ :=
  restrict F₂ s (n (0,j))

def nextRows (n : Axis × Axis → I → F₂) (s : Finset I) (p : ShortIndex) : s → F₂ :=
  restrict F₂ s (n (p.1.succ,p.2))

/-- The two exterior equations are coordinate dyads in distinct rows and columns.
The four remaining coordinates give the supported tests. -/
structure Fork (a b : PlaneRows F₂ I) (n : Axis × Axis → I → F₂)
    (q : Axis → I → F₂) (s : Finset I) : Prop where
  priced : Priced a b n q
  exactSize : s.card = 13
  outside : EquationsOn a s (bitLabel 4) (bitLabel 16)

namespace Fork

variable (h : Fork a b n q s)
include h

theorem off (r) : SupportedOn s (a r 0) ∧ SupportedOn s (a r r.succ) := by
  exact ⟨fun i hi => (axes_iff.mp (h.outside i hi) r).1,
    fun i hi => (axes_iff.mp (h.outside i hi) r).2⟩

set_option synthInstance.maxSize 4096 in
theorem patterns (i : s) :
    (i ∉ centre (middle a s) → ∃! r, lateral a s r i ≠ 0) ∧
    (∀ r, i ∈ wing (middle a s) r → ∀ j, j ≠ r → lateral a s j i = 0) := by
  have all : ∀ m n : Pair,
      (m 0 ≠ 0 ∨ m 1 ≠ 0 ∨ n 0 + n 1 ≠ 0) →
      (m 0 ≠ 0 ∨ n 0 + m 1 ≠ 0 ∨ n 1 ≠ 0) →
      (m 0 ≠ 0 ∨ n 0 + m 1 ≠ 0 ∨ n 0 + n 1 ≠ 0) →
      (m 1 ≠ 0 ∨ m 0 + n 1 ≠ 0 ∨ n 0 ≠ 0) →
      (m 1 ≠ 0 ∨ m 0 + n 1 ≠ 0 ∨ m 0 + n 0 ≠ 0) →
      ((∀ j, m j = 0) → ∃! r, n r ≠ 0) ∧
      (∀ r, m r ≠ 0 → (∀ j, j ≠ r → m j = 0) → ∀ j, j ≠ r → n j = 0) := by
    unfold ExistsUnique; decide
  let R := label a i.val
  have one : pairLabel (bitLabel 1) R = middle a s 0 i := by
    rw [show bitLabel 1 = ![![1,0,0],![0,0,0]] by decide]
    simp [pairLabel,dotProduct,Fin.sum_univ_three,R];rfl
  have two : pairLabel (bitLabel 2) R = lateral a s 0 i := by
    rw [show bitLabel 2 = ![![0,1,0],![0,0,0]] by decide]
    simp [pairLabel,dotProduct,Fin.sum_univ_three,R];rfl
  have eight : pairLabel (bitLabel 8) R = middle a s 1 i := by
    rw [show bitLabel 8 = ![![0,0,0],![1,0,0]] by decide]
    simp [pairLabel,dotProduct,Fin.sum_univ_three,R];rfl
  have last : pairLabel (bitLabel 32) R = lateral a s 1 i := by
    rw [show bitLabel 32 = ![![0,0,0],![0,0,1]] by decide]
    simp [pairLabel,dotProduct,Fin.sum_univ_three,R];rfl
  have hh : ((∀ j, middle a s j i = 0) → ∃! r : Fin 2, lateral a s r i ≠ 0) ∧
      (∀ r : Fin 2, middle a s r i ≠ 0 → (∀ j, j ≠ r → middle a s j i = 0) →
        ∀ j : Fin 2, j ≠ r → lateral a s j i = 0) := by
    apply all (fun j => middle a s j i) (fun j => lateral a s j i)
    all_goals
      simp only [← one,← two,← eight,← last,← pair_left]
      refine h.priced.hits h.exactSize h.outside ?_ ?_ ?_ ?_ ?_ i.property
    all_goals try (unfold Cuts; decide)
    all_goals try (unfold FullTriple; decide)
    · exact ⟨dir 1,dir 0,by decide,by decide,by decide⟩
    · exact ⟨dir 1,dir 0,by decide,by decide,by decide⟩
    · exact ⟨dir 1,dir 0,by decide,by decide,by decide⟩
    · exact ⟨dir 0,dir 1,by decide,by decide,by decide⟩
    · exact ⟨dir 0,dir 1,by decide,by decide,by decide⟩
  exact ⟨fun hi => hh.1 (fun j => not_not.mp fun ht => hi (mem_filter.mpr ⟨mem_univ _,j,ht⟩)),
    fun r hr => hh.2 r (mem_filter.mp hr).2.1 (mem_filter.mp hr).2.2⟩

omit h [Fintype I] [DecidableEq I] in
theorem single_shade (a : PlaneRows F₂ I) (r : Fin 2) (j : Axis) :
    shade a (simpleLabel (Pi.single r 1) (Pi.single j 1)) = a r j := by
  fin_cases r <;> simp [shade,simpleLabel,flat,Fintype.sum_prod_type,Pi.single_apply,ite_smul]

theorem eight (r) : 8 ≤ (support (a r 0) ∪ support (a r r.succ)).card := by
  have he : ∀ t : Fin 2, (Pi.single t 1 : Pair) ≠ 0 ∧ (Pi.single 0 1 : Vec) ≠ 0 ∧
      (Pi.single t.succ 1 : Vec) ≠ 0 ∧ (Pi.single 0 1 : Vec) ≠ Pi.single t.succ 1 := by decide
  obtain ⟨hr,h0,h1,hd⟩ := he r
  simpa only [single_shade] using h.priced.pencil _ hr _ _ h0 h1 hd

theorem limit (r) :
    (wing (middle a s) r).card + (tip (middle a s) (lateral a s) r).card ≤ 5 := by
  obtain ⟨t,ht⟩ : ∃ t : Fin 2, t ≠ r := by fin_cases r <;> decide
  let W := wing (middle a s) r
  let T := tip (middle a s) (lateral a s) r
  have hd : Disjoint W T := by
    exact disjoint_left.mpr fun _ hi hj => (mem_filter.mp hj).2.1 (Central.wing_centre _ _ hi)
  have he : support (a t 0) ∪ support (a t t.succ) ⊆ ((W ∪ T)ᶜ.image Subtype.val) := by
    intro i hi
    have hu : i ∈ s := by
      by_contra hn
      rcases mem_union.mp hi with hi|hi
      · exact mem_support.mp hi ((h.off t).1 i hn)
      exact mem_support.mp hi ((h.off t).2 i hn)
    let j : s := ⟨i,hu⟩
    refine mem_image.mpr ⟨j,mem_compl.mpr ?_,rfl⟩
    intro hj
    have hz : middle a s t j = 0 ∧ lateral a s t j = 0 := by
      rcases mem_union.mp hj with hh|hh
      · exact ⟨(mem_filter.mp hh).2.2 t ht,(h.patterns j).2 _ hh _ ht⟩
      obtain ⟨_,hc,hr⟩ := mem_filter.mp hh
      exact ⟨not_not.mp fun ht => hc (mem_filter.mpr ⟨mem_univ _,t,ht⟩),
        not_not.mp fun he => ht (((h.patterns j).1 hc).unique he hr)⟩
    exact (mem_union.mp hi).elim (fun h => mem_support.mp h hz.1) (fun h => mem_support.mp h hz.2)
  have hh := (h.eight t).trans (card_le_card he)
  rw [card_image_of_injective _ Subtype.val_injective,card_compl,Fintype.card_coe,h.exactSize,
    card_union_of_disjoint hd] at hh
  change W.card + T.card ≤ 5
  omega

theorem central {k} (hk : restrict F₂ s (q k) ≠ 0) :
    Central (middle a s) (lateral a s) (onSet (flat b) s) (rootRows n s) (nextRows n s)
      (restrict F₂ s (q k)) := by
  refine ⟨(Fintype.card_coe _).trans h.exactSize,fun i => (h.patterns i).1,
    fun r i => (h.patterns i).2 r,h.limit,hk,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro r j ⟨t,i⟩
    rw [middle,rootRows,onSet,Function.comp_apply,restricted_triple (h.off r).1,flat,h.priced.slice.pairing]
    simp [eq_comm]
  · rintro r j ⟨t,i⟩
    rw [lateral,nextRows,onSet,Function.comp_apply,restricted_triple (h.off r).2,flat,h.priced.slice.pairing]
    simp [eq_comm]
  · rintro r ⟨t,i⟩ ⟨u,j⟩
    rw [middle,nextRows,onSet,Function.comp_apply,restricted_triple (h.off r).1,flat,h.priced.slice.pairing]
    simp [(Fin.succ_ne_zero u).symm]
  · rintro r ⟨t,i⟩ ⟨u,j⟩ hu
    change r ≠ u at hu
    rw [lateral,nextRows,onSet,Function.comp_apply,restricted_triple (h.off r).2,flat,h.priced.slice.pairing]
    simp [hu]
  · intro r j
    rw [middle,rootRows,restricted_triple (h.off r).1,h.priced.slice.rel]
  · intro r j
    rw [lateral,rootRows,restricted_triple (h.off r).2,h.priced.slice.rel]
  · intro r p
    rw [middle,nextRows,restricted_triple (h.off r).1,h.priced.slice.rel]
  · intro r p
    rw [lateral,nextRows,restricted_triple (h.off r).2,h.priced.slice.rel]

theorem nine {k} (hv : Diverse (middle a s) (lateral a s) (restrict F₂ s (q k))) :
    (centre (middle a s)).card ≤ 9 := by
  have hn : restrict F₂ s (q k) ≠ 0 := by
    intro he
    exact hv fun _ hi => (mem_support.mp hi (congrFun he _)).elim
  exact (h.central hn).nine hv

end Fork

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}

/-- The two exterior dyads have the same short direction. -/
def SharedAxis (d : Bool) (a : Labels) (u : Vec) (p : Axis) (s : Positions) : Prop :=
  ∃ (y : Pair) (l m : Vec), y ≠ 0 ∧ l ≠ 0 ∧ m ≠ 0 ∧ l ≠ m ∧
    EquationsOn (projected d a u p) s (simpleLabel y l) (simpleLabel y m)

/-- Independent short and long directions allow a change to the coordinate form `Fork`. -/
def IndependentAxes (d : Bool) (a b c : Labels) (u : Vec) (p : Axis) (s : Positions) : Prop :=
  ∃ (y z : Pair) (e : Frame), y ≠ 0 ∧ z ≠ 0 ∧ y ≠ z ∧
    Fork (reframe e (shortRows (dualTwo y z) (projected d a u p)))
      (shortRows ![y,z] (shortSide d b p)) (reindexRows e (table d c)) (lost d b u) s

theorem ExactBlock.wide_shape (h : ExactBlock d a b c u p T s 13)
    (hw : width (rows (table d c)) s = 9) :
    SharedAxis d a u p s ∨ IndependentAxes d a b c u p s := by
  obtain ⟨y,z,l,m,hy,hz,hl,hm,hd,he⟩ := h.wide_axes hw
  by_cases hh : y = z
  · subst z
    exact .inl ⟨y,l,m,hy,hl,hm,hd,he⟩
  obtain ⟨e,hl',hm'⟩ := long_basis hl hm hd
  exact .inr ⟨y,z,e,hy,hz,hh,
    ((h.scheme.priced h.pivot).short_move (dual_rule hy hz hh)).reframe e,
    h.size,he.normal hy hz hh hl' hm'⟩

end Lemmata.MatmulRank23.Binary
