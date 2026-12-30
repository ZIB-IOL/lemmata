module

public import Lemmata.MatmulRank23.Binary.Rebasis
public import Lemmata.MatmulRank23.Binary.ThirteenCases
public import Lemmata.MatmulRank23.Binary.WideShape

@[expose] public section

/-!
# Rotating to another thirteen

The two central tests use nine positions. The bottom output rows restrict to width two
there, giving the complementary thirteen after rotation.
-/

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}

abbrev NineBound := Globally (fun a => PhysicalBound a 9)

abbrev cx (d : Bool) (a : Labels) (s : Positions) := middle (trim d a) s

abbrev cy (d : Bool) (a : Labels) (s : Positions) := lateral (trim d a) s

def mixedForms (d : Bool) (a b : Labels) (s : Positions) :=
  ∃ k, Diverse (cx d a s) (cy d a s) (restrict F₂ s (zeroColumn d b k))

/-- The independent coordinate form under physical bound nine, with a lost coordinate
that sees two distinct evaluation forms. -/
structure Branch (d : Bool) (a b c : Labels) (s : Positions) : Prop where
  scheme : Oriented d a b c
  nine : NineBound
  size : s.card = 13
  outside : EquationsOn (trim d a) s (bitLabel 4) (bitLabel 16)
  mixed : mixedForms d a b s

def HasBranch := ∃ d a b c s, Branch d a b c s

def coreSet (d : Bool) (a : Labels) (s : Positions) :=
  (centre (cx d a s)).image Subtype.val

def armSet (d : Bool) (a : Labels) (s : Positions) (r : Fin 2) :=
  (wing (cx d a s) r).image Subtype.val

def jointSet (d : Bool) (a : Labels) (s : Positions) :=
  (joint (cx d a s)).image Subtype.val

def tipSet (d : Bool) (a : Labels) (s : Positions) (r : Fin 2) :=
  (tip (cx d a s) (cy d a s) r).image Subtype.val

namespace Branch

variable (h : Branch d a b c s)
include h

theorem fork : Fork (trim d a) (sideRows d b) (table d c) (zeroColumn d b) s :=
  ⟨h.scheme.priced_zero,h.size,h.outside⟩

theorem central :
    ∃ q, Central (cx d a s) (cy d a s) (onSet (flat (sideRows d b)) s)
      (rootRows (table d c) s) (nextRows (table d c) s) q ∧ Diverse (cx d a s) (cy d a s) q := by
  obtain ⟨k,hk⟩ := h.mixed
  exact ⟨_,h.fork.central (k := k) (fun he => hk fun _ hi => (mem_support.mp hi (congrFun he _)).elim),hk⟩

theorem zero_arm (r) {i} (hi : i ∈ armSet d a s r) (t : Fin 2) (j) :
    coord d c t.succ j i = 0 := by
  obtain ⟨q,H,hv⟩ := h.central
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  exact H.vanish hv r k hk (t,j)

theorem row_upper (r : Fin 2) :
    width (rows (coord d c r.succ)) (coreSet d a s) ≤ 1 := by
  obtain ⟨q,H,hv⟩ := h.central
  rw [coreSet,← width_image_eq]
  exact H.row_upper hv r

end Branch

theorem row_lost (d c i) : coord d c i = lost (!d) c (basisVec i) := by
  rw [← funext (column_lost d c (basisVec i))]
  funext j
  simp [column,table,ite_smul]

theorem basisVec_ne (i) : basisVec i ≠ 0 :=
  fun h => one_ne_zero ((basisVec_pivot i).symm.trans (congrFun h i))

namespace Branch

variable (h : Branch d a b c s)
include h

theorem tips (r) : (tip (cx d a s) (cy d a s) r).card = 2 := by
  obtain ⟨q,H,hv⟩ := h.central
  have hh := H.tail_bound hv r
  let t := tip (cx d a s) (cy d a s) r
  refine le_antisymm ?_ (H.tip_lower hv r)
  by_contra! hlt
  have hu : 9 < (tᶜ.image Subtype.val).card := by
    rw [card_image_of_injective _ Subtype.val_injective,card_compl,Fintype.card_coe,h.size]
    unfold t
    omega
  have hl := (h.scheme.cycle.global h.nine).lost_positive (!d) (basisVec_ne r.succ) hu
  rw [← row_lost,← width_image_eq] at hl
  change 0 < width (rows (fun j => nextRows (table d c) s (r,j))) (tip (cx d a s) (cy d a s) r)ᶜ at hl
  omega

theorem tip_card (r) : (tipSet d a s r).card = 2 := by
  rw [tipSet,card_image_of_injective _ Subtype.val_injective,h.tips]

theorem core_card : (coreSet d a s).card = 9 := by
  obtain ⟨q,H,hv⟩ := h.central
  rw [coreSet,card_image_of_injective _ Subtype.val_injective]
  refine le_antisymm (H.nine hv) ?_
  have hi : (centre (cx d a s))ᶜ ⊆ tip (cx d a s) (cy d a s) 0 ∪ tip (cx d a s) (cy d a s) 1 := by
    intro i hi
    obtain ⟨r,hr,_⟩ := H.hits i (mem_compl.mp hi)
    have hh : i ∈ tip (cx d a s) (cy d a s) r :=
      mem_filter.mpr ⟨mem_univ _,mem_compl.mp hi,hr⟩
    fin_cases r
    · exact mem_union_left _ hh
    exact mem_union_right _ hh
  have := (card_le_card hi).trans (card_union_le _ _)
  rw [card_compl,Fintype.card_coe,h.size,h.tips,h.tips] at this
  omega

theorem arm_card (r) : (armSet d a s r).card = 2 := by
  rw [armSet,card_image_of_injective _ Subtype.val_injective]
  obtain ⟨q,H,hv⟩ := h.central
  let X := wing (cx d a s) r
  have hd : 2 ≤ X.card := by
    refine le_trans ?_ (width_le_card (partAt (body (onSet (flat (sideRows d b)) s) q) (cx d a s) X) X)
    rw [width_exact, (H.exact_pieces hv).1 r]
    intro w hw hz
    apply H.wing_inj hv r hw
    have hh : cx d a s r * w = 0 := by
      funext i
      by_cases hi : i ∈ X
      · simp [hz i hi]
      by_cases hc : i ∈ centre (cx d a s)
      · simp [(mem_shorten.mp hw).2 i (mem_sdiff.mpr ⟨hc,hi⟩)]
      exact mul_eq_zero_of_left (not_not.mp fun ht => hc (mem_filter.mpr ⟨mem_univ _,r,ht⟩)) _
    simp [hh]
  refine le_antisymm ?_ hd
  -- Any relation among the central products must be zero on this arm.
  have he : puncture (perp (rows (nextRows (table d c) s))) X = ⊤ := by
    ext w
    simp only [Submodule.mem_top,iff_true]
    let z : s → F₂ := fun i => if h : i ∈ X then w ⟨i,h⟩ else 0
    refine ⟨z,?_,funext fun j => by simp [z,Code.restrict,j.property]⟩
    change z ∈ perp (rows (nextRows (table d c) s))
    rw [mem_perp]
    intro v hv'
    rw [dotProduct_comm]
    apply dot_zero_rows _ hv'
    intro p
    apply sum_eq_zero
    intro i _
    by_cases hi : i ∈ X
    · rw [H.vanish hv r i hi p,mul_zero]
    simp [z,hi]
  have hu := H.wing_width hv r
  have hc : puncture (perp (rows (nextRows (table d c) s))) X ≤
      puncture (body (onSet (flat (sideRows d b)) s) q) X := by
    rintro _ ⟨w,hw,rfl⟩
    have hh : restrict F₂ (centre (cx d a s)) w ∈ puncture (body (onSet (flat (sideRows d b)) s) q)
        (centre (cx d a s)) := by rw [H.coincide hv]; exact ⟨_,hw,rfl⟩
    obtain ⟨z,hz,he⟩ := mem_puncture.mp hh
    exact ⟨_,hz,funext fun j => he ⟨j,Central.wing_centre _ _ j.property⟩⟩
  have ht := (Submodule.finrank_mono hc).trans hu
  rw [he,finrank_top,finrank_pi,Fintype.card_coe] at ht
  exact ht

end Branch

def alt (r : Fin 2) : Fin 2 := r.rev

@[simp] theorem alt_ne (r) : alt r ≠ r := by fin_cases r <;> decide

@[simp] theorem alt_alt (r) : alt (alt r) = r := by fin_cases r <;> decide

theorem alt_of_ne {r t : Fin 2} (ht : t ≠ r) : t = alt r := by
  have := alt_ne r
  omega
variable {i : Fin 22}

def midBit (d a) (r : Fin 2) := coord d a r.succ 0

def armBit (d a) (r : Fin 2) := coord d a r.succ r.succ

theorem mem_core_iff : i ∈ coreSet d a s ↔ i ∈ s ∧ ∃ r, midBit d a r i ≠ 0 := by
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact ⟨j.property,(mem_filter.mp hj).2⟩
  rintro ⟨hi,hr⟩
  exact mem_image.mpr ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,hr⟩,rfl⟩

theorem mem_arm_iff {r} :
    i ∈ armSet d a s r ↔ i ∈ s ∧ midBit d a r i ≠ 0 ∧ midBit d a (alt r) i = 0 := by
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact ⟨j.property,(mem_filter.mp hj).2.1,(mem_filter.mp hj).2.2 _ (alt_ne r)⟩
  rintro ⟨hi,hr,ht⟩
  refine mem_image.mpr ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,hr,?_⟩,rfl⟩
  intro t he
  rw [alt_of_ne he]
  exact ht

theorem mem_joint_iff :
    i ∈ jointSet d a s ↔ i ∈ s ∧ ∀ r, midBit d a r i ≠ 0 := by
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact ⟨j.property,(mem_filter.mp hj).2⟩
  rintro ⟨hi,hr⟩
  exact mem_image.mpr ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,hr⟩,rfl⟩

theorem mem_tip_iff {r} :
    i ∈ tipSet d a s r ↔ i ∈ s ∧ (∀ t, midBit d a t i = 0) ∧ armBit d a r i ≠ 0 := by
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨_,hc,hr⟩ := mem_filter.mp hj
    exact ⟨j.property,fun t => not_not.mp fun ht => hc (mem_filter.mpr ⟨mem_univ _,t,ht⟩),hr⟩
  rintro ⟨hi,ht,hr⟩
  refine mem_image.mpr ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,?_,hr⟩,rfl⟩
  intro hc
  obtain ⟨t,he⟩ := (mem_filter.mp hc).2
  exact he (ht t)

abbrev arms (d a s) := armSet d a s 0 ∪ armSet d a s 1

abbrev ends (d a s) := tipSet d a s 0 ∪ tipSet d a s 1

theorem core_eq (d a s) : coreSet d a s = arms d a s ∪ jointSet d a s := by
  ext i
  simp only [mem_core_iff,arms,mem_union,mem_arm_iff,mem_joint_iff,Fin.forall_fin_two,
    Fin.exists_fin_two,show alt 0 = 1 by rfl,show alt 1 = 0 by rfl]
  tauto

theorem arm_joint_disjoint (d a s) : Disjoint (arms d a s) (jointSet d a s) := by
  apply disjoint_left.mpr
  intro i hi hj
  rcases mem_union.mp hi with hi|hi <;>
    exact (mem_joint_iff.mp hj).2 _ (mem_arm_iff.mp hi).2.2

namespace Branch

variable (h : Branch d a b c s)
include h

theorem arms_card : (arms d a s).card = 4 := by
  have hd : Disjoint (armSet d a s 0) (armSet d a s 1) :=
    disjoint_left.mpr fun _ hi hj => (mem_arm_iff.mp hj).2.1 (mem_arm_iff.mp hi).2.2
  rw [arms,card_union_of_disjoint hd,h.arm_card,h.arm_card]

theorem joint_card : (jointSet d a s).card = 5 := by
  have hh := h.core_card
  rw [core_eq,card_union_of_disjoint (arm_joint_disjoint _ _ _),h.arms_card] at hh
  omega

theorem tip_alt {r} (hi : i ∈ tipSet d a s r) : armBit d a (alt r) i = 0 := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  obtain ⟨_,hn,hr⟩ := mem_filter.mp hj
  exact not_not.mp fun ht => alt_ne r (((h.fork.patterns j).1 hn).unique ht hr)

theorem parts : s = coreSet d a s ∪ ends d a s := by
  ext i
  constructor
  · intro hi
    by_cases hc : i ∈ coreSet d a s
    · exact mem_union_left _ hc
    have hh : ∀ t, midBit d a t i = 0 :=
      fun t => not_not.mp fun ht => hc (mem_core_iff.mpr ⟨hi,t,ht⟩)
    obtain ⟨r,hr,_⟩ := (h.fork.patterns ⟨i,hi⟩).1 (fun h => hc
      (mem_image.mpr ⟨⟨i,hi⟩,h,rfl⟩))
    have ht : i ∈ tipSet d a s r := mem_tip_iff.mpr ⟨hi,hh,hr⟩
    fin_cases r
    · exact mem_union_right _ (mem_union_left _ ht)
    exact mem_union_right _ (mem_union_right _ ht)
  intro hi
  rcases mem_union.mp hi with hi|hi
  · exact (mem_core_iff.mp hi).1
  rcases mem_union.mp hi with hi|hi <;> exact (mem_tip_iff.mp hi).1

end Branch

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}

theorem Oriented.trim_lower (h : Oriented d a b c) (hs : 8 ≤ s.card) :
    2 ≤ width (plane (trim d a)) s := by
  rw [← trim_eq]
  exact h.width_two (basisVec_pivot 0) hs

theorem Oriented.trim_zero (h : Oriented d a b c)
    (hz : ∀ i ∈ s, label (trim d a) i = 0) : s.card ≤ 4 := by
  have he : s ⊆ (exterior d a (basisVec 0) 0)ᶜ := by
    intro i hi
    apply mem_compl.mpr
    intro hh
    obtain ⟨r,j,hj⟩ := (mem_filter.mp hh).2
    rw [trim_eq] at hj
    exact hj (congrFun (congrFun (hz i hi) r) j)
  exact (card_le_card he).trans (h.delete (basisVec_pivot 0)).2

theorem Oriented.zone_trim (h : Oriented d a b c) {X : Label} (hx : X ≠ 0) :
    (zone (trim d a) X).card ≤ 6 ∧
    (zone (trim d a) X).card + width (rows (zeroColumn d b)) (zone (trim d a) X)ᶜ ≤ 8 := by
  have hh := h.zone_cost (basisVec_pivot 0) hx
  dsimp only at hh
  rw [trim_eq,zero_eq] at hh
  refine ⟨?_,hh.1⟩
  by_contra! hlt
  have hv : width (rows (lost d b (basisVec 0))) (zone (trim d a) X)ᶜ ≤ 1 := by rw [zero_eq]; omega
  have he := (h.cycle.cycle.global (fun h => h.pencil_eight)).shortening (basisVec_ne _) hv
  rw [card_compl,Fintype.card_fin] at he
  omega

theorem row_alt {m : Axis → Word} (h : width (rows m) s ≤ 1) :
    ∃ l : Vec, l ≠ 0 ∧ ∀ i ∈ s, point m i = 0 ∨ point m i = l := by
  by_cases hh : ∃ i ∈ s, point m i ≠ 0
  · obtain ⟨i,hi,hn⟩ := hh
    let D := rows (fun i : s => atPos m i.val)
    have hd : finrank F₂ D ≤ 1 := (span_at m s).le.trans h
    have hu (j) (hj : j ∈ s) : point m j ∈ D := row_mem _ (⟨j,hj⟩ : s)
    exact ⟨_,hn,fun j hj => or_iff_not_imp_left.mpr fun ht => unique_word hd (hu j hj) (hu i hi) ht hn⟩
  push Not at hh
  exact ⟨_,basisVec_ne 0,fun j hj => .inl (hh j hj)⟩

namespace Branch

variable (h : Branch d a b c s)
include h

theorem row_lines : ∃ f : Fin 2 → Vec, (∀ r, f r ≠ 0) ∧
    ∀ r i, i ∈ coreSet d a s → label (trim d c) i r = 0 ∨ label (trim d c) i r = f r := by
  choose f hf he using fun r => row_alt (h.row_upper r)
  exact ⟨f,hf,he⟩

theorem core_width : width (plane (trim d c)) (coreSet d a s) = 2 := by
  refine le_antisymm ?_ (h.scheme.cycle.trim_lower (by rw [h.core_card];decide))
  obtain ⟨f,_,he⟩ := h.row_lines
  apply plane_width_two (x := ![f 0,0]) (y := ![0,f 1])
  intro i hi
  have hh (r) : ∃ t : F₂, label (trim d c) i r = t • f r := by
    rcases he r i hi with hh|hh
    · exact ⟨0,by simp [hh]⟩
    exact ⟨1,by simp [hh]⟩
  choose t ht using hh
  refine ⟨t 0,t 1,?_⟩
  funext r; fin_cases r <;> simp [ht]

theorem next_block : ∃ T, ExactBlock d c a b (basisVec 0) 0 T (coreSet d a s)ᶜ 13 := by
  refine ⟨_,h.scheme.cycle.thirteen_support (basisVec_pivot 0) ?_ ?_⟩
  · rw [card_compl,Fintype.card_fin,h.core_card]
  rw [compl_compl,trim_eq,h.core_width]

theorem arms_zero (i) (hi : i ∈ arms d a s) : label (trim d c) i = 0 := by
  funext t j
  rcases mem_union.mp hi with hi|hi <;> exact h.zero_arm _ hi t j

theorem joint_ne (i) (hi : i ∈ jointSet d a s) : label (trim d c) i ≠ 0 := by
  intro he
  have hn := h.scheme.cycle.trim_zero (s := insert i (arms d a s)) (fun k hk =>
    (mem_insert.mp hk).elim (fun h => h.symm ▸ he) (h.arms_zero k))
  rw [card_insert_of_notMem (disjoint_right.mp (arm_joint_disjoint _ _ _) hi),h.arms_card] at hn
  omega

theorem few (X) :
    ((jointSet d a s).filter fun i => label (trim d c) i = X).card ≤ 2 := by
  by_cases hx : X = 0
  · subst X
    simp [filter_eq_empty_iff.mpr (h.joint_ne)]
  let F := (jointSet d a s).filter fun i => label (trim d c) i = X
  have he : arms d a s ∪ F ⊆ zone (trim d c) X := by
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact mem_zone.mpr (.inl (h.arms_zero i hi))
    exact mem_zone.mpr (.inr (mem_filter.mp hi).2)
  have hd : Disjoint (arms d a s) F := (arm_joint_disjoint _ _ _).mono_right (filter_subset _ _)
  have := (card_le_card he).trans (h.scheme.cycle.zone_trim hx).1
  rw [card_union_of_disjoint hd,h.arms_card] at this
  change F.card ≤ 2
  omega

end Branch

/-- A ruling is silent on nine positions, with projected width at most three elsewhere. -/
def ShortNine := ∃ d a b c, ∃ (u : Vec) (p : Axis) (t : Positions), Oriented d a b c ∧ u p = (1 : F₂) ∧
  t.card = 9 ∧ width (rows (lost d b u)) t = 0 ∧ width (plane (projected d a u p)) tᶜ ≤ 3

theorem inTwo_smul {A B Z} (h : inTwo A B Z) :
    ∃ c d : F₂, Z = c • A + d • B := by
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨0,0,by simp⟩
  · exact ⟨1,0,by simp⟩
  · exact ⟨0,1,by simp⟩
  exact ⟨1,1,by simp⟩

theorem Code.EquationsOn.two {m : PlaneRows F₂ (Fin 22)} {A B}
    (h : EquationsOn m s A B) : width (plane m) sᶜ ≤ 2 :=
  plane_width_two (x := A) (y := B) fun i hi => inTwo_smul (h i (mem_compl.mp hi))

theorem Code.EquationsOn.three {m : PlaneRows F₂ (Fin 22)} {A B Z} {t : Positions}
    (h : EquationsOn m s A B) (he : ∀ i ∈ s, i ∉ t → inTwo A B (label m i + Z)) :
    width (plane m) tᶜ ≤ 3 := by
  let M : Axis → ShortIndex → F₂ := ![Function.uncurry A,Function.uncurry B,Function.uncurry Z]
  refine le_trans (width_by_columns (flat m) tᶜ (D := rows M) ?_) (rows_card M)
  intro i hi
  have hh : ∃ c d e : F₂, label m i = c • A + d • B + e • Z := by
    by_cases hs : i ∈ s
    · obtain ⟨c,d,h1⟩ := inTwo_smul (he i hs (mem_compl.mp hi))
      exact ⟨c,d,1,by rw [← h1,one_smul,add_assoc,ZModModule.add_self,add_zero]⟩
    obtain ⟨c,d,h1⟩ := inTwo_smul (h i hs)
    exact ⟨c,d,0,by simp [h1]⟩
  obtain ⟨c,d,e,h1⟩ := hh
  have hz : (fun j => flat m j i) = c • M 0 + d • M 1 + e • M 2 :=
    funext fun j => congrFun (congrFun h1 j.1) j.2
  rw [hz]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (row_mem _ _))
    (Submodule.smul_mem _ _ (row_mem _ _))) (Submodule.smul_mem _ _ (row_mem _ _))

theorem Oriented.at_zero (h : Oriented d a b c) (hs : s.card = 13)
    (he : EquationsOn (trim d a) s (bitLabel 4) (bitLabel 16)) :
    ∃ T, ExactBlock d a b c (basisVec 0) 0 T s 13 :=
  ⟨_,h.thirteen_support (basisVec_pivot 0) hs (by rw [trim_eq];exact he.two)⟩

theorem Oriented.make_branch (h : Oriented d a b c) (hb : NineBound) (hn : ¬ShortNine)
    (hs : s.card = 13) (he : EquationsOn (trim d a) s (bitLabel 4) (bitLabel 16)) :
    Branch d a b c s := by
  refine ⟨h,hb,hs,he,?_⟩
  obtain ⟨_,H⟩ := h.at_zero hs he
  have hw := (H.thirteen rfl).1
  let t := s ∩ silent b (rulingSpace d (basisVec 0))
  have ht := card_le_card (inter_subset_right (s₁ := s) (s₂ := silent b (rulingSpace d (basisVec 0))))
  have hu : t.card ≤ 9 := ht.trans (h.cycle.cycle.global hb _ ⟨d,_,basisVec_ne _,rfl⟩)
  have hz : width (rows (lost d b (basisVec 0))) t = 0 := lost_zero_width.mpr inter_subset_right
  rw [zero_eq] at hw
  obtain ⟨l,hl,hf⟩ := row_alt hw.le
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hl
  have hv (i) (hi : i ∈ s) (hit : i ∉ t) : (⟨i,hi⟩ : s) ∈ support (restrict F₂ s (zeroColumn d b k)) := by
    apply mem_support.mpr
    rcases hf i hi with hh|hh
    · exfalso
      apply hit
      apply mem_inter.mpr
      refine ⟨hi,?_⟩
      rw [← compl_compl (silent _ _),← moving_eq,movingSet,compl_compl,zero_eq]
      exact mem_group.mpr hh
    exact (congrFun hh k).trans_ne hk
  obtain ⟨j,hj,h1⟩ : ∃ j ∈ s, j ∉ t := by
    by_contra! hh
    have := card_le_card (show s ⊆ t from hh)
    omega
  refine ⟨k,fun hm => ?_⟩
  have hw' : width (plane (projected d a (basisVec 0) 0)) tᶜ ≤ 3 := by
    rw [trim_eq]
    apply he.three (Z := label (trim d a) j)
    intro i hi hit
    apply axes_iff.mpr
    intro r
    obtain ⟨h2,h3⟩ := hm _ (hv i hi hit) _ (hv j hj h1) r
    change midBit d a r i = midBit d a r j at h2
    change armBit d a r i = armBit d a r j at h3
    change midBit d a r i + midBit d a r j = 0 ∧ armBit d a r i + armBit d a r j = 0
    simp [h2,h3,CharTwo.add_self_eq_zero]
  have hc : t.card = 9 := by
    by_contra hh
    have := h.width_floor (basisVec_pivot 0) (h.global fun h => h.block_nine)
      (s := tᶜ) (by rw [card_compl,Fintype.card_fin];omega)
    omega
  exact hn ⟨_,_,_,_,_,_,_,h,basisVec_pivot 0,hc,hz,hw'⟩

end Lemmata.MatmulRank23.Binary
