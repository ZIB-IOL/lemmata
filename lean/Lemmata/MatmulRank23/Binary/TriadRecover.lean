module

public import Lemmata.MatmulRank23.Binary.BendCancel
public import Lemmata.MatmulRank23.Binary.TenOnly

@[expose] public section

/-!
# Recovery from a private triple

For a private exterior triangle, restrict the output tests vanishing there to the inside.
The orthogonal code has dimension at most three and admits a recovery formula.
-/

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}
variable {i j k l : Axis} {p₁ p₂ o : ↥s} {X Y : Label} {x y t : Vec}

/-- Use the short direction of test `j` in column `i`. -/
abbrev crossTest (i j) := simpleLabel (dir j) (basisVec i)
abbrev crossBit (d a s) (i j) := here d a s (crossTest i j)

/-- Inside word of the prescribed test in column `i`. -/
abbrev pin (d a s i) := here d a s (leg i)

/-- Inside support of the prescribed test in column `i`. -/
abbrev pads (d a s i) := support (pin d a s i)
abbrev inVec (d b s i) := onSet (probe (sideRows d b) (normal i)) s

/-- Input vector read in the short direction perpendicular to `dir i` at an inside position. -/
abbrev shortAt (d b s i) := vectorAt (inVec d b s i)
abbrev outAt (d c s i) := vectorAt (localRow d c s i)

/-- The prescribed test in column `i` is tight, meaning the preceding labels are aligned
on its support. -/
abbrev Straight (d a b i) := Tight (sideRows d b) (zeroColumn d b) i (atomWord d a i)
abbrev Clean (d a b) := ∀ i, Straight d a b i

structure Three (i j k : Axis) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

theorem Three.rotate (H : Three i j k) : Three j k i := ⟨H.jk,H.ij.symm,H.ik.symm⟩
theorem Three.swap (H : Three i j k) : Three i k j := ⟨H.ik,H.ij,H.jk.symm⟩

theorem other_axis (hij : i ≠ j) : ∃ k, Three i j k := by
  obtain ⟨k,hi,hj⟩ := (show ∀ i j : Axis, ∃ k, i ≠ k ∧ j ≠ k by decide) i j
  exact ⟨_,hij,hi,hj⟩

theorem Three.cases (H : Three i j k) (t : Axis) : t = i ∨ t = j ∨ t = k := by
  obtain ⟨h1,h2,h3⟩ := H
  revert i j k t;decide

theorem Three.dirs_add (H : Three i j k) : dir i + dir j = dir k := by
  obtain ⟨h1,h2,h3⟩ := H
  revert i j k;decide

theorem Three.normals_add (H : Three i j k) : normal i + normal j = normal k := by
  obtain ⟨h1,h2,h3⟩ := H
  revert i j k;decide

theorem Three.short_add (H : Three i j k) (d b s p) :
    shortAt d b s i p + shortAt d b s j p = shortAt d b s k p := by
  funext t
  change probe (sideRows d b) (normal i) t p.val + probe (sideRows d b) (normal j) t p.val =
    probe (sideRows d b) (normal k) t p.val
  simp [← H.normals_add,probe,add_smul,sum_add_distrib]

theorem Three.cross_add (H : Three i j k) (d a s) :
    crossBit d a s i j + crossBit d a s i k = pin d a s i := by
  have he : crossTest i j + crossTest i k = leg i := by
    funext r l
    simp only [Pi.add_apply,leg,crossTest,simpleLabel,← H.rotate.dirs_add,add_mul]
  simp [pin,crossBit,here,← map_add,he]

theorem cross_other (d a s) (hij : i ≠ j) :
    shadow d a s (crossTest i j) = digit d a s i ∨
    shadow d a s (crossTest i j) = digit d a s i + shadow d a s (leg i) := by
  have he : crossTest i j = liftTest i ∨ crossTest i j = liftTest i + leg i := by
    revert i j;decide
  rcases he with he|he
  · exact .inl (congrArg _ he)
  rw [he,shadow_add]
  exact .inr rfl

namespace Tripod

variable (h : Tripod d a b c s)
include h

theorem shadow_leg (i) : shadow d a s (leg i) = 0 := by
  funext k
  exact h.on_atom i k.val (mem_compl.mp k.property)

theorem cross (hij : i ≠ j) : shadow d a s (crossTest i j) = digit d a s i := by
  rcases cross_other d a s hij with he|he
  · exact he
  rw [he,h.shadow_leg,add_zero]

theorem local_pads (i) : (pads d a s i).image Subtype.val = atomSet d a i := by
  ext k
  constructor
  · intro hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    exact mem_support.mpr (by simpa only [pads,mem_support] using! hj)
  intro hk
  exact mem_image.mpr ⟨⟨k,h.sub _ hk⟩,mem_support.mpr (by simpa only [atomSet,mem_support] using! hk),rfl⟩

theorem pad_count (i) : (pads d a s i).card = (atomSet d a i).card := by
  rw [← h.local_pads,card_image_of_injective _ Subtype.val_injective]

theorem floor (i) : 3 ≤ (pads d a s i).card := (h.atom_min i).trans (h.pad_count i).ge

theorem one_loose (hij : i ≠ j) : Straight d a b i ∨ Straight d a b j := by
  have H := h.scheme.one_defect (basisVec_pivot 0) h.small h.full hij
    (f := basisVec i) (g := basisVec j) (by rw [trim_eq];rfl) (by rw [trim_eq];rfl)
    (h.on_atom _) (h.on_atom _)
  rw [sideRows_eq,zero_eq] at H
  exact H

theorem pure_iff (i) : Straight d a b i ↔ ∀ p ∈ pads d a s i, shortAt d b s i p = 0 := by
  constructor
  · intro ht p hp
    funext j
    exact ht p.val (by simpa only [pads,mem_support] using! hp) (.inl j)
  intro hh k hk r
  have hm := mem_support.mpr hk
  let p : ↥s := ⟨k,h.sub i hm⟩
  have hp : p ∈ pads d a s i := mem_support.mpr hk
  cases r with
  | inl j => exact congrFun (hh p hp) j
  | inr j => exact h.off _ p.property j

theorem nonzero_input (p : ↥s) (hij : i ≠ j) (hi : shortAt d b s i p = 0) : shortAt d b s j p ≠ 0 := by
  intro hj
  obtain ⟨r,hr⟩ := input_ne (basisVec_pivot 0) d (h.scheme.cycle.cycle.nonzero p.val)
  rw [zero_eq,sideRows_eq] at hr
  rcases r with ⟨r,k⟩|k
  · apply hr
    let u : Pair := fun l => sideRows d b l k p.val
    have hu (i) : normal i ⬝ᵥ u = shortAt d b s i p k := by
      change _ = probe (sideRows d b) (normal i) k p.val
      simp [probe,dotProduct,u]
    have hz : u = 0 := (by decide : ∀ i j : Axis, i ≠ j → ∀ u : Pair, normal i ⬝ᵥ u = 0 →
      normal j ⬝ᵥ u = 0 → u = 0) i j hij u ((hu i).trans (congrFun hi _)) ((hu j).trans (congrFun hj _))
    exact congrFun hz r
  exact hr (h.off _ p.property k)

theorem disjoint (hij : i ≠ j) (hi : Straight d a b i) (hj : Straight d a b j) :
    Disjoint (pads d a s i) (pads d a s j) :=
  disjoint_left.mpr fun p hp hq => h.nonzero_input p hij ((h.pure_iff _).mp hi p hp)
    ((h.pure_iff _).mp hj p hq)

theorem cold_dim : finrank F₂ (cold d c s) = 1 := by
  have hh := perp_dim (rows (localN d c s))
  have hl := rows_card (localN d c s)
  have he := h.full
  rw [show Fintype.card (Axis × Axis) = 9 by decide] at hl
  rw [Fintype.card_coe,h.ten] at hh
  unfold cold localN
  unfold localN at hh hl
  rw [width,← rows_onSet] at he
  omega

end Tripod

noncomputable abbrev pulse (d b s r t) := readRow (inVec d b s r) t
noncomputable abbrev beamIn (d a b s X r t) := here d a s X * pulse d b s r t
noncomputable abbrev beamOut (d a b s X r t) :=
  shadow d a s X * readRow (probe (outerB d b s) (normal r)) t

@[simp] theorem pulse_apply (d b s r t p) : pulse d b s r t p = t ⬝ᵥ shortAt d b s r p := by
  simp [pulse,readRow,Finset.sum_apply,dotProduct,shortAt,vectorAt]

theorem apply_cross (i j k l) : applyLabel (normal k) (crossTest i j) l =
    if k ≠ j ∧ i = l then 1 else 0 := by
  revert i j k l;decide

theorem apply_leg (i j l) : applyLabel (normal j) (leg i) l = if i ≠ j ∧ i = l then 1 else 0 := by
  revert i j l;decide

theorem Inside.axis_scan (h : Inside d a b c s) (X : Label) (r) (t x : Vec) :
    outerScan d c s (beamOut d a b s X r t) x =
      (t ⬝ᵥ x) • applyLabel (normal r) X + innerScan d c s (beamIn d a b s X r t) x := by
  let m := probe (sideRows d b) (normal r)
  have he : probe (outerB d b s) (normal r) = onSet m sᶜ := by
    funext j
    simp [m,outerB,probe,onSet]
  have hw : Code.scan (table d c) (shade (trim d a) X * readRow m t) x =
      (t ⬝ᵥ x) • applyLabel (normal r) X := by
    funext i
    rw [scan_project]
    have hh (k) : (shade (trim d a) X * readRow m t) ⬝ᵥ table d c (i,k) =
        t k * applyLabel (normal r) X i := by
      simp [readRow,Finset.mul_sum,sum_dotProduct,smul_dotProduct,m,h.scheme.priced_zero.slice.probe_read,
        mul_ite]
    simp only [hh,Pi.smul_apply,smul_eq_mul]
    rw [dotProduct_comm t x]
    simp [dotProduct,Finset.sum_mul,mul_assoc]
  have hv := scan_split (table d c) (shade (trim d a) X * readRow m t) s x
  rw [hw] at hv
  unfold outerScan innerScan outerN localN beamIn beamOut pulse inVec shadow here
  rw [he,read_restrict,read_restrict,← hv]
  have ht (u : Positions) : restrict F₂ u (shade (trim d a) X) * restrict F₂ u (readRow m t) =
      restrict F₂ u (shade (trim d a) X * readRow m t) := rfl
  rw [ht,ht,add_assoc,ZModModule.add_self,add_zero]

namespace Tripod

variable (h : Tripod d a b c s)
include h

theorem dual (i j r l m) :
    (pin d a s i * inVec d b s j r) ⬝ᵥ localRow d c s l m =
      if i ≠ j ∧ i = l ∧ r = m then 1 else 0 := by
  rw [pin,here,inVec,localRow,onSet,onSet,Function.comp_apply,Function.comp_apply,
    restricted_triple (x := shade (trim d a) (leg i)) (h.on_atom i)]
  have he := h.scheme.priced_zero.slice.probe_read (leg i) (normal j) r l m
  rw [apply_leg] at he
  by_cases hj : r = m <;> simpa [hj] using! he

theorem dual_t (i j t l m) :
    (pin d a s i * pulse d b s j t) ⬝ᵥ localRow d c s l m =
      if i ≠ j ∧ i = l then t m else 0 := by
  simp [pulse,readRow,Finset.mul_sum,sum_dotProduct,smul_dotProduct,h.dual,ite_and,mul_ite,
    Finset.sum_ite_irrel]

end Tripod

/-- The exterior word in column `i` is private to the group at `x` and has weight three. -/
structure Triad (d : Bool) (a b c : Labels) (s : Positions) (i : Axis) (x : Vec) : Prop
    extends Tripod d a b c s where
  privateWord : AtPoint d a b s x (digit d a s i)
  weight : (support (digit d a s i)).card = 3

noncomputable def stripAt (d a s i) := (support (digit d a s i)).image Subtype.val

/-- Restrict output tests vanishing on the exterior triple to the inside, then take
the orthogonal complement. This auxiliary space has dimension at most three. -/
noncomputable def screen (d a c s i) :=
  perp (puncture (shorten (rows (table d c)) (stripAt d a s i)) s)

namespace Triad

variable (h : Triad d a b c s i x)
include h

theorem own (hij : i ≠ j) : PrivateAt d a b s x (crossTest i j) := by
  unfold PrivateAt
  rw [h.cross hij]
  exact h.privateWord

theorem strip_cost : width (rows (table d c)) (stripAt d a s i) ≤ 2 := by
  have hh := (h.twelve h.ten).cost h.privateWord
  rw [h.weight] at hh
  refine (width_image _ _ _).trans ?_
  rw [← rows_onSet]
  exact (show width (rows (outerN d c s)) (support (digit d a s i)) ≤ 2 by omega)

theorem small_screen : finrank F₂ (screen d a c s i) ≤ 3 := by
  let t := stripAt d a s i
  let n := rows (table d c)
  have he := h.full.trans (width_mono n (subset_union_left (s₂ := t)))
  rw [width_gain _ (subset_union_right (s₁ := s))] at he
  have ht := width_mono (shorten n t) (show (s ∪ t) \ t ⊆ s by
    intro k hk
    exact (mem_union.mp (mem_sdiff.mp hk).1).resolve_right (mem_sdiff.mp hk).2)
  have hw : width n t ≤ 2 := h.strip_cost
  have hl : 7 ≤ width (shorten n t) s := by omega
  have hp := perp_dim (puncture (shorten n t) s)
  rw [Fintype.card_coe,h.ten] at hp
  change finrank F₂ (perp (puncture (shorten n t) s)) ≤ 3
  unfold width at hl
  omega

theorem cross_screen (hij : i ≠ j) (r) :
    crossBit d a s i j * inVec d b s j r ∈ screen d a c s i := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := hu
  let w := shade (trim d a) (crossTest i j) * probe (sideRows d b) (normal j) r
  change restrict F₂ s v ⬝ᵥ restrict F₂ s w = 0
  have hh : w ∈ perp (rows (table d c)) :=
    h.scheme.priced_zero.slice.transverse (i := j) (f := basisVec i) (.inl r)
  rw [restricted_dot,sum_subset (subset_univ _) (by
    intro p _ hp
    by_cases hz : shade (trim d a) (crossTest i j) p = 0
    · simp [w,hz]
    have ht : p ∈ stripAt d a s i := by
      refine mem_image.mpr ⟨⟨p,mem_compl.mpr hp⟩,mem_support.mpr ?_,rfl⟩
      rw [← h.cross hij]
      exact hz
    simp [(mem_shorten.mp hv).2 p ht])]
  exact mem_perp.mp hh _ (mem_shorten.mp hv).1

omit h in
theorem cold_screen : cold d c s ≤ screen d a c s i := by
  unfold cold localN
  rw [rows_onSet]
  exact perp_anti (Submodule.map_mono (show shorten _ _ ≤ _ from fun _ hw => (mem_shorten.mp hw).1))

end Triad

noncomputable def splice (d a b s i j k) (r) :=
  crossBit d a s i j * inVec d b s j r + crossBit d a s i k * inVec d b s k r

theorem Tripod.equal_on (h : Tripod d a b c s) (H : Three i j k)
    (ht : Straight d a b i) (hp : p₁ ∈ pads d a s i) : shortAt d b s j p₁ = shortAt d b s k p₁ := by
  rw [← H.short_add,(h.pure_iff _).mp ht _ hp,zero_add]

theorem splice_at (H : Three i j k) (d a b s r p) :
    splice d a b s i j k r p = pin d a s i p * inVec d b s j r p +
      crossBit d a s i k p * inVec d b s i r p := by
  have he : inVec d b s i r p + inVec d b s j r p = inVec d b s k r p :=
    congrFun (H.short_add d b s p) r
  simp only [splice,Pi.add_apply,Pi.mul_apply,← he,← H.cross_add,add_mul,mul_add]
  rw [add_assoc,add_comm (crossBit d a s i k p * inVec d b s i r p)]

theorem pin_one (hp : p₁ ∈ pads d a s i) : pin d a s i p₁ = 1 :=
  (bits _).resolve_left (mem_support.mp hp)

theorem pin_zero (hp : p₁ ∉ pads d a s i) : pin d a s i p₁ = 0 := by simpa [pads] using hp

namespace Triad

variable (h : Triad d a b c s i x)
include h

theorem splice_dual (H : Three i j k) (ht : Straight d a b i) (r l) :
    (pin d a s i * localRow d c s i r) ⬝ᵥ splice d a b s i j k l = if r = l then 1 else 0 := by
  have hh : (pin d a s i * inVec d b s j l) ⬝ᵥ localRow d c s i r = if r = l then 1 else 0 := by
    simp [h.dual,H.ij,eq_comm]
  rw [← hh]
  apply sum_congr rfl
  intro p _
  rw [splice_at H]
  by_cases hp : p ∈ pads d a s i
  · have he : inVec d b s i l p = 0 := congrFun ((h.pure_iff i).mp ht _ hp) l
    simp [he,pin_one hp,mul_comm]
  simp [pin_zero hp]

theorem splice_rows (H : Three i j k) (ht : Straight d a b i) :
    rows (splice d a b s i j k) = screen d a c s i := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨r,rfl⟩
    exact Submodule.add_mem _ (h.cross_screen H.ij r) (h.cross_screen H.ik r)
  rw [dual_dim (h.splice_dual H ht)]
  exact h.small_screen

theorem recover (H : Three i j k) (ht : Straight d a b i) {w} (hw : w ∈ screen d a c s i) (p) :
    w p = ∑ r, ((pin d a s i * localRow d c s i r) ⬝ᵥ w) * splice d a b s i j k r p := by
  rw [← h.splice_rows H ht] at hw
  obtain ⟨f,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hw
  simp only [dual_eval (h.splice_dual H ht) f,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

end Triad

noncomputable abbrev tone (d c s i x) := readRow (localRow d c s i) x
noncomputable abbrev wave (d b c s i t x) := pulse d b s i t * tone d c s i x

@[simp] theorem tone_apply (d c s i x p) : tone d c s i x p = x ⬝ᵥ outAt d c s i p := by
  simp [tone,readRow,Finset.sum_apply,dotProduct,outAt,vectorAt]

theorem inner_value (d a b c s X i t x l) :
    innerScan d c s (beamIn d a b s X i t) x l = here d a s X ⬝ᵥ
      (pulse d b s i t * tone d c s l x) := by
  rw [innerScan,Code.scan]
  apply sum_congr rfl
  intro p _
  rw [rect_basis]
  simp [beamIn,tone,readRow,Finset.sum_apply,localN,onSet,table,localRow,mul_assoc]

theorem Inside.axis_entry (h : Inside d a b c s) (X i t x l) :
    outerScan d c s (beamOut d a b s X i t) x l =
      (t ⬝ᵥ x) * applyLabel (normal i) X l +
      here d a s X ⬝ᵥ (pulse d b s i t * tone d c s l x) := by
  rw [h.axis_scan,Pi.add_apply,Pi.smul_apply,smul_eq_mul,inner_value]

namespace Tripod

variable (h : Tripod d a b c s)
include h

theorem quiet_point {w} (hx : AtPoint d a b s x w) (hc : 4 ≤ (support w).card)
    (hy : PrivateAt d a b s y X) (hn : x ≠ y) (i t) :
    outerScan d c s (beamOut d a b s X i t) x = 0 := by
  funext l
  apply sum_eq_zero
  intro p _
  by_cases hp : p ∈ group (outerQ d b s) x
  · exact mul_eq_zero_of_left (ExteriorTen.LocalWord.away hy hn _ _ hp) _
  exact mul_eq_zero_of_right _ ((h.twelve h.ten).point_kills hx hc _ _ hp)

theorem remote_read {w} (hx : AtPoint d a b s x w) (hc : 4 ≤ (support w).card)
    (hy : PrivateAt d a b s y X) (hn : x ≠ y) (i t l) :
    here d a s X ⬝ᵥ (pulse d b s i t * tone d c s l x) =
      (t ⬝ᵥ x) * applyLabel (normal i) X l := by
  have hh := congrFun (h.quiet_point hx hc hy hn i t) l
  rw [h.axis_entry] at hh
  exact add_left_cancel (hh.trans (CharTwo.add_self_eq_zero _).symm)

theorem remote_digit {w} (hx : AtPoint d a b s x w) (hc : 4 ≤ (support w).card)
    (hy : PrivateAt d a b s y X) (hn : x ≠ y) (i t) :
    here d a s X ⬝ᵥ wave d b c s i t x = (t ⬝ᵥ x) * coordBit X i :=
  h.remote_read hx hc hy hn _ _ _

theorem dual_pad (hij : i ≠ j) (r m) :
    onSet (inVec d b s j) (pads d a s i) r ⬝ᵥ onSet (localRow d c s i) (pads d a s i) m =
      if r = m then 1 else 0 := by
  rw [onSet,onSet,Function.comp_apply,Function.comp_apply,restricted_dot]
  have hh := h.dual i j r i m
  rw [show (pin d a s i * inVec d b s j r) ⬝ᵥ localRow d c s i m =
    (inVec d b s j r * localRow d c s i m) ⬝ᵥ pin d a s i by simp only [dotProduct,Pi.mul_apply,mul_comm,mul_assoc],
    support_dot] at hh
  simpa [hij,pads] using hh

theorem pad_width (hij : i ≠ j) : width (rows (inVec d b s j)) (pads d a s i) = 3 := by
  have hd (m r) : onSet (localRow d c s i) (pads d a s i) m ⬝ᵥ onSet (inVec d b s j) (pads d a s i) r =
      if m = r then 1 else 0 := by rw [dotProduct_comm,h.dual_pad hij];simp [eq_comm]
  rw [width,← rows_onSet,dual_dim hd];rfl

theorem pad_tone (hik : i ≠ k) (x) :
    restrict F₂ (pads d a s i) (tone d c s k x) ∈ perp (puncture (rows (inVec d b s j)) (pads d a s i)) := by
  rw [← rows_onSet,mem_perp]
  intro q hq
  rw [dotProduct_comm]
  apply dot_zero_rows _ hq
  intro r
  rw [dotProduct_comm,onSet,Function.comp_apply,restricted_dot]
  have hh : (inVec d b s j r * tone d c s k x) ⬝ᵥ pin d a s i = 0 := by
    rw [show (inVec d b s j r * tone d c s k x) ⬝ᵥ pin d a s i =
      (pin d a s i * inVec d b s j r) ⬝ᵥ tone d c s k x by simp only [dotProduct,Pi.mul_apply,mul_comm,mul_assoc]]
    simp [tone,readRow,dotProduct_sum,dotProduct_smul,h.dual,hik]
  rw [support_dot] at hh
  exact hh

end Tripod

end Lemmata.MatmulRank23.Binary
