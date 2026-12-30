module

public import Lemmata.MatmulRank23.Binary.TriadRecover

@[expose] public section

/-!
# At least one test fails tightness

Three tight tests would have disjoint supports. Analyze the one spare position and the case
of one support of size four.
-/

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}
variable {i j k l : Axis} {p₁ p₂ o : ↥s} {X Y : Label} {x y t : Vec}

theorem Tripod.off_tone (h : Tripod d a b c s) (hc : (pads d a s i).card = 3)
    (hp : p₁ ∈ pads d a s i) (hij : i ≠ j) (x) : tone d c s j x p₁ = 0 := by
  have he := h.pad_tone (j := j) hij x
  have hh := perp_dim (puncture (rows (inVec d b s j)) (pads d a s i))
  have hl := h.pad_width hij
  rw [Fintype.card_coe,hc] at hh
  unfold width at hl
  have hu : perp (puncture (rows (inVec d b s j)) (pads d a s i)) = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  rw [hu,Submodule.mem_bot] at he
  exact congrFun he ⟨_,hp⟩

theorem Tripod.off_output (h : Tripod d a b c s) (hc : (pads d a s i).card = 3)
    (hp : p₁ ∈ pads d a s i) (hij : i ≠ j) : outAt d c s j p₁ = 0 := by
  funext k
  simpa [basisVec] using h.off_tone hc hp hij (basisVec k)

theorem Tripod.single_quiet (h : Tripod d a b c s) (ht : Straight d a b i)
    (hc : (pads d a s i).card = 3) (hp : p₁ ∈ pads d a s i) (j t x) : wave d b c s j t x p₁ = 0 := by
  by_cases hij : i = j
  · subst j
    simp [wave,(h.pure_iff _).mp ht _ hp]
  exact mul_eq_zero_of_right _ (h.off_tone hc hp hij x)

/-- The case in which all three prescribed tests are tight. -/
structure AlignedTripod (d : Bool) (a b c : Labels) (s : Positions) : Prop
    extends Tripod d a b c s where
  straight : Clean d a b

def padUnion (d a s) (i j k : Axis) := pads d a s i ∪ pads d a s j ∪ pads d a s k

theorem two_axes (i : Axis) : ∃ j k, Three i j k := by
  obtain ⟨j,hj⟩ := (show ∀ i : Axis, ∃ j, i ≠ j by decide) i
  obtain ⟨k,hh⟩ := other_axis hj
  exact ⟨j,k,hh⟩

namespace AlignedTripod

variable (h : AlignedTripod d a b c s)
include h

theorem total (H : Three i j k) : (padUnion d a s i j k).card =
    (pads d a s i).card + (pads d a s j).card + (pads d a s k).card := by
  have hd {l m} (hn : l ≠ m) := h.disjoint hn (h.straight _) (h.straight _)
  rw [padUnion,card_union_of_disjoint (disjoint_union_left.mpr ⟨hd H.ik,hd H.jk⟩),
    card_union_of_disjoint (hd H.ij)]

theorem rest (H : Three i j k) (hc : 4 ≤ (pads d a s i).card) :
    (pads d a s i).card = 4 ∧ (pads d a s j).card = 3 ∧ (pads d a s k).card = 3 ∧
    padUnion d a s i j k = univ := by
  have ht := card_le_univ (padUnion d a s i j k)
  rw [Fintype.card_coe,h.ten,h.total H] at ht
  have := h.floor j
  have := h.floor k
  refine ⟨by omega,by omega,by omega,eq_of_subset_of_card_le (subset_univ _) ?_⟩
  rw [card_univ,Fintype.card_coe,h.ten,h.total H]
  omega

theorem small_wave (H : Three i j k) (hc : 4 ≤ (pads d a s i).card) (l t x) :
    SupportedOn (pads d a s i) (wave d b c s l t x) := by
  obtain ⟨_,hj,hk,he⟩ := h.rest H hc
  intro p hp
  have hh : p ∈ padUnion d a s i j k := by rw [he];exact mem_univ _
  rcases mem_union.mp hh with hu|hu
  · exact h.single_quiet (h.straight _) hj ((mem_union.mp hu).resolve_left hp) _ _ _
  exact h.single_quiet (h.straight _) hk hu _ _ _

theorem full_wave (hc : 4 ≤ (pads d a s i).card) (hn : wave d b c s j t x ≠ 0) : i ≠ j := by
  obtain ⟨j',k,H⟩ := two_axes i
  rintro rfl
  apply hn
  funext p
  by_cases hp : p ∈ pads d a s i
  · simp [wave,(h.pure_iff _).mp (h.straight _) _ hp]
  exact h.small_wave H hc _ _ _ p hp

theorem wave_equal_four (hc : 4 ≤ (pads d a s i).card)
    (hj : wave d b c s j t x ≠ 0) (hk : wave d b c s k t x ≠ 0) :
    wave d b c s j t x = wave d b c s k t x := by
  by_cases he : j = k
  · rw [he]
  have H : Three i j k := ⟨h.full_wave hc hj,h.full_wave hc hk,he⟩
  have hh := perp_dim (puncture (rows (inVec d b s j)) (pads d a s i))
  have hl := h.pad_width H.ij
  rw [Fintype.card_coe,(h.rest H hc).1] at hh
  unfold width at hl
  have hn {l} (ho : wave d b c s l t x ≠ 0) :
      restrict F₂ (pads d a s i) (tone d c s l x) ≠ 0 := by
    intro ht
    apply ho
    funext p
    by_cases hp : p ∈ pads d a s i
    · exact mul_eq_zero_of_right _ (congrFun ht ⟨p,hp⟩)
    exact h.small_wave H hc _ _ _ p hp
  have hf := unique_word (by omega) (h.pad_tone (j := j) H.ij x) (h.pad_tone (j := j) H.ik x) (hn hj) (hn hk)
  funext p
  by_cases hp : p ∈ pads d a s i
  · have hh : tone d c s j x p = tone d c s k x p := congrFun hf ⟨p,hp⟩
    rw [wave,wave,Pi.mul_apply,Pi.mul_apply,hh,pulse_apply,pulse_apply,h.equal_on H (h.straight _) hp]
  rw [h.small_wave H hc j t x p hp,h.small_wave H hc k t x p hp]

theorem spare (hc : ∀ i, (pads d a s i).card = 3) :
    ∃ o : ↥s, (∀ i, o ∉ pads d a s i) ∧ ∀ p : ↥s, p ≠ o → ∃ i, p ∈ pads d a s i := by
  have ht : Three 0 1 2 := ⟨by decide,by decide,by decide⟩
  have hh : (padUnion d a s 0 1 2)ᶜ.card = 1 := by rw [card_compl,Fintype.card_coe,h.ten,h.total ht,hc,hc,hc]
  obtain ⟨o,ho⟩ := card_eq_one.mp hh
  refine ⟨o,?_,?_⟩
  · have hn := mem_compl.mp (show o ∈ (padUnion d a s 0 1 2)ᶜ by simp [ho])
    simp only [padUnion,mem_union,not_or] at hn
    intro i
    fin_cases i
    · exact hn.1.1
    · exact hn.1.2
    exact hn.2
  intro p hp
  have hm := notMem_compl.mp (show p ∉ (padUnion d a s 0 1 2)ᶜ by simp [ho,hp])
  rcases mem_union.mp hm with he|he
  · rcases mem_union.mp he with hi|hi <;> exact ⟨_,hi⟩
  exact ⟨_,he⟩

theorem wave_equal (hj : wave d b c s j t x ≠ 0) (hk : wave d b c s k t x ≠ 0) :
    wave d b c s j t x = wave d b c s k t x := by
  by_cases hc : ∃ i, 4 ≤ (pads d a s i).card
  · obtain ⟨_,hi⟩ := hc;exact h.wave_equal_four hi hj hk
  push Not at hc
  have hl (i) := Nat.le_antisymm (Nat.le_of_lt_succ (hc i)) (h.floor i)
  obtain ⟨o,_,ho⟩ := h.spare hl
  have he (r) (p) (hp : p ≠ o) : wave d b c s r t x p = 0 := by
    obtain ⟨i,hi⟩ := ho p hp
    exact h.single_quiet (h.straight i) (hl i) hi r t x
  have hn {r} (hr : wave d b c s r t x ≠ 0) : wave d b c s r t x o = 1 := by
    apply (bits _).resolve_left
    intro hz
    exact hr (funext fun p => by by_cases hp : p = o <;> simp [hp,hz,he])
  funext p
  by_cases hp : p = o
  · rw [hp,hn hj,hn hk]
  rw [he j p hp,he k p hp]

end AlignedTripod

namespace Tripod

variable (h : Tripod d a b c s)
include h

theorem shadow_expand (X) : shadow d a s X = ∑ i, coordBit X i • digit d a s i := h.expand X

theorem coord_recover (he : shadow d a s X = shadow d a s Y) (i) :
    coordBit X i = coordBit Y i := by
  rw [h.shadow_expand,h.shadow_expand] at he
  exact Fintype.linearIndependent_iffₛ.mp h.independent _ _ he i

theorem shadow_nz (hn : shadow d a s X ≠ 0) : ∃ i, coordBit X i = 1 := by
  by_contra! hh
  have he (i) := (bits _).resolve_right (hh i)
  apply hn
  rw [h.shadow_expand]
  simp [he]

theorem private_hit (i : Axis) : ∃ y X, PrivateAt d a b s y X ∧ coordBit X i = 1 := by
  by_contra! hh
  have he := h.private_span h.ten (P := fun X => coordBit X i = 0)
    (fun X hx => by
      have hh := h.coord_recover (Y := 0) (hx.trans (by simp [shadow])) i
      simpa [coordBit] using hh)
    (by intro X Y hx hy;unfold coordBit at *;simp only [Pi.add_apply,mul_add,sum_add_distrib,hx,hy,zero_add])
    (fun x X hx => (bits _).resolve_right (hh x X hx)) (liftTest i)
  simp [coord_lift] at he

theorem triad_of_hit (hy : PrivateAt d a b s y X)
    (hc : (support (shadow d a s X)).card = 3) (hi : coordBit X i = 1) : Triad d a b c s i y := by
  obtain ⟨j,hj⟩ := h.unit_word hy.mem (by rw [hc,h.ten])
  have he := h.coord_recover (Y := liftTest j) hj i
  rw [coord_lift,hi] at he
  have hj' : j = i := by by_contra ht;simp [ht] at he
  subst j
  exact ⟨h,hj ▸ hy,hj ▸ hc⟩

theorem at_one (hx : PrivateAt d a b s x X) (hy : PrivateAt d a b s y Y) (hn : x ≠ y)
    (hc : ∀ i, coordBit X i = coordBit Y i) : False := by
  have he : shadow d a s X = shadow d a s Y := by rw [h.shadow_expand,h.shadow_expand];simp only [hc]
  obtain ⟨p,hp,ht⟩ := hx.hit
  rw [he] at hp
  exact hn (ht.symm.trans (mem_group.mp (hy.sub hp)))

end Tripod

namespace AlignedTripod

variable (h : AlignedTripod d a b c s)
include h

theorem unique_remote {w} (hx : AtPoint d a b s x w) (hc : 4 ≤ (support w).card)
    (hy : PrivateAt d a b s y X) (hn : x ≠ y) (i t) (ht : t ⬝ᵥ x = 1) :
    coordBit X i = 1 ↔ wave d b c s i t x ≠ 0 := by
  have he (j) := h.remote_digit hx hc hy hn j t
  simp only [ht,one_mul] at he
  constructor
  · intro hu hz
    have := he i
    rw [hu,hz,dotProduct_zero] at this
    exact zero_ne_one this
  intro hi
  obtain ⟨j,hj⟩ := h.shadow_nz hy.nz
  have hw : wave d b c s j t x ≠ 0 := by
    intro hz
    have := he j
    rw [hj,hz,dotProduct_zero] at this
    exact zero_ne_one this
  rw [← he i,h.wave_equal hi hw,he j,hj]

theorem triangles {w} (hx : AtPoint d a b s x w) : (support w).card = 3 := by
  have H := h.twelve h.ten
  have hh := H.big _ hx.mem hx.nz
  by_contra ht
  have hc : 4 ≤ (support w).card := by omega
  obtain ⟨y,u,hy,_,hu⟩ := H.avoid x x
  obtain ⟨z,o,hz,hd,ho⟩ := H.avoid x y
  obtain ⟨X,rfl⟩ := lift_shadow hu.mem
  obtain ⟨Y,rfl⟩ := lift_shadow ho.mem
  obtain ⟨t,ht⟩ := hit_vector (H.unit hx)
  rw [dotProduct_comm] at ht
  apply h.at_one ho hu hd
  intro i
  have he := (h.unique_remote hx hc ho hz.symm i t ht).trans (h.unique_remote hx hc hu hy.symm i t ht).symm
  exact (by decide : ∀ a b : F₂, (a = 1 ↔ b = 1) → a = b) _ _ he

theorem triad (i) : ∃ x, Triad d a b c s i x := by
  obtain ⟨_,_,hy,hi⟩ := h.private_hit i
  exact ⟨_,h.triad_of_hit hy (h.triangles hy) hi⟩

theorem all_three (i) : (pads d a s i).card = 3 := by
  have := h.floor i
  by_contra hn
  obtain ⟨j,k,H⟩ := two_axes i
  obtain ⟨x,hi⟩ := h.triad i
  have hz (t u) : wave d b c s i t u = 0 := by
    by_contra hh
    exact h.full_wave (i := i) (by omega) hh rfl
  have hc := (h.twelve h.ten).cost hi.privateWord
  rw [hi.weight] at hc
  obtain ⟨u,hu,hu'⟩ := blind_hit (w := digit d a s i) (n := outerN d c s) (by omega) i
  obtain ⟨t,ht⟩ := hit_vector hu'
  have he := h.axis_entry (crossTest i j) i t u i
  rw [apply_cross,ite_eq_left ⟨H.ij,rfl⟩,mul_one,dotProduct_comm t u,ht,
    show pulse d b s i t * tone d c s i u = 0 from hz _ _,dotProduct_zero,add_zero] at he
  unfold outerScan beamOut at he
  rw [h.cross H.ij,scan_blind hu] at he
  exact zero_ne_one he

end AlignedTripod

/-- The three tight tests together miss exactly one position of `s`. -/
structure SpareTripod (d : Bool) (a b c : Labels) (s : Positions) (o : ↥s) : Prop
    extends AlignedTripod d a b c s where
  free : ∀ i, o ∉ pads d a s i
  fill : ∀ p : ↥s, p ≠ o → ∃ i, p ∈ pads d a s i

theorem AlignedTripod.with_spare (h : AlignedTripod d a b c s) : ∃ o, SpareTripod d a b c s o := by
  obtain ⟨o,ho,hf⟩ := h.spare h.all_three
  exact ⟨o,h,ho,hf⟩

abbrev lostAt (d a c s i) := blind (outerN d c s) (digit d a s i) i

namespace SpareTripod

variable (h : SpareTripod d a b c s o)
include h

theorem projects (hij : i ≠ j) (t x) :
    outerScan d c s (beamOut d a b s (crossTest i j) i t) x i =
    t ⬝ᵥ x + crossBit d a s i j o * ((t ⬝ᵥ shortAt d b s i o) * (x ⬝ᵥ outAt d c s i o)) := by
  rw [h.axis_entry,apply_cross,ite_eq_left ⟨hij,rfl⟩,mul_one]
  congr 1
  rw [dotProduct,sum_eq_single o]
  · simp [crossBit]
  · intro p _ hp
    obtain ⟨r,hr⟩ := h.fill p hp
    exact mul_eq_zero_of_right _ (h.single_quiet (h.straight r) (h.all_three _) hr _ _ _)
  simp

theorem cost (i) : width (rows (outerN d c s)) (support (digit d a s i)) ≤ 2 := by
  obtain ⟨x,H⟩ := h.triad i
  have hh := (h.twelve h.ten).cost H.privateWord
  rw [H.weight] at hh
  omega

theorem lost_eq (hij : i ≠ j) (hx : x ∈ lostAt d a c s i) :
    x = crossBit d a s i j o • (x ⬝ᵥ outAt d c s i o) • shortAt d b s i o := by
  funext k
  have hh := h.projects hij (basisVec k) x
  unfold outerScan beamOut at hh
  rw [h.cross hij,scan_blind hx] at hh
  have he := add_right_cancel (hh.symm.trans (CharTwo.add_self_eq_zero _).symm)
  simpa [basisVec,mul_comm] using he

theorem spare_reads (hij : i ≠ j) : crossBit d a s i j o = 1 ∧
    shortAt d b s i o ⬝ᵥ outAt d c s i o = 1 := by
  obtain ⟨x,hx,hn⟩ := blind_hit (h.cost i) i
  have he := h.lost_eq hij hx
  rcases bits (crossBit d a s i j o) with ht|ht
  · rw [ht,zero_smul] at he;contradiction
  rw [ht,one_smul] at he
  rcases bits (x ⬝ᵥ outAt d c s i o) with hu|hu
  · rw [hu,zero_smul] at he;contradiction
  rw [hu,one_smul] at he
  exact ⟨ht,he ▸ hu⟩

theorem spare_nz (i) : shortAt d b s i o ≠ 0 := by
  obtain ⟨j,_,H⟩ := two_axes i
  have he := (h.spare_reads H.ij).2
  intro hz;rw [hz,zero_dotProduct] at he;exact zero_ne_one he

theorem spare_zero (hij : i ≠ j) (x) :
    outerScan d c s (beamOut d a b s (crossTest i j) i (outAt d c s i o)) x = 0 := by
  unfold outerScan beamOut
  rw [h.cross hij]
  obtain ⟨ht,hu⟩ := h.spare_reads hij
  apply scan_full (x := shortAt d b s i o) (h.cost i)
  · intro y hy
    have he := h.lost_eq hij hy
    rw [ht,one_smul] at he
    rcases bits (y ⬝ᵥ outAt d c s i o) with hh|hh <;> simp [hh] at he <;> tauto
  intro y
  have he := h.projects hij (outAt d c s i o) y
  unfold outerScan beamOut at he
  rw [h.cross hij,ht,dotProduct_comm (outAt d c s i o) (shortAt d b s i o),hu,one_mul,one_mul,
    dotProduct_comm,CharTwo.add_self_eq_zero] at he
  exact he

end SpareTripod

/-- Part of support `i` selected by testing column `i` in direction `j`. The two choices
of direction other than `i` partition the support. -/
abbrev wingSet (d a s i j) := pads d a s i ∩ support (crossBit d a s i j)

theorem wing_union (H : Three i j k) (d a s) :
    (wingSet d a s i j).card + (wingSet d a s i k).card = (pads d a s i).card := by
  have he {p} (hp : p ∈ pads d a s i) : crossBit d a s i j p + crossBit d a s i k p = 1 :=
    (congrFun (H.cross_add d a s) p).trans (pin_one hp)
  have hd : Disjoint (wingSet d a s i j) (wingSet d a s i k) := by
    apply disjoint_left.mpr
    intro p hp hq
    have hh := he (mem_inter.mp hp).1
    rw [(bits _).resolve_left (mem_support.mp (mem_inter.mp hp).2),
      (bits _).resolve_left (mem_support.mp (mem_inter.mp hq).2),CharTwo.add_self_eq_zero] at hh
    exact zero_ne_one hh
  rw [← card_union_of_disjoint hd]
  congr 1
  apply Subset.antisymm (union_subset inter_subset_left inter_subset_left)
  intro p hp
  rcases bits (crossBit d a s i j p) with ht|ht
  · have hh := he hp
    rw [ht,zero_add] at hh
    exact mem_union_right _ (mem_inter.mpr ⟨hp,mem_support.mpr (hh.symm ▸ one_ne_zero)⟩)
  exact mem_union_left _ (mem_inter.mpr ⟨hp,mem_support.mpr (ht.symm ▸ one_ne_zero)⟩)

namespace Triad

variable (h : Triad d a b c s i x)
include h

theorem compare (H : Three i j k) (ht : Straight d a b i)
    (hp : p₁ ∉ pads d a s i) (hq : p₂ ∉ pads d a s i)
    (hs : crossBit d a s i j p₁ ≠ 0) (hu : crossBit d a s i j p₂ ≠ 0)
    (he : shortAt d b s i p₁ = shortAt d b s i p₂) :
    shortAt d b s j p₁ = shortAt d b s j p₂ := by
  have hh (r p) (hp : p ∉ pads d a s i) (hs : crossBit d a s i j p ≠ 0) :
      splice d a b s i k j r p = inVec d b s i r p := by
    rw [splice_at H.swap,pin_zero hp,(bits _).resolve_left hs,zero_mul,zero_add,one_mul]
  funext l
  have ha := h.recover H.swap ht (h.cross_screen H.ij l) p₁
  have hb := h.recover H.swap ht (h.cross_screen H.ij l) p₂
  rw [Pi.mul_apply,(bits _).resolve_left hs,one_mul] at ha
  rw [Pi.mul_apply,(bits _).resolve_left hu,one_mul] at hb
  refine ha.trans (Eq.trans ?_ hb.symm)
  apply sum_congr rfl
  intro r _
  rw [hh _ _ hp hs,hh _ _ hq hu,show inVec d b s i r p₁ = inVec d b s i r p₂ from congrFun he _]

theorem wing_detect (H : Three i j k) (ht : Straight d a b i) {w}
    (hw : w ∈ screen d a c s i)
    (he : ∀ p ∈ pads d a s i, w p = 0) : w = 0 := by
  have hz (r) : (pin d a s i * localRow d c s i r) ⬝ᵥ w = 0 := by
    apply sum_eq_zero
    intro p _
    by_cases hp : p ∈ pads d a s i
    · simp [he p hp]
    simp [pin_zero hp]
  exact dual_zero (h.splice_dual H ht) (by rw [h.splice_rows H ht];exact hw) hz

theorem wing_same (H : Three i j k) (ht : Straight d a b i)
    (hc : (wingSet d a s i j).card ≤ 1) (hs : crossBit d a s i j p₁ = 1)
    (hu : crossBit d a s i j p₂ = 1) (hn : shortAt d b s j p₁ ≠ 0)
    (hm : shortAt d b s j p₂ ≠ 0) : shortAt d b s j p₁ = shortAt d b s j p₂ := by
  let w (l) := crossBit d a s i j * inVec d b s j l
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hn
  have hu' : w r ≠ 0 := by
    intro hq
    have he := congrFun hq p₁
    simp [w,hs] at he
    exact hr he
  have hv : ∃ p ∈ pads d a s i, w r p ≠ 0 := by
    by_contra! hh
    exact hu' (h.wing_detect H ht (h.cross_screen H.ij r) hh)
  obtain ⟨p,hp,hp'⟩ := hv
  have hw : p ∈ wingSet d a s i j := mem_inter.mpr ⟨hp,mem_support.mpr (left_ne_zero_of_mul hp')⟩
  have he (l) : w l = w l p • w r := by
    apply sub_eq_zero.mp
    apply h.wing_detect H ht (Submodule.sub_mem _ (h.cross_screen H.ij l)
      (Submodule.smul_mem _ _ (h.cross_screen H.ij r)))
    intro q hq
    by_cases hh : crossBit d a s i j q = 0
    · simp [w,hh]
    have he := card_le_one.mp hc q (mem_inter.mpr ⟨hq,mem_support.mpr hh⟩) p hw
    change (w l - w l p • w r) q = 0
    rw [he,Pi.sub_apply,Pi.smul_apply,(bits _).resolve_left hp',smul_eq_mul,mul_one,sub_self]
  have hw' {q} (hq : crossBit d a s i j q = 1) (hn : shortAt d b s j q ≠ 0) :
      shortAt d b s j q = fun l => w l p := by
    have hg (l) : w l q = shortAt d b s j q l := by simp [w,hq,shortAt,vectorAt]
    have hh : w r q ≠ 0 := by
      intro hz
      apply hn
      funext l
      rw [← hg,he l,Pi.smul_apply,hz,smul_zero];rfl
    funext l
    exact (hg l).symm.trans ((congrFun (he l) q).trans (by simp [(bits _).resolve_left hh]))
  exact (hw' hs hn).trans (hw' hu hm).symm

end Triad

noncomputable abbrev hanging (d a b c s o i j) :=
  beamIn d a b s (crossTest i j) i (outAt d c s i o)

namespace SpareTripod

variable (h : SpareTripod d a b c s o)
include h

theorem hang_at (hij : i ≠ j) : hanging d a b c s o i j o = 1 := by
  obtain ⟨hl,hh⟩ := h.spare_reads hij
  rw [hanging,beamIn,Pi.mul_apply,pulse_apply,dotProduct_comm,hh,mul_one]
  exact hl

theorem hang_quiet (hij : i ≠ j) (u : Vec) :
    hanging d a b c s o i j ⬝ᵥ tone d c s j u = 0 := by
  have he := congrFun (h.spare_zero hij u) j
  rw [h.axis_entry,apply_cross,ite_eq_right (by simp [hij]),mul_zero,zero_add] at he
  rw [← show here d a s (crossTest i j) ⬝ᵥ
      (pulse d b s i (outAt d c s i o) * tone d c s j u) = 0 from he]
  simp only [dotProduct,hanging,beamIn,Pi.mul_apply,mul_assoc]

theorem hang_link (hij : i ≠ j) (u : Vec) :
    restrict F₂ (pads d a s j) (hanging d a b c s o i j) ⬝ᵥ
      restrict F₂ (pads d a s j) (tone d c s j u) = tone d c s j u o := by
  have hh := h.hang_quiet hij u
  rw [dotProduct,← sum_subset (subset_univ (insert o (pads d a s j))) (by
    intro p _ hp
    obtain ⟨hn,ht⟩ := not_or.mp (mt mem_insert.mpr hp)
    obtain ⟨l,hl⟩ := h.fill p hn
    have he : l ≠ j := by rintro rfl;contradiction
    exact mul_eq_zero_of_right _ (h.off_tone (h.all_three l) hl he _)),
    sum_insert (h.free j),h.hang_at hij,one_mul] at hh
  rw [restricted_dot]
  exact add_left_cancel (hh.trans (CharTwo.add_self_eq_zero _).symm)

theorem bridge (H : Three i j k) : ∃ p ∈ pads d a s j,
    crossBit d a s i j p = 1 ∧ crossBit d a s k j p = 1 := by
  let T := pads d a s j
  let w (i) := restrict F₂ T (hanging d a b c s o i j)
  have he : w i = w k := by
    apply sub_eq_zero.mp
    have hd (m r) : onSet (localRow d c s j) T m ⬝ᵥ onSet (inVec d b s i) T r = if m = r then 1 else 0 := by
      rw [dotProduct_comm,h.dual_pad H.ij.symm];simp [eq_comm]
    apply triple_zero hd ((Fintype.card_coe _).trans (h.all_three _))
    intro l
    have hu : tone d c s j (basisVec l) = localRow d c s j l := by
      funext p;simp [basisVec,outAt,vectorAt]
    rw [dotProduct_comm,onSet,Function.comp_apply,← hu,sub_dotProduct]
    exact sub_eq_zero.mpr ((h.hang_link H.ij _).trans (h.hang_link H.jk.symm _).symm)
  have hn : w i ≠ 0 := by
    intro hz
    have hh := h.hang_link H.ij (shortAt d b s j o)
    rw [tone_apply,(h.spare_reads H.jk).2] at hh
    exact zero_ne_one ((zero_dotProduct _).symm.trans (by rw [← hz];exact hh))
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hn
  have hu : w k p ≠ 0 := he ▸ hp
  exact ⟨p,p.property,(bits _).resolve_left (left_ne_zero_of_mul (show
    here d a s (crossTest i j) p.val * _ ≠ 0 from hp)),
    (bits _).resolve_left (left_ne_zero_of_mul (show here d a s (crossTest k j) p.val * _ ≠ 0 from hu))⟩

theorem wide (H : Three i j k) : 2 ≤ (wingSet d a s i k).card := by
  by_contra! hh
  obtain ⟨p,hp,ha,hb⟩ := h.bridge H
  obtain ⟨_,hi⟩ := h.triad i
  obtain ⟨_,hk⟩ := h.triad k
  have hn := h.nonzero_input p H.jk ((h.pure_iff _).mp (h.straight _) _ hp)
  have he : p ∉ pads d a s i := fun ht =>
    disjoint_left.mp (h.disjoint H.ij (h.straight _) (h.straight _)) ht hp
  have ht : p ∉ pads d a s k := fun ht =>
    disjoint_left.mp (h.disjoint H.jk (h.straight _) (h.straight _)) hp ht
  have hm : crossBit d a s i k p = 1 := by
    have hu := congrFun (H.cross_add d a s) p
    rw [Pi.add_apply,ha,pin_zero he] at hu
    exact add_left_cancel (hu.trans (CharTwo.add_self_eq_zero _).symm)
  have hs := hi.wing_same H.swap (h.straight i) (Nat.le_of_lt_succ hh) hm
    (h.spare_reads H.ik).1 hn (h.spare_nz k)
  have hu := hk.compare H.rotate.rotate.swap (h.straight k) ht (h.free k)
    (by rw [hb];decide) (by rw [(h.spare_reads H.jk.symm).1];decide) hs
  exact h.spare_nz j (hu.symm.trans ((h.pure_iff j).mp (h.straight _) _ hp))

theorem impossible : False := by
  have H : Three 0 1 2 := ⟨by decide,by decide,by decide⟩
  have hh := wing_union H d a s
  rw [h.all_three] at hh
  have := h.wide H
  have := h.wide H.swap
  omega

end SpareTripod

theorem Tripod.loose (h : Tripod d a b c s) : ∃ i, ¬ Straight d a b i := by
  by_contra! hh
  obtain ⟨_,H⟩ := AlignedTripod.with_spare ⟨h,hh⟩
  exact H.impossible

end Lemmata.MatmulRank23.Binary
