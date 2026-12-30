module

public import Lemmata.MatmulRank23.Binary.FaultLive

@[expose] public section

/-!
# Two lines of input values

Split the exceptional support using a private triple. Restricting the auxiliary code bounds
the span of the input values on each part.
-/

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}
variable {i j k l : Axis} {p₁ p₂ o : ↥s} {X Y : Label} {x y t : Vec}
variable {r : Vec} {g : ↥s → F₂}

namespace Skewed

variable (h : Skewed d a b c s k r g)
include h

theorem four_bound (hi : k ≠ i) {C : Code F₂ ↥s}
    (hg : g ∈ C) (hc : ∀ l, pin d a s k * inVec d b s i l ∈ C) : 4 ≤ finrank F₂ C := by
  let m := fun l => pin d a s k * inVec d b s i l
  have hd (l u) : localRow d c s k l ⬝ᵥ m u = if l = u then 1 else 0 := by
    rw [dotProduct_comm]
    simp [m,h.dual,hi,eq_comm]
  have hl : rows m ≤ C := Submodule.span_le.mpr (by rintro _ ⟨l,rfl⟩;exact hc _)
  have he : rows m < C := by
    refine lt_of_le_not_ge hl fun hh => h.gn ?_
    obtain ⟨f,hf⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp (hh hg)
    rw [← hf]
    apply sum_eq_zero
    intro l _
    rw [← dual_eval hd f l,hf,Bend.cold_at h.rel,zero_smul]
  have := Submodule.finrank_lt_finrank_of_lt he
  rw [dual_dim hd,show Fintype.card Axis = 3 from rfl] at this
  exact this

theorem k_mask : pin d a s k * g = g := by
  funext p
  by_cases hp : p ∈ pads d a s k
  · simp [pin_one hp]
  simp [h.off_k hp]

theorem split_mask (H : Three k i j) (l) :
    pin d a s k * (splice d a b s k i j l + r l • (crossBit d a s k j * g)) =
    pin d a s k * inVec d b s i l := by
  funext p
  by_cases hp : p ∈ pads d a s k
  · have he : inVec d b s k l p = g p * r l := congrFun (h.on_k hp) l
    rw [Pi.mul_apply,Pi.add_apply,splice_at H,he,pin_one hp,one_mul,one_mul,Pi.smul_apply,
      Pi.mul_apply,smul_eq_mul,Pi.mul_apply,pin_one hp,one_mul,add_assoc,← mul_assoc,mul_comm (r l),CharTwo.add_self_eq_zero,add_zero]
  simp [pin_zero hp]

end Skewed

namespace Skewed

variable (h : Skewed d a b c s k r g)
include h

variable (ht : Triad d a b c s k x)
include ht

omit h in
theorem splice_mem (H : Three k i j) (l) : splice d a b s k i j l ∈ screen d a c s k :=
  Submodule.add_mem _ (ht.cross_screen H.ij l) (ht.cross_screen H.ik l)

/-- The mask of the auxiliary code needs one more generator to account
for all input coordinates and the relation. -/
theorem mask_floor (H : Three k i j) {D : Code F₂ ↥s}
    (hd : (screen d a c s k).map (LinearMap.mulLeft F₂ (pin d a s k)) ≤ D)
    (hw : crossBit d a s k j * g ∈ D) : 4 ≤ finrank F₂ D := by
  apply h.four_bound H.ij (hd ⟨_,Triad.cold_screen h.rel,h.k_mask⟩)
  intro l
  rw [← h.split_mask H,mul_add,mul_smul_comm,mul_left_comm (pin d a s k),h.k_mask]
  exact D.add_mem (hd ⟨_,splice_mem ht H l,rfl⟩) (D.smul_mem _ hw)

theorem split_out (H : Three k i j) :
    crossBit d a s k j * g ∉ (screen d a c s k).map (LinearMap.mulLeft F₂ (pin d a s k)) := by
  intro he
  have hh := h.mask_floor ht H le_rfl he
  exact (show ¬4 ≤ 3 by decide) (hh.trans ((Submodule.finrank_map_le _ _).trans ht.small_screen))

theorem detect (H : Three k i j) {v} (hv : v ∈ screen d a c s k)
    (hz : ∀ p ∈ pads d a s k, v p = 0) : v = 0 := by
  let C := screen d a c s k
  let f := LinearMap.mulLeft F₂ (pin d a s k)
  let D := C.map f
  let w := crossBit d a s k j * g
  let E := Submodule.span F₂ {w}
  have hw : w ∈ E := Submodule.mem_span_singleton_self _
  have hh : 4 ≤ finrank F₂ (D ⊔ E : Code F₂ ↥s) :=
    h.mask_floor ht H le_sup_left (Submodule.mem_sup_right hw)
  have he : finrank F₂ E = 1 :=
    finrank_span_singleton (fun hz => h.split_out ht H (show w ∈ D by rw [hz]; exact D.zero_mem))
  have hl := hh.trans (sup_bound D E)
  rw [he] at hl
  have hd : 3 ≤ finrank F₂ D := Nat.le_of_succ_le_succ hl
  have hb : C ⊓ LinearMap.ker f = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    apply Nat.eq_zero_of_le_zero
    apply Nat.le_of_add_le_add_left (a := finrank F₂ D)
    rw [add_zero]
    exact (map_dim C f).le.trans (ht.small_screen.trans hd)
  apply (Submodule.mem_bot F₂).mp
  rw [← hb]
  refine ⟨hv,LinearMap.mem_ker.mpr ?_⟩
  change pin d a s k * v = 0
  funext p
  by_cases hp : p ∈ pads d a s k
  · simp [hz p hp]
  simp [pin_zero hp]

omit ht in
theorem capacity (i) (t : Finset ↥s) (hz : ∀ p ∈ t, shortAt d b s i p = 0) : t.card ≤ 4 := by
  let m (j : ShortIndex) := pin d a s (i.succAbove j.1) * inVec d b s i j.2
  let n (j : ShortIndex) := localRow d c s (i.succAbove j.1) j.2
  have hd (j l) : onSet m tᶜ j ⬝ᵥ onSet n tᶜ l = if j = l then 1 else 0 := by
    change restrict F₂ tᶜ (m j) ⬝ᵥ restrict F₂ tᶜ (n l) = _
    rw [restricted_dot,sum_subset (subset_univ _) (by
      intro p _ hp
      have he : inVec d b s i j.2 p = 0 := congrFun (hz p (notMem_compl.mp hp)) _
      simp [m,he])]
    change m j ⬝ᵥ n l = _
    simp [m,n,h.dual,Fin.succAbove_ne,Fin.succAbove_right_injective.eq_iff,Prod.ext_iff]
  have hh := (rows (onSet n tᶜ)).finrank_le
  rw [dual_dim hd,finrank_pi,Fintype.card_coe,card_compl,Fintype.card_coe,h.ten,
    show Fintype.card ShortIndex = 6 from rfl] at hh
  omega

theorem floor_five (hi : k ≠ i) : 5 ≤ (pads d a s i ∪ support (crossBit d a s k i)).card := by
  have he := h.scheme.priced_zero.pencil (dir i) (dir_ne i) (basisVec i) (basisVec k)
    ((by decide : ∀ i, basisVec i ≠ 0) i) ((by decide : ∀ i, basisVec i ≠ 0) k)
    ((by decide : ∀ i k, k ≠ i → basisVec i ≠ basisVec k) i k hi)
  let t := pads d a s i ∪ support (crossBit d a s k i)
  have hl : atomSet d a i ∪ support (shade (trim d a) (crossTest k i)) ⊆
      t.image Subtype.val ∪ stripAt d a s k := by
    intro p hp
    rcases mem_union.mp hp with hp|hp
    · rw [← h.local_pads] at hp
      exact mem_union_left _ (image_mono _ subset_union_left hp)
    by_cases hs : p ∈ s
    · exact mem_union_left _ (mem_image.mpr ⟨⟨p,hs⟩,mem_union_right _ (mem_support.mpr
        (by simpa only [mem_support] using! hp)),rfl⟩)
    apply mem_union_right
    refine mem_image.mpr ⟨⟨p,mem_compl.mpr hs⟩,mem_support.mpr ?_,rfl⟩
    rw [← h.cross hi]
    simpa only [mem_support] using! hp
  have hh := he.trans ((card_le_card hl).trans (card_union_le _ _))
  rw [card_image_of_injective _ Subtype.val_injective,stripAt,card_image_of_injective _ Subtype.val_injective,
    ht.weight] at hh
  change 5 ≤ t.card
  omega

end Skewed

abbrev wingRow (d a b s k i l) := crossBit d a s k i * inVec d b s i l
noncomputable abbrev wing (d a b s k i) := rows (wingRow d a b s k i)

theorem wing_zero {w} (hw : w ∈ wing d a b s k i)
    (hz : crossBit d a s k i p₁ = 0) : w p₁ = 0 := by
  obtain ⟨f,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hw
  simp [Finset.sum_apply,wingRow,hz]

theorem wing_cases (H : Three k i j) (hp : p₁ ∈ pads d a s k) :
    (crossBit d a s k i p₁ = 1 ∧ crossBit d a s k j p₁ = 0) ∨
    (crossBit d a s k i p₁ = 0 ∧ crossBit d a s k j p₁ = 1) := by
  exact (by decide : ∀ a b : F₂, a+b = 1 → (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1)) _ _
    ((congrFun (H.cross_add d a s) p₁).trans (pin_one hp))
variable {r : Vec} {g : ↥s → F₂}

namespace Skewed

variable (h : Skewed d a b c s k r g)
include h

variable (ht : Triad d a b c s k x)
include ht

omit h in
theorem wing_le (hi : k ≠ i) : wing d a b s k i ≤ screen d a c s k :=
  Submodule.span_le.mpr (by rintro _ ⟨l,rfl⟩;exact ht.cross_screen hi l)

theorem wing_pos (hi : k ≠ i) : 0 < finrank F₂ (wing d a b s k i) := by
  by_contra! hh
  have he := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hh)
  apply (h.floor_five ht hi).not_gt
  apply Nat.lt_of_le_of_lt (h.capacity i _ _) (by decide)
  intro p hp
  rcases mem_union.mp hp with hp|hp
  · exact (h.pure_iff _).mp (h.regular i hi.symm) _ hp
  funext l
  have hw : wingRow d a b s k i l ∈ wing d a b s k i := row_mem _ _
  rw [he,Submodule.mem_bot] at hw
  have hz := congrFun hw p
  rw [wingRow,Pi.mul_apply,(bits _).resolve_left (mem_support.mp hp),one_mul] at hz
  exact hz

theorem wing_disjoint (H : Three k i j) :
    Disjoint (wing d a b s k i) (wing d a b s k j) := by
  apply Submodule.disjoint_def.mpr
  intro w hu hv
  apply h.detect ht H (wing_le ht H.ij hu)
  intro p hp
  rcases wing_cases H hp with hh|hh
  · exact wing_zero hv hh.2
  exact wing_zero hu hh.1

theorem rel_out (H : Three k i j) : g ∉ wing d a b s k i ⊔ wing d a b s k j := by
  intro he
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp he
  apply h.split_out ht H
  refine ⟨v,wing_le ht H.ik hv,?_⟩
  change pin d a s k * v = _
  funext p
  by_cases hp : p ∈ pads d a s k
  · rw [Pi.mul_apply,Pi.mul_apply,pin_one hp,one_mul,← he,Pi.add_apply]
    rcases wing_cases H hp with hh|hh
    · rw [hh.2,zero_mul,wing_zero hv hh.2]
    rw [hh.2,one_mul,wing_zero hu hh.1,zero_add]
  simp [pin_zero hp,h.off_k hp]

end Skewed

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}
variable {i j k l : Axis} {p₁ p₂ o : ↥s} {X Y : Label} {x y t : Vec}
variable {r : Vec} {g : ↥s → F₂}

namespace Skewed

variable (h : Skewed d a b c s k r g)
include h

variable (ht : Triad d a b c s k x)
include ht

theorem wing_dim (H : Three k i j) : finrank F₂ (wing d a b s k i) ≤ 1 := by
  have he : wing d a b s k i ⊔ wing d a b s k j < screen d a c s k :=
    lt_of_le_not_ge (sup_le (wing_le ht H.ij) (wing_le ht H.ik))
      (fun hh => h.rel_out ht H (hh (Triad.cold_screen h.rel)))
  have hh := Submodule.finrank_lt_finrank_of_lt he
  have hl := Submodule.finrank_sup_add_finrank_inf_eq (wing d a b s k i) (wing d a b s k j)
  rw [(h.wing_disjoint ht H).eq_bot,finrank_bot] at hl
  rw [add_zero] at hl
  have hu := hh.trans_le ht.small_screen
  rw [hl] at hu
  exact Nat.le_of_succ_le_succ (le_trans (Nat.add_le_add_left (h.wing_pos ht H.ik) _)
    (Nat.le_of_lt_succ hu))

theorem wing_line (H : Three k i j) : ∃ u : Vec, u ≠ 0 ∧ ∃ e : ↥s → F₂,
    ∀ p, crossBit d a s k i p • shortAt d b s i p = e p • u := by
  have hn : ∃ l, wingRow d a b s k i l ≠ 0 := by
    by_contra! hh
    have hz : wing d a b s k i = ⊥ := by
      apply eq_bot_iff.mpr
      exact Submodule.span_le.mpr (by rintro _ ⟨l,rfl⟩;rw [hh];exact zero_mem _)
    have := h.wing_pos ht H.ij
    rw [hz,finrank_bot] at this
    exact (Nat.lt_irrefl _ this)
  obtain ⟨l,hl⟩ := hn
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hl
  let w := wingRow d a b s k i
  have hp' : w l p = 1 := (bits _).resolve_left hp
  refine ⟨fun m => w m p,fun he => hp (congrFun he _),w l,?_⟩
  intro q
  funext m
  change w m q = w l q * w m p
  by_cases hm : w m = 0
  · simp [hm]
  rw [unique_word (h.wing_dim ht H) (row_mem w m) (row_mem w l) hm hl,hp',mul_one]

end Skewed

end Lemmata.MatmulRank23.Binary
