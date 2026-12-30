module

public import Lemmata.MatmulRank23.Binary.FaultTriangle
public import Lemmata.MatmulRank23.Binary.RiftLine

@[expose] public section

/-!
# All three private words are triangles

The two lines and the transverse vector form a basis. Localizing the output rows in that
basis rules out a private word of weight at least four.
-/

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}
variable {i j k l : Axis} {p₁ p₂ o : ↥s} {X Y : Label} {x y t : Vec}
variable {r v : Vec} {g : ↥s → F₂}

/-- On each part of the exceptional support the corresponding input vectors lie in a line.
The next step proves that the two directions `u,v` together with `r` form a basis. -/
structure Rift (d : Bool) (a b c : Labels) (s : Positions) (k i j : Axis)
    (r u v : Vec) (g : ↥s → F₂) : Prop extends Skewed d a b c s k r g where
  axes : Three k i j
  left : ∀ p ∈ wingSet d a s k i, shortAt d b s i p = 0 ∨ shortAt d b s i p = u
  right : ∀ p ∈ wingSet d a s k j, shortAt d b s j p = 0 ∨ shortAt d b s j p = v

theorem Skewed.rift (h : Skewed d a b c s k r g) (H : Three k i j) :
    ∃ u v, Rift d a b c s k i j r u v g := by
  obtain ⟨_,ht⟩ := h.triangle
  obtain ⟨u,_,e,he⟩ := h.wing_line ht H
  obtain ⟨v,_,f,hf⟩ := h.wing_line ht H.swap
  refine ⟨u,v,h,H,?_,?_⟩
  · intro p hp
    have hh := he p
    rw [(bits _).resolve_left (mem_support.mp (mem_inter.mp hp).2),one_smul] at hh
    rcases bits (e p) with hz|hz <;> simp [hh,hz]
  intro p hp
  have hh := hf p
  rw [(bits _).resolve_left (mem_support.mp (mem_inter.mp hp).2),one_smul] at hh
  rcases bits (f p) with hz|hz <;> simp [hh,hz]

namespace Rift

variable (h : Rift d a b c s k i j r u v g)
include h

theorem flip : Rift d a b c s k j i r v u g := ⟨h.toSkewed,h.axes.swap,h.right,h.left⟩

theorem parts (hp : p₁ ∈ pads d a s k) : p₁ ∈ wingSet d a s k i ∨ p₁ ∈ wingSet d a s k j := by
  rcases wing_cases h.axes hp with he|he
  · exact .inl (mem_inter.mpr ⟨hp,mem_support.mpr (he.1.symm ▸ one_ne_zero)⟩)
  exact .inr (mem_inter.mpr ⟨hp,mem_support.mpr (he.2.symm ▸ one_ne_zero)⟩)

theorem side (hp : p₁ ∈ wingSet d a s k i) :
    shortAt d b s j p₁ = g p₁ • r + shortAt d b s i p₁ := by
  rw [← h.axes.short_add,h.on_k (mem_inter.mp hp).1]

theorem vanish (ht : t ⬝ᵥ r = 0) (hu : t ⬝ᵥ u = 0) (hv : t ⬝ᵥ v = 0) : t = 0 := by
  have hh : pin d a s k * pulse d b s i t = 0 := by
    funext p
    by_cases hp : p ∈ pads d a s k
    · rcases h.parts hp with hl|hr
      · rcases h.left _ hl with he|he <;> simp [he,hu]
      rcases h.right _ hr with he|he <;> simp [h.flip.side hr,he,dotProduct_add,dotProduct_smul,ht,hv]
    simp [pin_zero hp]
  funext l
  have he := h.dual_t k i t k l
  rw [hh,zero_dotProduct,ite_eq_left ⟨h.axes.ij,rfl⟩] at he
  exact he.symm

theorem eq (he : x ⬝ᵥ r = y ⬝ᵥ r) (hu : x ⬝ᵥ u = y ⬝ᵥ u) (hv : x ⬝ᵥ v = y ⬝ᵥ v) : x = y :=
  sub_eq_zero.mp (h.vanish (by rw [sub_dotProduct,he,sub_self]) (by rw [sub_dotProduct,hu,sub_self])
    (by rw [sub_dotProduct,hv,sub_self]))

theorem duals (a b c : F₂) : ∃ t, t ⬝ᵥ r = a ∧ t ⬝ᵥ u = b ∧ t ⬝ᵥ v = c := by
  let f (t : Vec) : Vec := ![t ⬝ᵥ r,t ⬝ᵥ u,t ⬝ᵥ v]
  have hi : Function.Injective f := fun _ _ he => h.eq (congrFun he 0) (congrFun he 1) (congrFun he 2)
  obtain ⟨t,ht⟩ := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,rfl⟩ |>.2 ![a,b,c]
  exact ⟨t,congrFun ht 0,congrFun ht 1,congrFun ht 2⟩

theorem un : u ≠ 0 := by
  obtain ⟨_,_,hu,_⟩ := h.duals 0 1 0
  intro he;simp [he] at hu

theorem ur : u ≠ r := by
  obtain ⟨_,hr,hu,_⟩ := h.duals 0 1 0
  intro he;simp [he,hr] at hu

theorem avoids (hp : p₁ ∈ wingSet d a s k i) : p₁ ∉ pads d a s j := by
  intro hq
  have he := (h.joint h.axes.ik.symm hq (mem_inter.mp hp).1).2
  have hh := h.equal_on h.axes.rotate.rotate.swap (h.regular _ h.axes.ik.symm) hq
  rw [he] at hh
  exact (h.left _ hp).elim (fun e => h.rn (hh.symm.trans e)) (fun e => h.ur (e.symm.trans hh))

theorem shared_in (hp : p₁ ∈ pads d a s i) (hq : p₁ ∈ pads d a s k) :
    p₁ ∈ wingSet d a s k i := (h.parts hq).resolve_right (fun hh => h.flip.avoids hh hp)

theorem side_zero (hp : p₁ ∈ wingSet d a s k i) (hu : t ⬝ᵥ u = 0) :
    pulse d b s i t p₁ = 0 := by
  rcases h.left _ hp with he|he <;> simp [he,hu]

theorem projected (hp : p₁ ∈ wingSet d a s k i) (hr : t ⬝ᵥ r = 1) (hu : t ⬝ᵥ u = 0) :
    pulse d b s j t p₁ = g p₁ := by
  have he := h.side_zero hp hu
  rw [pulse_apply] at he
  rw [pulse_apply,h.side hp,dotProduct_add,dotProduct_smul,he,hr,smul_eq_mul,mul_one,add_zero]

theorem supported_zero {w : ↥s → F₂}
    (hi : ∀ p ∈ pads d a s i, w p = 0)
    (hx : ∀ p ∈ wingSet d a s k i, w p = 0)
    (hj : ∀ l m, l ≠ j → (pin d a s j * inVec d b s l m) ⬝ᵥ w = 0)
    (hk : ∀ t, t ⬝ᵥ u = 0 → (pin d a s k * pulse d b s i t) ⬝ᵥ w = 0) : w = 0 := by
  apply h.determine
  · obtain ⟨t,hr,hu,hv⟩ := h.duals 1 0 0
    rw [← hk t hu]
    apply sum_congr rfl
    intro p _
    by_cases hp : p ∈ pads d a s k
    · rcases h.parts hp with he|he
      · simp [hx _ he]
      rw [Pi.mul_apply,pin_one hp,one_mul,h.flip.projected he hr hv]
    simp [h.off_k hp,pin_zero hp]
  intro l m n hlm
  rcases h.axes.cases l with rfl|rfl|rfl
  · obtain ⟨t,hr,hu,hv⟩ := h.duals (if m = i then r n else 0) 0 (v n)
    rw [← hk t hu]
    apply sum_congr rfl
    intro p _
    by_cases hp : p ∈ pads d a s l
    · rcases h.parts hp with he|he
      · simp [hx _ he]
      have ht : t ⬝ᵥ shortAt d b s j p = shortAt d b s j p n := by
        rcases h.right _ he with hh|hh <;> rw [hh] <;> simp [hv]
      have hm : inVec d b s m n p = pulse d b s i t p := by
        rw [pulse_apply,h.flip.side he,dotProduct_add,ht,dotProduct_smul,hr,smul_eq_mul]
        change shortAt d b s m p n = _
        rcases h.axes.cases m with hm|hm|hm
        · exact False.elim (hlm hm.symm)
        · rw [hm,h.flip.side he,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ite_eq_left rfl]
        rw [hm,ite_eq_right h.axes.jk.symm,mul_zero,zero_add]
      rw [Pi.mul_apply,Pi.mul_apply,hm]
    simp [pin_zero hp]
  · apply sum_eq_zero
    intro p _
    by_cases hp : p ∈ pads d a s l
    · simp [hi _ hp]
    simp [pin_zero hp]
  exact hj m n hlm.symm

theorem tone_support (hl : (l = i ∨ (l = k ∧ x = u))) :
    SupportedOn (pads d a s i ∪ wingSet d a s k i) (tone d c s l x) := by
  let S := pads d a s i ∪ wingSet d a s k i
  let w := fun p => if p ∈ S then 0 else tone d c s l x p
  have hw : w = 0 := by
    apply h.supported_zero
    · exact fun _ hp => ite_eq_left (mem_union_left _ hp)
    · exact fun _ hp => ite_eq_left (mem_union_right _ hp)
    · intro m n _
      have hn : j ≠ l := by
        rcases hl with rfl|⟨rfl,_⟩
        · exact h.axes.jk.symm
        exact h.axes.ik.symm
      have hh : (pin d a s j * inVec d b s m n) ⬝ᵥ tone d c s l x = 0 := by
        simp [tone,readRow,dotProduct_sum,dotProduct_smul,h.dual,hn]
      rw [← hh]
      apply sum_congr rfl
      intro p _
      by_cases hp : p ∈ S
      · have ht : p ∉ pads d a s j := by
          rcases mem_union.mp hp with hi|hi
          · exact disjoint_left.mp (h.disjoint h.axes.jk (h.regular _ h.axes.ij.symm)
              (h.regular _ h.axes.ik.symm)) hi
          exact h.avoids hi
        simp [pin_zero ht]
      rw [show w p = _ from ite_eq_right hp]
    intro t ht
    have hh : (pin d a s k * pulse d b s i t) ⬝ᵥ tone d c s l x = 0 := by
      change (pin d a s k * pulse d b s i t) ⬝ᵥ (∑ m, x m • localRow d c s l m) = 0
      rcases hl with hl|⟨hl,hu⟩
      · rw [hl];simp [dotProduct_sum,dotProduct_smul,h.dual_t,h.axes.ij]
      rw [hl,hu]
      simpa [dotProduct_sum,dotProduct_smul,h.dual_t,h.axes.ij] using! (dotProduct_comm u t).trans ht
    rw [← hh]
    apply sum_congr rfl
    intro p _
    by_cases hp : p ∈ S
    · by_cases hk : p ∈ pads d a s k
      · have hx : p ∈ wingSet d a s k i := (mem_union.mp hp).elim (fun hi => h.shared_in hi hk) id
        rw [Pi.mul_apply,h.side_zero hx ht,mul_zero,zero_mul,zero_mul]
      simp [pin_zero hk]
    rw [show w p = _ from ite_eq_right hp]
  exact fun p hp => (show w p = tone d c s l x p from ite_eq_right hp).symm.trans (congrFun hw p)

theorem quiet_i (ht : t ⬝ᵥ u = 0) (x) : wave d b c s i t x = 0 := by
  funext p
  by_cases hp : p ∈ pads d a s i ∪ wingSet d a s k i
  · rcases mem_union.mp hp with hi|hi
    · simp [wave,(h.pure_iff _).mp (h.regular _ h.axes.ij.symm) _ hi]
    exact mul_eq_zero_of_left (h.side_zero hi ht) _
  exact mul_eq_zero_of_right _ (h.tone_support (.inl rfl) _ hp)

theorem quiet_ku (hc : (pads d a s i).card = 3) (ht : t ⬝ᵥ r = 0) :
    wave d b c s k t u = 0 := by
  funext p
  by_cases hp : p ∈ pads d a s i ∪ wingSet d a s k i
  · rcases mem_union.mp hp with hi|hi
    · exact mul_eq_zero_of_right _ (h.off_tone hc hi h.axes.ij.symm u)
    simp [wave,h.on_k (mem_inter.mp hi).1,dotProduct_smul,ht]
  exact mul_eq_zero_of_right _ (h.tone_support (.inr ⟨rfl,rfl⟩) _ hp)

theorem no_large {w z} (hz : AtPoint d a b s z w) (hc : 4 ≤ (support w).card)
    (hi : Triad d a b c s i x) (hk : Triad d a b c s k y) : False := by
  have he {l x} (ht : Triad d a b c s l x) (t) (hw : wave d b c s l t z = 0) : t ⬝ᵥ z = 0 := by
    have hn : z ≠ x := by
      rintro rfl
      rw [(h.twelve h.ten).single ht.privateWord hz,ht.weight] at hc
      omega
    have hh := h.remote_digit hz hc (X := liftTest l) ht.privateWord hn l t
    rw [hw,dotProduct_zero,coord_lift,ite_eq_left rfl,mul_one] at hh
    exact hh.symm
  have hz' : z = u := eq_of_orthogonal ((h.twelve h.ten).unit hz) (fun _ ht => he hi _ (h.quiet_i ht _))
  subst z
  obtain ⟨t,hr,hu,_⟩ := h.duals 0 1 0
  exact zero_ne_one ((he hk t (h.quiet_ku (h.shared h.axes.ij.symm hi).1 hr)).symm.trans hu)

end Rift

theorem Skewed.all (h : Skewed d a b c s k r g) (i) : ∃ x, Triad d a b c s i x := by
  apply h.all_if _ i
  intro z w hz
  by_contra! hc
  obtain ⟨l,x,y,hl,hi,hk⟩ := h.next_to hz hc
  obtain ⟨j,H⟩ := other_axis hl.symm
  obtain ⟨_,_,hh⟩ := h.rift H
  exact hh.no_large hz hc hi hk

end Lemmata.MatmulRank23.Binary
