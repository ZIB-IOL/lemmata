module

public import Lemmata.MatmulRank23.Binary.RiftBalance

@[expose] public section

/-!
# Incompatible projections

Two different exterior groups give the same nonzero projection at the point of one triangle.
Separation excludes this equality and hence the three prescribed tests.
-/

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}
variable {i j k l : Axis} {p₁ p₂ o : ↥s} {X Y : Label} {x y t : Vec}
variable {r v : Vec} {g : ↥s → F₂}

/-- Adjust the lift in column `i` by the prescribed test in column `k`. This preserves
the exterior word and cancels the reading on part of the inside. -/
abbrev rayTest (i k) := crossTest i k + leg k
noncomputable abbrev rayBeam (d a b s i j k t) := beamOut d a b s (rayTest i k) j t
noncomputable abbrev rayWord (d a b s i j k t) := beamIn d a b s (rayTest i k) j t

theorem ray_here (d a s i k) : here d a s (rayTest i k) = crossBit d a s i k + pin d a s k := by
  simp [here,crossBit,pin,rayTest]

theorem ray_apply (H : Three k i j) (l) :
    applyLabel (normal j) (rayTest i k) l = (if i = l then 1 else 0) + (if k = l then 1 else 0) := by
  obtain ⟨_,_,_⟩ := H
  revert k i j l;decide

namespace Rift

variable (h : Rift d a b c s k i j r u v g)
include h

theorem shadow_ray : shadow d a s (rayTest i k) = digit d a s i := by
  rw [rayTest,shadow_add,h.cross h.axes.ij.symm,h.shadow_leg,add_zero]

theorem live_ray (hn : rayWord d a b s i j k t p₁ ≠ 0) : p₁ ∈ pads d a s k ∧ g p₁ = 0 := by
  rw [rayWord,beamIn,Pi.mul_apply,ray_here,Pi.add_apply] at hn
  have hi : p₁ ∉ pads d a s i := by
    intro hp
    apply hn
    by_cases hk : p₁ ∈ pads d a s k
    · rw [h.selected_joint hp hk,pin_one hk,CharTwo.add_self_eq_zero,zero_mul]
    rw [not_not.mp (mt (h.selected_on hp) hk),pin_zero hk,add_zero,zero_mul]
  have hj : p₁ ∉ pads d a s j := by
    intro hp
    simp [(h.pure_iff _).mp h.flip.tight _ hp] at hn
  have hk := ((h.covered h.axes.rotate p₁).resolve_left hi).resolve_left hj
  refine ⟨hk,?_⟩
  by_contra hg
  rw [h.mixed hi hg,pin_one hk,CharTwo.add_self_eq_zero,zero_mul] at hn
  exact hn rfl

theorem ray_zero (hu : t ⬝ᵥ u = 0) (hv : t ⬝ᵥ v = 0) : rayWord d a b s i j k t = 0 := by
  funext p
  by_contra ht
  obtain ⟨hp,hg⟩ := h.live_ray ht
  exact ht (mul_eq_zero_of_right _ (h.centre hp hg hu hv))

theorem ray_i (hu : t ⬝ᵥ u = 0) (x) : rayWord d a b s i j k t ⬝ᵥ tone d c s i x = 0 := by
  apply sum_eq_zero
  intro p _
  by_cases hn : rayWord d a b s i j k t p = 0
  · rw [hn,zero_mul]
  obtain ⟨hp,hg⟩ := h.live_ray hn
  have he : shortAt d b s i p = shortAt d b s j p := by
    rw [← h.axes.short_add,h.on_k hp,hg,zero_smul,zero_add]
  have hh := congrFun (h.quiet_i hu x) p
  rw [wave,Pi.mul_apply,pulse_apply,he,← pulse_apply] at hh
  rw [rayWord,beamIn,Pi.mul_apply,mul_assoc,hh,Pi.zero_apply,mul_zero]

end Rift

/-- Projection at `x` of the exterior output combination from the adjusted lift.
This is the vector denoted by `R_i(t,x)` in the final argument. -/
noncomputable abbrev shine (d a b c s i j k t x) :=
  outerScan d c s (rayBeam d a b s i j k t) x

namespace Rift

variable (h : Rift d a b c s k i j r u v g)
include h

theorem read (t x l) : shine d a b c s i j k t x l =
    (t ⬝ᵥ x) * ((if i = l then 1 else 0) + (if k = l then 1 else 0)) +
    rayWord d a b s i j k t ⬝ᵥ tone d c s l x := by
  rw [shine,rayBeam,h.axis_entry,ray_apply h.axes]
  simp only [rayWord,beamIn,dotProduct,Pi.mul_apply,mul_assoc]

theorem read_i (hu : t ⬝ᵥ u = 0) (x) : shine d a b c s i j k t x i = t ⬝ᵥ x := by
  rw [h.read,h.ray_i hu,ite_eq_left rfl,ite_eq_right h.axes.ij,add_zero,add_zero,mul_one]

theorem read_centre (hu : t ⬝ᵥ u = 0) (hv : t ⬝ᵥ v = 0) (x l) :
    shine d a b c s i j k t x l =
      (t ⬝ᵥ x) * ((if i = l then 1 else 0) + (if k = l then 1 else 0)) := by
  rw [h.read,h.ray_zero hu hv,zero_dotProduct,add_zero]

theorem read_even (t x) :
    shine d a b c s i j k t x i + shine d a b c s i j k t x j + shine d a b c s i j k t x k = 0 := by
  rw [h.read,h.read,h.read,ite_eq_left rfl,ite_eq_right h.axes.ij,ite_eq_right h.axes.jk,
    ite_eq_right h.axes.ik,ite_eq_right h.axes.ij.symm,ite_eq_left rfl]
  simp only [add_zero,zero_add,mul_zero,mul_one]
  rw [add_assoc (t ⬝ᵥ x),add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,
    ← dotProduct_add,← dotProduct_add]
  apply sum_eq_zero
  intro p _
  by_cases hn : rayWord d a b s i j k t p = 0
  · rw [hn,zero_mul]
  obtain ⟨hp,hg⟩ := h.live_ray hn
  rw [Pi.add_apply,Pi.add_apply,h.even hp hg,mul_zero]

theorem home (hi : Triad d a b c s i x) (t) :
    SupportedOn (group (outerQ d b s) x) (rayBeam d a b s i j k t) := by
  rw [rayBeam,beamOut,h.shadow_ray]
  exact ExteriorTen.LocalWord.home hi.privateWord _

theorem away (hi : Triad d a b c s i x) (hn : y ≠ x) (t) :
    ∀ p ∈ group (outerQ d b s) y, rayBeam d a b s i j k t p = 0 := by
  rw [rayBeam,beamOut,h.shadow_ray]
  exact ExteriorTen.LocalWord.away hi.privateWord hn _

theorem seen (hi : Triad d a b c s i x) (hu : t ⬝ᵥ u = 0) {z} (hz : t ⬝ᵥ z = 1) :
    shine d a b c s i j k t x ≠ 0 := by
  intro he
  have hh : shine d a b c s i j k t z = 0 := (h.twelve h.ten).own_zero (h.home hi t) he z
  have hr := h.read_i hu z
  rw [hh,hz,Pi.zero_apply] at hr
  exact zero_ne_one hr

theorem centre_hit (hi : Triad d a b c s i x) (hr : t ⬝ᵥ r = 1)
    (hu : t ⬝ᵥ u = 0) (hv : t ⬝ᵥ v = 0) : t ⬝ᵥ x = 1 := by
  apply (bits _).resolve_left
  intro hz
  apply h.seen hi hu hr
  funext l
  rw [h.read_centre hu hv,hz,zero_mul,Pi.zero_apply]

theorem tangent (hi : Triad d a b c s i x) : ∃ t, t ⬝ᵥ x = 0 ∧ t ⬝ᵥ u = 0 ∧ t ⬝ᵥ v = 1 := by
  obtain ⟨z,hr,hu,hv⟩ := h.duals 1 0 0
  obtain ⟨y,_,hy,he⟩ := h.duals 0 0 1
  refine ⟨y + (y ⬝ᵥ x) • z,?_⟩
  simp [add_dotProduct,smul_dotProduct,h.centre_hit hi hr hu hv,hu,hv,hy,he,CharTwo.add_self_eq_zero]

theorem tangent_hit (hi : Triad d a b c s i x) (hx : t ⬝ᵥ x = 0)
    (hu : t ⬝ᵥ u = 0) (hv : t ⬝ᵥ v = 1) :
    shine d a b c s i j k t x j = 1 ∧ shine d a b c s i j k t x k = 1 := by
  have hh := h.read_even t x
  rw [h.read_i hu,hx,zero_add] at hh
  have he := add_right_cancel (hh.trans (CharTwo.add_self_eq_zero _).symm)
  rw [he]
  rw [and_self]
  apply (bits _).resolve_left
  intro hz
  apply h.seen hi hu hv
  funext l
  rcases h.axes.cases l with hl|hl|hl
  · rw [hl,hz,Pi.zero_apply]
  · rw [hl,h.read_i hu,hx,Pi.zero_apply]
  rw [hl,he,hz,Pi.zero_apply]

theorem impossible : False := by
  obtain ⟨x,hi⟩ := h.all i
  obtain ⟨y,hj⟩ := h.all j
  have hn : x ≠ y := by
    rintro rfl
    have hh := h.coord_recover (X := liftTest i) (Y := liftTest j)
      ((h.twelve h.ten).single hj.privateWord hi.privateWord) j
    rw [coord_lift,coord_lift,ite_eq_right h.axes.jk,ite_eq_left rfl] at hh
    exact zero_ne_one hh
  obtain ⟨t,hx,hu,hv⟩ := h.tangent hi
  obtain ⟨z,hr,hs,ht⟩ := h.duals 1 0 0
  have he : shine d a b c s i j k t x = shine d a b c s j i k z x := by
    obtain ⟨ha,hb⟩ := h.tangent_hit hi hx hu hv
    funext l
    rw [h.flip.read_centre ht hs,h.centre_hit hi hr hs ht,one_mul]
    rcases h.axes.cases l with hl|hl|hl
    · rw [hl,hb,ite_eq_right h.axes.ik.symm,ite_eq_left rfl,zero_add]
    · rw [hl,h.read_i hu,hx,ite_eq_right h.axes.jk.symm,ite_eq_right h.axes.ij,zero_add]
    rw [hl,ha,ite_eq_left rfl,ite_eq_right h.axes.ik,add_zero]
  exact h.seen hi hu hv ((h.twelve h.ten).separate (h.home hi t) (h.flip.away hj hn z) he)

end Rift

/-- Two groups of exterior positions give the same nonzero projection despite separation. -/
theorem Tripod.impossible (h : Tripod d a b c s) : False := by
  obtain ⟨_,_,k,hf⟩ := h.fault
  obtain ⟨_,_,hs⟩ := hf.line
  obtain ⟨_,_,H⟩ := two_axes k
  obtain ⟨_,_,hr⟩ := hs.rift H
  exact hr.impossible

end Lemmata.MatmulRank23.Binary
