module

public import Lemmata.MatmulRank23.Binary.SectionBound
public import Lemmata.MatmulRank23.Binary.Statement
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.RatFunc.Basic

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

abbrev Ext := RatFunc F₂

instance extInfinite : Infinite Ext :=
  Infinite.of_injective _ (RatFunc.algebraMap_injective F₂)

theorem exists_parameter : ∃ t : Ext, t*t ≠ t := by
  classical
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset ({0,1} : Finset Ext)
  simp at ht
  exact ⟨t, fun he => ht.2 (mul_left_cancel₀ ht.1 (he.trans (mul_one t).symm))⟩

variable {I A : Type} [Fintype I]

noncomputable def extend (x : I → F₂) : I → Ext := algebraMap F₂ Ext ∘ x

theorem extend_mul_dot (x y z : I → F₂) :
    (extend x * extend y) ⬝ᵥ extend z = algebraMap F₂ Ext ((x * y) ⬝ᵥ z) := by
  rw [RingHom.map_dotProduct]
  simp [extend, dotProduct]

omit [Fintype I] in
theorem extend_binary (x : I → F₂) : extend x * extend x = extend x := by
  funext i
  have he : x i * x i = x i := (show ∀ z : F₂, z*z = z by decide) _
  simp [extend, ← map_mul, he]

theorem extend_dim [Fintype A] (q : A → I → F₂) :
    finrank Ext (rows (extend ∘ q)) = finrank F₂ (rows q) :=
  rows_change (algebraMap F₂ Ext) q

/-- Coordinate equations on the surviving positions. -/
structure Binary (a b : PlaneRows F₂ I) (n : Axis × Axis → I → F₂) (q : A → I → F₂) :
    Prop where
  pairing : ∀ r s i j p, (a r i * b s j) ⬝ᵥ n p =
    if r = s ∧ (i,j) = p then 1 else 0
  rel : ∀ r i j p, (a r i * q j) ⬝ᵥ n p = 0
  seen : ∀ j, ∃ r i, a r i j ≠ 0

namespace Binary

variable {a b : PlaneRows F₂ I} {n : Axis × Axis → I → F₂} {q : A → I → F₂}
    (h : Binary a b n q)

include h

theorem full : Full (fun r => extend ∘ a r) (fun r => extend ∘ b r)
    (extend ∘ n) (rows (extend ∘ q)) := by
  refine ⟨fun _ => extend_binary _,fun _ _ => extend_binary _,?_,?_⟩
  · intro r s i j p
    simp [extend_mul_dot, h.pairing, apply_ite (algebraMap F₂ Ext)]
  · intro r i y hy p
    have hh : (extend (a r i) * extend (n p)) ⬝ᵥ y = 0 := by
      apply dot_zero_rows _ hy
      intro j
      rw [Function.comp_apply, extend_mul_dot]
      have he : (a r i * n p) ⬝ᵥ q j = (a r i * q j) ⬝ᵥ n p := by
        simp [dotProduct,mul_comm,mul_left_comm]
      rw [he,h.rel,map_zero]
    simpa [dotProduct,mul_assoc,mul_comm] using hh

theorem seen_ext : ∀ j, ∃ r i, (extend ∘ a r) i j ≠ 0 := by
  intro j
  obtain ⟨r,i,hi⟩ := h.seen j
  exact ⟨r,i,by simp [extend, hi]⟩

theorem cost [Fintype A] : 15 + finrank F₂ (rows q) ≤ Fintype.card I := by
  obtain ⟨t,ht⟩ := exists_parameter
  rw [← extend_dim]
  exact (h.full.estimate ht h.seen_ext).1

end Binary
end Lemmata.MatmulRank23.Binary.Code
