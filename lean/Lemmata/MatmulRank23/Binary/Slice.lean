module

public import Lemmata.MatmulRank23.Binary.Point

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Finset Module

variable {I : Type} [Fintype I]

def flat (a : PlaneRows F₂ I) (p : ShortIndex) := a p.1 p.2

abbrev plane (a : PlaneRows F₂ I) := rows (flat a)

structure Slice (a b : PlaneRows F₂ I) (n : Axis × Axis → I → F₂)
    (q : Axis → I → F₂) : Prop where
  pairing : ∀ r s i j p, (a r i * b s j) ⬝ᵥ n p =
    if r = s ∧ (i,j) = p then 1 else 0
  rel : ∀ r i j p, (a r i * q j) ⬝ᵥ n p = 0

def shortSide (d : Bool) (b : Labels) (p : Axis) : PlaneRows F₂ (Fin 22) :=
  fun r j => coord d b j (p.succAbove r)

theorem _root_.Lemmata.MatmulRank23.Binary.Oriented.slice {a b c : Labels}
    {d : Bool} (h : Oriented d a b c) {u : Vec} {p : Axis} (hp : u p = 1) :
    Slice (projected d a u p) (shortSide d b p) (table d c) (lost d b u) := by
  constructor
  · intro r t i j k
    simp [projected,shortSide,add_mul,add_dotProduct,smul_dotProduct,h _ _ _ _ _, (Fin.succAbove_ne p t).symm]
  · intro r i j k
    simp only [projected,add_mul,smul_mul_assoc,add_dotProduct,smul_dotProduct,h.lost_pair,hp,smul_eq_mul]
    split <;> simp [CharTwo.add_self_eq_zero]

namespace Slice

variable {a b : PlaneRows F₂ I} {n : Axis × Axis → I → F₂} {q : Axis → I → F₂}
    (h : Slice a b n q)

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

theorem dim : finrank F₂ (plane a) = 6 := by
  let f := fun p : ShortIndex => b p.1 0 * n (p.2,0)
  have he (p u : ShortIndex) : f p ⬝ᵥ flat a u = if p = u then 1 else 0 := by
    have hh : f p ⬝ᵥ flat a u = (a u.1 u.2 * b p.1 0) ⬝ᵥ n (p.2,0) := by
      simp [f,flat,dotProduct,mul_comm,mul_assoc]
    rw [hh,h.pairing]
    simp [Prod.ext_iff,eq_comm]
  rw [plane,dual_dim he,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

theorem orthogonal : plane a * rows q ≤ perp (rows n) := by
  rw [rows_product]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨⟨r,i⟩,j⟩,rfl⟩ y hy
  exact (dotProduct_comm _ _).trans (dot_zero_rows (h.rel r i j) hy)

end Slice
end Lemmata.MatmulRank23.Binary.Code
