module

public import Lemmata.MatmulRank23.Binary.Recover

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

abbrev idx (r : Fin 2) : Axis := r.castSucc

def edge (r : Fin 2) (t : Axis) : Axis := if r = 0 then t else t + 1

variable {k I : Type} [Field k] [Fintype I]

/-- The first three evaluation words encode the two-by-two symmetric
part of a five-dimensional section. The remaining two form a free row. -/
structure Hankel (a : Axis → I → k) (f : Fin 2 → I → k) (b : PlaneRows k I)
    (n : Axis × Axis → I → k) (Q : Code k I) : Prop where
  top : ∀ i r j p, (a i * b r j) ⬝ᵥ n p =
    if p.1 ≠ 2 ∧ edge r p.1 = i ∧ j = p.2 then 1 else 0
  last : ∀ r s j p, (f r * b s j) ⬝ᵥ n p = if r = s ∧ (2,j) = p then 1 else 0
  atop : ∀ i, ∀ q ∈ Q, ∀ p, (a i * q) ⬝ᵥ n p = 0
  alast : ∀ i, ∀ q ∈ Q, ∀ p, (f i * q) ⬝ᵥ n p = 0

def pencil (a : Axis → I → k) (f : Fin 2 → I → k) (t : k) : Fin 2 → I → k :=
  ![a 0 + t • a 1 + (t*t) • a 2,f 0 + t • f 1]

def tangentRow (a : Axis → I → k) (f : Fin 2 → I → k) : Fin 2 → I → k :=
  ![a 1,f 1]

def anchor (p : ShortIndex) : Axis × Axis := (if p.1 = 0 then 0 else 2,p.2)

namespace Hankel

variable {a : Axis → I → k} {f : Fin 2 → I → k} {b : PlaneRows k I}
    {n : Axis × Axis → I → k} {Q : Code k I} (h : Hankel a f b n Q)
include h

theorem rel (t : k) (i) (q : I → k) (hq : q ∈ Q) (p) :
    (pencil a f t i * q) ⬝ᵥ n p = 0 := by
  fin_cases i <;> simp [pencil,add_mul,add_dotProduct,smul_dotProduct,h.atop _ q hq,h.alast _ q hq]

theorem read_top (t : k) (j : Axis) (p : Axis × Axis) :
    (pencil a f t 0 * b 0 j) ⬝ᵥ n p =
      (if (0,j) = p then 1 else 0) + t * (if (1,j) = p then 1 else 0) := by
  obtain ⟨i,u⟩ := p
  fin_cases i <;> simp [pencil,add_mul,add_dotProduct,smul_dotProduct,h.top,edge]

theorem read_free (t : k) (j : Axis) (p : Axis × Axis) :
    (pencil a f t 1 * b 0 j) ⬝ᵥ n p = if (2,j) = p then 1 else 0 := by
  simp [pencil,add_mul,add_dotProduct,smul_dotProduct,h.last]

theorem read_next (t : k) (i : Fin 2) (j : Axis) (p : Axis × Axis) :
    (pencil a f t i * b 1 j) ⬝ᵥ n p = t * ((pencil a f t i * b 0 j) ⬝ᵥ n p) := by
  obtain ⟨r,u⟩ := p
  fin_cases i <;> fin_cases r <;>
    simp [pencil,add_mul,add_dotProduct,smul_dotProduct,h.top,h.last,edge]

end Hankel
end Lemmata.MatmulRank23.Binary.Code
