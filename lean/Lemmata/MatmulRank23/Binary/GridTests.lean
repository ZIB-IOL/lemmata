module

public import Lemmata.MatmulRank23.Binary.JetCost
public import Lemmata.MatmulRank23.Binary.ZoneSplit

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A B : Type} [Fintype I] [Fintype A] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : B → I → F₂} {u : ShortIndex → A}
    {s : Finset I} {x y : Cell}
    (h : Square g b n q u)

def test (g : Grid I) (x : Cell) : I → F₂ := ∑ r, ∑ i, x r i • g r i

def probe (b : PlaneRows F₂ I) (v : Pair) (j : Axis) : I → F₂ := ∑ r, v r • b r j

def mix (x : Cell) (v : Pair) : Pair := fun i => ∑ r, x r i * v r

structure Jet (x y : Cell) (v w : Pair) (z : Fin 2 → Pair) : Prop where
  vanish : mix x v = 0
  deriv : mix y v = mix x w
  full : ∀ i j, mix y (z i) j = if i = j then 1 else 0
  pivot : ∃ i, mix y v i = 1

include h

theorem Square.test_eval {f : I → F₂} (hf : f ∈ rows n) (x : Cell) (v : Pair) (j : Axis) :
    (test g x * probe b v j) ⬝ᵥ f =
      ∑ i, mix x v i * ((g 0 i * b 0 j) ⬝ᵥ f) := by
  simp [test,probe,mix,add_mul,mul_add,add_dotProduct,smul_dotProduct,h.read hf 1 0,
    h.read hf 0 1,h.read hf 1 1]; ring

omit [Fintype A] in
theorem Square.test_extra (x : Cell) {w : I → F₂} (hw : w ∈ rows q) :
    test g x * w ∈ perp (rows n) := by
  intro f hf
  change f ⬝ᵥ _ = 0
  rw [dotProduct_comm]
  apply dot_zero_rows _ hf
  intro p
  have he (r i) := mem_relations.mp (h.le_relations hw) r i p
  simp [test,add_mul,add_dotProduct,smul_dotProduct,he]

omit [Fintype A] in
theorem Square.test_right (x : Cell) (v : Pair) (j : Axis) (p : ShortIndex) :
    (test g x * probe b v j) ⬝ᵥ n (u p) =
      if j = p.2 then mix x v p.1 else 0 := by
  obtain ⟨i,l⟩ := p
  fin_cases i <;> by_cases hj : j = l <;>
    simp [test,probe,mix,add_mul,mul_add,add_dotProduct,smul_dotProduct,h.balanced 1 0,
      h.balanced 0 1,h.balanced 1 1,h.right,hj] <;> ring

end Lemmata.MatmulRank23.Binary.Code
