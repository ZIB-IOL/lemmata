module

public import Lemmata.MatmulRank23.Binary.FullSection

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {k I A B : Type} [Field k] [Fintype I]

theorem dot_zero_rows {m : A → I → k} {z : I → k} (h : ∀ i, z ⬝ᵥ m i = 0)
    {x : I → k} (hx : x ∈ rows m) : z ⬝ᵥ x = 0 := by
  have he : rows m ≤ LinearMap.ker (dotProductBilin k k z) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  exact he hx

theorem vanishes {m : A → I → k} {S : Code k I} {x : I → k} :
    x ∈ perp (rows m * S) ↔ ∀ i, ∀ w ∈ S, (m i * w) ⬝ᵥ x = 0 := by
  refine ⟨fun h i w hw => h _ (Submodule.mul_mem_mul (row_mem m i) hw),?_⟩
  intro h
  change rows m * S ≤ LinearMap.ker ((dotProductBilin k k).flip x)
  exact mul_rows_le h

theorem vanishes_rows {m : A → I → k} {w : B → I → k} {x : I → k} :
    x ∈ perp (rows m * rows w) ↔ ∀ i j, (m i * w j) ⬝ᵥ x = 0 := by
  rw [rows_product]
  constructor
  · intro h i j
    exact h _ (row_mem _ (i,j))
  · intro h y hy
    change y ⬝ᵥ x = 0
    rw [dotProduct_comm]
    apply dot_zero_rows (m := fun p : A × B => m p.1 * w p.2) _ hy
    intro p
    rw [dotProduct_comm, h]

namespace Full

variable [CharP k 2] {a b : PlaneRows k I} {n : Axis × Axis → I → k}
    {Q : Code k I} (h : Full a b n Q)
include h

omit [CharP k 2] in
theorem mixed (t u : k) (i j : Axis) (p : Axis × Axis) :
    (moving a t i * vanishing b u j) ⬝ᵥ n p =
      (u + t) * (if (i,j) = p then 1 else 0) := by
  simp [moving, vanishing, add_mul, mul_add, add_dotProduct, smul_dotProduct, h.pairing]
  split <;> simp

theorem orthogonal (t : k) :
    rows n ≤ perp (rows (moving a t) * (rows (vanishing b t) ⊔ Q)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨p,rfl⟩
  change n p ∈ perp _
  rw [Submodule.mul_sup]
  change _ ⊔ _ ≤ LinearMap.ker ((dotProductBilin k k).flip (n p))
  apply sup_le
  · change n p ∈ perp (rows (moving a t) * rows (vanishing b t))
    rw [vanishes_rows]
    intro i j
    rw [h.mixed, CharTwo.add_self_eq_zero, zero_mul]
  · change n p ∈ perp (rows (moving a t) * Q)
    rw [vanishes]
    intro i q hq
    simp [moving, add_mul, add_dotProduct, smul_dotProduct, h.rel _ _ q hq]

theorem tangent (t : k) :
    Tangent (moving a t) (a 1) (vanishing b t) (b 0) (rows n) Q
      (rows (vanishing b t) ⊔ Q) := by
  refine ⟨le_sup_right,le_sup_left,h.orthogonal t,?_,?_⟩
  · intro x hx i j
    apply sub_eq_zero.mp
    rw [← sub_dotProduct]
    apply dot_zero_rows _ hx
    intro p
    simp [sub_dotProduct, moving, vanishing, add_mul, mul_add, add_dotProduct, smul_dotProduct,
      h.pairing]
  · intro x hx i q hq
    exact dot_zero_rows (h.rel _ _ q hq) hx

theorem square_rows (t : k) : squared (moving a t) = moving a (t*t) := by
  funext i j
  have he (r : Fin 2) : a r i j * a r i j = a r i j := congrFun (h.coeff r i) j
  change (a 0 i j + t * a 1 i j) * (a 0 i j + t * a 1 i j) = a 0 i j + (t*t) * a 1 i j
  rw [← pow_two, CharTwo.add_sq, mul_pow, pow_two, pow_two, pow_two, he, he]

end Full
end Lemmata.MatmulRank23.Binary.Code
