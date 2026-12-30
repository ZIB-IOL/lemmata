module

public import Lemmata.MatmulRank23.Binary.Frobenius
public import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {k I A : Type} [Field k] [Fintype I]

/-- Dual rows isolate coefficients, even when the generating family
is presented as the span of a rectangular array. -/
theorem dual_eval [Fintype A] [DecidableEq A] {n l : A → I → k}
    (hd : ∀ i j, l i ⬝ᵥ n j = if i = j then 1 else 0) (c : A → k) (i : A) :
    l i ⬝ᵥ (∑ j, c j • n j) = c i := by
  simp [dotProduct_sum, dotProduct_smul, hd]

theorem dual_dim [Fintype A] [DecidableEq A] {n l : A → I → k}
    (hd : ∀ i j, l i ⬝ᵥ n j = if i = j then 1 else 0) :
    finrank k (rows n) = Fintype.card A := by
  apply finrank_span_eq_card
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  rw [← dual_eval hd g i,hg,dotProduct_zero]

theorem dual_zero [Fintype A] [DecidableEq A] {n l : A → I → k}
    (hd : ∀ i j, l i ⬝ᵥ n j = if i = j then 1 else 0)
    {x : I → k} (hx : x ∈ rows n) (hz : ∀ i, l i ⬝ᵥ x = 0) : x = 0 := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hx
  have he (i : A) := (dual_eval hd c i).symm.trans (hz i)
  simp [he]

abbrev Axis := Fin 3
abbrev PlaneRows (k I : Type) := Fin 2 → Axis → I → k

/-- Two-column multiplication with three inner indices, tested on
three rows. The subspace Q records the lost column. -/
structure Full (a b : PlaneRows k I) (n : Axis × Axis → I → k) (Q : Code k I) : Prop where
  binary : ∀ p, n p * n p = n p
  coeff : ∀ r i, a r i * a r i = a r i
  pairing : ∀ r s i j p, (a r i * b s j) ⬝ᵥ n p =
    if r = s ∧ (i,j) = p then 1 else 0
  rel : ∀ r i, ∀ q ∈ Q, ∀ p, (a r i * q) ⬝ᵥ n p = 0

def moving (a : PlaneRows k I) (t : k) : Axis → I → k := fun i => a 0 i + t • a 1 i

def vanishing (b : PlaneRows k I) (t : k) : Axis → I → k := fun j => t • b 0 j + b 1 j

namespace Full

variable {a b : PlaneRows k I} {n : Axis × Axis → I → k} {Q : Code k I}
    (h : Full a b n Q)
include h

theorem physical (t : k) (p q : Axis × Axis) :
    (moving a t p.1 * b 0 p.2) ⬝ᵥ n q = if p = q then 1 else 0 := by
  simp [moving, add_mul, add_dotProduct, smul_dotProduct, h.pairing]

theorem first_dim : finrank k (rows n) = 9 := by
  have hh := dual_dim (l := fun p : Axis × Axis => moving a 0 p.1 * b 0 p.2) (n := n) (h.physical 0)
  rw [hh,Fintype.card_prod,Fintype.card_fin]

theorem kernel (t : k) :
    rows n ⊓ LinearMap.ker (readout (moving a t) (b 0)) = ⊥ := by
  rw [← disjoint_iff, Submodule.disjoint_def]
  intro x hx hz
  have he : readout (moving a t) (b 0) x = 0 := hz
  exact dual_zero (l := fun p : Axis × Axis => moving a t p.1 * b 0 p.2) (h.physical t) hx
    (fun p => congrFun (congrFun he p.1) p.2)

theorem second_dual (t : k) (i j : Axis) :
    (a 1 0 * n (0,i)) ⬝ᵥ vanishing b t j = if i = j then 1 else 0 := by
  have hh (r : Fin 2) : (a 1 0 * n (0,i)) ⬝ᵥ b r j =
      (a 1 0 * b r j) ⬝ᵥ n (0,i) := by
    simp [dotProduct,mul_assoc,mul_comm]
  simp [vanishing, dotProduct_add, dotProduct_smul, hh, h.pairing, eq_comm]

theorem second_dim (t : k) :
    finrank k (rows (vanishing b t) ⊔ Q : Code k I) = 3 + finrank k Q := by
  have hd := h.second_dual t
  let l := fun i => a 1 0 * n (0,i)
  have he : Disjoint (rows (vanishing b t)) Q := by
    rw [Submodule.disjoint_def]
    intro x hx hq
    apply dual_zero (l := l) hd hx
    intro i
    simpa [dotProduct,mul_assoc,mul_comm,mul_left_comm,l] using h.rel 1 0 x hq (0,i)
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (rows (vanishing b t)) Q
  rw [he.eq_bot, finrank_bot, Nat.add_zero, dual_dim (l := l) hd, Fintype.card_fin] at hh
  exact hh

end Full
end Lemmata.MatmulRank23.Binary.Code
