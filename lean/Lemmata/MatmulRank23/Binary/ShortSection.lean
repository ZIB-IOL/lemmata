module

public import Lemmata.MatmulRank23.Binary.Moving

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

abbrev ShortIndex := Fin 2 × Axis

variable {k I A : Type} [Field k] [Fintype I]

/-- Equations on an arbitrary parametrized two-row section. The six
distinguished first words give a right inverse for the physical readout. -/
structure ShortSection (m dm : Fin 2 → I → k) (w v : Axis → I → k)
    (n : A → I → k) (Q : Code k I) (u : ShortIndex → A) : Prop where
  vanish : ∀ i j p, (m i * w j) ⬝ᵥ n p = 0
  rel : ∀ i, ∀ q ∈ Q, ∀ p, (m i * q) ⬝ᵥ n p = 0
  deriv : ∀ i j p, (dm i * w j) ⬝ᵥ n p = (m i * v j) ⬝ᵥ n p
  fixed : ∀ i, ∀ q ∈ Q, ∀ p, (dm i * q) ⬝ᵥ n p = 0
  right : ∀ i j p, (m i * v j) ⬝ᵥ n (u p) = if (i,j) = p then 1 else 0

namespace ShortSection

variable {m dm : Fin 2 → I → k} {w v : Axis → I → k} {n : A → I → k}
    {Q : Code k I} {u : ShortIndex → A} (h : ShortSection m dm w v n Q u)
include h

theorem tangent : Tangent m dm w v (rows n) Q (rows w ⊔ Q) := by
  refine ⟨le_sup_right,le_sup_left,?_,?_,?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    change n p ∈ perp _
    rw [Submodule.mul_sup]
    change _ ⊔ _ ≤ LinearMap.ker ((dotProductBilin k k).flip (n p))
    exact sup_le (vanishes_rows.mpr fun i j => h.vanish i j p)
      (vanishes.mpr fun i q hq => h.rel i q hq p)
  · intro x hx i j
    apply sub_eq_zero.mp
    rw [← sub_dotProduct]
    apply dot_zero_rows _ hx
    intro p
    rw [sub_dotProduct,h.deriv,sub_self]
  · intro x hx i q hq
    exact dot_zero_rows (h.fixed _ q hq) hx

theorem second_dim : finrank k (rows w ⊔ Q : Code k I) = 3 + finrank k Q := by
  let l := fun j => dm 0 * n (u (0,j))
  have hd (i j : Axis) : l i ⬝ᵥ w j = if i = j then 1 else 0 := by
    have hh : l i ⬝ᵥ w j = (dm 0 * w j) ⬝ᵥ n (u (0,i)) := by
      simp [l,dotProduct,mul_comm,mul_assoc]
    rw [hh,h.deriv,h.right]
    simp [eq_comm]
  have he : Disjoint (rows w) Q := by
    rw [Submodule.disjoint_def]
    intro x hx hq
    apply dual_zero (l := l) hd hx
    intro j
    simpa [dotProduct,mul_comm,mul_left_comm,mul_assoc,l] using h.fixed 0 x hq (u (0,j))
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (rows w) Q
  rw [he.eq_bot, finrank_bot, Nat.add_zero, dual_dim (l := l) hd, Fintype.card_fin] at hh
  exact hh

theorem readout_top : (rows n).map (readout m v) = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro x
  refine ⟨∑ p : ShortIndex, x p.1 p.2 • n (u p),Submodule.sum_mem _
    (fun p _ => Submodule.smul_mem _ _ (row_mem n _)),?_⟩
  funext i j
  change (m i * v j) ⬝ᵥ (∑ p : ShortIndex, x p.1 p.2 • n (u p)) = x i j
  simp [dotProduct_sum,dotProduct_smul,h.right]

theorem cost [Infinite k] (hm : Covers m) :
    finrank k (rows n) + 5 + finrank k Q ≤ Fintype.card I := by
  have he := map_dim (rows n) (readout m v)
  rw [h.readout_top, finrank_top, finrank_pi_fintype] at he
  simp at he
  exact (h.tangent.two_cost hm h.second_dim (by omega)).1

end ShortSection
end Lemmata.MatmulRank23.Binary.Code
