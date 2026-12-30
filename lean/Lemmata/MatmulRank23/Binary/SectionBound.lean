module

public import Lemmata.MatmulRank23.Binary.Moving

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code.Full

open Module Finset

variable {k I : Type} [Field k] [CharP k 2] [Fintype I] {a b : PlaneRows k I}
    {n : Axis × Axis → I → k} {Q : Code k I} (h : Full a b n Q)
include h

theorem separation {t u : k} (ht : u ≠ t) :
    rows n ⊓ perp (rows (moving a t) * (perp (rows n) / rows (moving a u))) = ⊥ := by
  rw [← disjoint_iff, Submodule.disjoint_def]
  intro x hx hz
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hx
  have hc (p : Axis × Axis) : c p = 0 := by
    have hh := vanishes.mp hz p.1 (vanishing b u p.2)
      ((h.tangent u).le_J (Submodule.mem_sup_left (row_mem _ _)))
    rw [dotProduct_sum] at hh
    simp only [dotProduct_smul, h.mixed, smul_eq_mul, mul_ite, mul_one, mul_zero,
      sum_ite_eq, mem_univ, ite_true, Prod.mk.eta] at hh
    exact (mul_eq_zero.mp hh).resolve_right (CharTwo.add_eq_zero.not.mpr ht)
  simp [hc]

theorem covers {t : k} (ht : t*t ≠ t) (ha : ∀ j, ∃ r i, a r i j ≠ 0) :
    Covers (moving a t) := by
  intro j
  obtain ⟨r,i,hi⟩ := ha j
  refine ⟨i,?_⟩
  have he (r : Fin 2) : a r i j = 0 ∨ a r i j = 1 := by
    have hh : a r i j * a r i j = a r i j := congrFun (h.coeff r i) j
    by_cases hz : a r i j = 0
    · exact Or.inl hz
    exact Or.inr (mul_left_cancel₀ hz (hh.trans (mul_one _).symm))
  have h0 : t ≠ 0 := fun h => ht (by rw [h,zero_mul])
  have h1 : t ≠ 1 := fun h => ht (by rw [h,one_mul])
  change a 0 i j + t * a 1 i j ≠ 0
  rcases he 0 with h₀|h₀ <;> rcases he 1 with h₁|h₁
  · fin_cases r <;> simp_all
  · simpa [h₀,h₁] using h0
  · simp [h₀,h₁]
  · simpa [h₀,h₁,CharTwo.add_eq_zero] using Ne.symm h1

/-- Full two-column lower bound and the squaring constraint, with the
two excesses measured by product and multiplier spaces. -/
theorem estimate [Infinite k] {t : k} (ht : t*t ≠ t)
    (ha : ∀ j, ∃ r i, a r i j ≠ 0) :
    let M := rows (moving a t)
    let J := perp (rows n) / M
    15 + finrank k Q ≤ Fintype.card I ∧
    4 * (finrank k (M * Q) - finrank k Q) +
      5 * (finrank k J - (3 + finrank k Q)) ≤
      3 + 9 * (Fintype.card I - (15 + finrank k Q)) := by
  have he := (h.tangent t).square_bound (h.covers ht ha) h.first_dim (h.kernel t)
    (h.second_dim t) (squared_J _ h.binary).le
    (by rw [h.square_rows]; exact le_sup_right.trans (h.tangent _).le_J)
    (by rw [h.square_rows]; exact h.separation ht)
  rw [h.second_dim] at he
  exact he

end Lemmata.MatmulRank23.Binary.Code.Full
