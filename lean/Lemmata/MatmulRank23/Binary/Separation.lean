module

public import Lemmata.MatmulRank23.Binary.TightProduct

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {k I : Type} [Field k] [CharP k 2]

omit [CharP k 2] in
/-- Two evaluations differing by one recover the two columns. -/
theorem recover_columns {t : k} {S : Code k I} {x y : I → k}
    (ht : x + t • y ∈ S) (hu : x + (t+1) • y ∈ S) : x ∈ S ∧ y ∈ S := by
  rw [add_smul, one_smul, ← add_assoc] at hu
  have hh : y ∈ S := by
    simpa using S.sub_mem hu ht
  exact ⟨by simpa using S.sub_mem ht (S.smul_mem t hh), hh⟩

theorem shift_parameter {t : k} (ht : t*t ≠ t) : (t+1)*(t+1) ≠ t+1 := by
  rw [← pow_two, CharTwo.add_sq, one_pow, pow_two]
  exact fun h => ht (add_right_cancel h)

namespace Full

variable [Fintype I] {a b : PlaneRows k I} {n : Axis × Axis → I → k} {Q : Code k I}
    (h : Full a b n Q)
include h

omit [CharP k 2] in
theorem off_axis {x : I → k} {t : k} (hx : x ∈ rows (vanishing b t) ⊔ Q)
    (r : Fin 2) {i j : Axis} (hij : i ≠ j) (l : Axis) :
    (a r i * n (j,l)) ⬝ᵥ x = 0 := by
  obtain ⟨y,hy,q,hq,rfl⟩ := Submodule.mem_sup.mp hx
  rw [dotProduct_add]
  have hq' : (a r i * n (j,l)) ⬝ᵥ q = 0 := by
    simpa [dotProduct,mul_comm,mul_left_comm,mul_assoc] using h.rel r i q hq (j,l)
  rw [hq',add_zero]
  apply dot_zero_rows _ hy
  intro u
  have hh (s : Fin 2) : (a r i * n (j,l)) ⬝ᵥ b s u = 0 := by
    have := h.pairing r s i u (j,l)
    simpa [dotProduct,mul_comm,mul_left_comm,mul_assoc,hij] using this
  simp [vanishing,dotProduct_add,dotProduct_smul,hh]

omit [CharP k 2] in
theorem detect {x : I → k} {t : k} (hx : x ∈ rows (vanishing b t) ⊔ Q)
    (i : Axis) (hz : ∀ l, (a 1 i * n (i,l)) ⬝ᵥ x = 0) : x ∈ Q := by
  obtain ⟨y,hy,q,hq,rfl⟩ := Submodule.mem_sup.mp hx
  have he (j l : Axis) :
      (a 1 i * n (i,j)) ⬝ᵥ vanishing b t l = if j = l then 1 else 0 := by
    have hh (s : Fin 2) : (a 1 i * n (i,j)) ⬝ᵥ b s l =
        (a 1 i * b s l) ⬝ᵥ n (i,j) := by simp [dotProduct,mul_comm,mul_assoc]
    simp [vanishing,dotProduct_add,dotProduct_smul,hh,h.pairing,eq_comm]
  have hy0 : y = 0 := by
    apply dual_zero (l := fun j => a 1 i * n (i,j)) he hy
    intro l
    have hq' : (a 1 i * n (i,l)) ⬝ᵥ q = 0 := by
      simpa [dotProduct,mul_comm,mul_left_comm,mul_assoc] using h.rel 1 i q hq (i,l)
    simpa [dotProduct_add,hq'] using hz l
  rwa [hy0,zero_add]

variable [Infinite k] (ha : ∀ j, ∃ r i, a r i j ≠ 0) (he : Fintype.card I = 15 + finrank k Q)
include ha he

theorem tight_move {t : k} (ht : t*t ≠ t) (j : Axis) {q : I → k} (hq : q ∈ Q) :
    moving a t j * q ∈ Q := by
  apply h.detect (h.tight ht ha he (Submodule.mul_mem_mul (row_mem _ _) hq)) (j+1)
  intro l
  have hj : j ≠ j+1 := by revert j; decide
  have hz (r : Fin 2) : (a r j * n (j+1,l)) ⬝ᵥ (a 1 (j+1) * q) = 0 := by
    let S := LinearMap.ker (dotProductBilin k k (a r j * n (j+1,l)))
    have hh (u : k) (hu : u*u ≠ u) : a 0 (j+1) * q + u • (a 1 (j+1) * q) ∈ S := by
      rw [← smul_mul_assoc, ← add_mul]
      exact h.off_axis (h.tight hu ha he
        (Submodule.mul_mem_mul (row_mem _ (j+1)) hq)) r hj l
    exact (recover_columns (hh t ht) (hh _ (shift_parameter ht))).2
  have hw (r : Fin 2) : (a 1 (j+1) * n (j+1,l)) ⬝ᵥ (a r j * q) = 0 := by
    simpa [dotProduct,mul_comm,mul_left_comm,mul_assoc] using hz r
  simp [moving, add_mul, dotProduct_add, dotProduct_smul, hw]

theorem stable {t : k} (ht : t*t ≠ t) (r : Fin 2) (j : Axis)
    {q : I → k} (hq : q ∈ Q) : a r j * q ∈ Q := by
  have hh (u : k) (hu : u*u ≠ u) : a 0 j * q + u • (a 1 j * q) ∈ Q := by
    rw [← smul_mul_assoc, ← add_mul]
    exact h.tight_move ha he hu j hq
  have hh' := recover_columns (hh _ ht) (hh _ (shift_parameter ht))
  fin_cases r
  · exact hh'.1
  · exact hh'.2

end Full
end Lemmata.MatmulRank23.Binary.Code
