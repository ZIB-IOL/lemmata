module

/-
Copyright 2026 Andrey Ivanov. Licensed under Apache-2.0.
Adapted from Conductor and ConductorOrthogonality, revision
bcb9b1d3cfb03a7286d5494b4a1fdafe027d2777. The notation, imports, proofs
and namespace have been changed for the binary block argument.
-/

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Module

abbrev Code (k I : Type) [Field k] := Submodule k (I → k)

namespace Code

variable {k I : Type} [Field k] {M N D : Code k I}

theorem mem_div {x : I → k} : x ∈ N / M ↔ ∀ m ∈ M, m * x ∈ N := by
  simp only [Submodule.mem_div_iff_forall_mul_mem, mul_comm]

theorem mul_div_le (M N : Code k I) : M * (N / M) ≤ N := by
  rw [mul_comm, ← Submodule.le_div_iff_mul_le]

variable [Fintype I]

abbrev perp (N : Code k I) : Code k I := N.orthogonalBilin (dotProductBilin k k)

theorem mem_perp {x : I → k} : x ∈ perp N ↔ ∀ y ∈ N, y ⬝ᵥ x = 0 := Iff.rfl

theorem perp_mul (M N : Code k I) : perp (M * N) = perp N / M := by
  ext x
  rw [mem_div]
  constructor
  · intro hx m hm y hy
    have hh := hx (m * y) (Submodule.mul_mem_mul hm hy)
    simpa [dotProductBilin, dotProduct, mul_assoc, mul_comm, mul_left_comm] using hh
  · intro hx
    change M * N ≤ ((dotProductBilin k k).flip x).ker
    apply Submodule.mul_le.mpr
    intro m hm y hy
    change (m * y) ⬝ᵥ x = 0
    simpa [dotProductBilin, dotProduct, mul_assoc, mul_comm, mul_left_comm] using hx m hm y hy

theorem perp_dim (N : Code k I) : finrank k (perp N) + finrank k N = Fintype.card I := by
  classical
  have hn : (dotProductBilin k k : (I → k) →ₗ[k] (I → k) →ₗ[k] k).Nondegenerate := by
    constructor <;> intro x hx <;> ext i <;> simpa [dotProductBilin] using hx (Pi.single i 1)
  have he := LinearMap.BilinForm.finrank_orthogonal hn N
  change finrank k (perp N) = finrank k (I → k) - finrank k N at he
  rw [he, Nat.sub_add_cancel N.finrank_le, finrank_pi]

theorem perp_anti (h : M ≤ N) : perp N ≤ perp M :=
  fun _ hx y hy => hx y (h hy)

theorem perp_perp (N : Code k I) : perp (perp N) = N := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · intro x hx y hy
    rw [mem_perp] at hy
    change y ⬝ᵥ x = 0
    rw [dotProduct_comm, hy x hx]
  · have := perp_dim N
    have := perp_dim (perp N)
    omega

end Code
end Lemmata.MatmulRank23.Binary
