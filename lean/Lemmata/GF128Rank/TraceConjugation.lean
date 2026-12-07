module

public import Lemmata.GF128Rank.TraceWords

@[expose] public section

namespace Lemmata.GF128Rank

open Module LinearMap

noncomputable def conjugateAdjoint (d : GF128) (hd : d ≠ 0) : Operator ≃ₗ[F₂] Operator :=
  let K := scale d⁻¹ (inv_ne_zero hd)
  traceAdjointEquiv.trans (K.arrowCongr K)

theorem conjugateAdjoint_rank (d : GF128) (hd : d ≠ 0) (A : Operator) :
    finrank F₂ (range (conjugateAdjoint d hd A)) = finrank F₂ (range A) := by
  let K := scale d⁻¹ (inv_ne_zero hd)
  exact (rank_arrowCongr K K (traceAdjoint A)).trans (traceAdjoint_rank A)

theorem conjugateAdjoint_slice (d : GF128) (hd : d ≠ 0) (x : GF128) :
    conjugateAdjoint d hd (slice x) = slice x := by
  let K := scale d⁻¹ (inv_ne_zero hd)
  change K.arrowCongr K (traceAdjoint (slice x)) = slice x
  rw [traceAdjoint_slice,scale_conj_slice]

theorem conjugateAdjoint_slices (d : GF128) (hd : d ≠ 0) :
    sliceSpace.map (conjugateAdjoint d hd).toLinearMap = sliceSpace := by
  apply le_antisymm
  · rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
    exact ⟨u,(conjugateAdjoint_slice d hd u).symm⟩
  · rintro _ ⟨u,rfl⟩
    exact ⟨_,⟨u,rfl⟩,conjugateAdjoint_slice d hd u⟩

private theorem conjugateAdjoint_pair (d : GF128) (hd : d ≠ 0) (A : Operator) (x y : GF128) :
    traceDual (d * (conjugateAdjoint d hd A x)) y = traceDual (d * x) (A y) := by
  let K := scale d⁻¹ (inv_ne_zero hd)
  change traceDual (d * (K.arrowCongr K (traceAdjoint A) x)) y = _
  change traceDual (d * (d⁻¹ * traceAdjoint A (d⁻¹⁻¹ * x))) y = _
  rw [inv_inv, ← mul_assoc, mul_inv_cancel₀ hd, one_mul, traceAdjoint_pair]

theorem conjugateAdjoint_involution (d : GF128) (hd : d ≠ 0) (A : Operator) :
    conjugateAdjoint d hd (conjugateAdjoint d hd A) = A := by
  ext x
  apply mul_left_cancel₀ hd
  apply traceDual.injective
  ext y
  calc
    _ = traceDual (d * x) (conjugateAdjoint d hd A y) := conjugateAdjoint_pair _ _ _ _ _
    _ = traceDual (d * (conjugateAdjoint d hd A y)) x := by
      rw [traceDual_apply,traceDual_apply]
      ring_nf
    _ = traceDual (d * y) (A x) := conjugateAdjoint_pair _ _ _ _ _
    _ = _ := by
      rw [traceDual_apply,traceDual_apply]
      ring_nf

end Lemmata.GF128Rank
