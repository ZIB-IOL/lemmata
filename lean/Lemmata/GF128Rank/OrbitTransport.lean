module

public import Lemmata.GF128Rank.PlaneNormalization

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule

/-- The iterate of the common Frobenius as an algebra equivalence. -/
noncomputable def frobeniusPower : ℕ → GF128 ≃ₐ[F₂] GF128
  | 0 => AlgEquiv.refl
  | n + 1 => (frobeniusPower n).trans frobenius

theorem frobeniusPower_apply (n : ℕ) (x : GF128) :
    frobeniusPower n x = (frobenius^[n]) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [frobeniusPower, AlgEquiv.trans_apply, ih, Function.iterate_succ_apply']

/-- The operator-space symmetry implementing a field dilation and common Frobenius. -/
noncomputable def planeOperatorSymmetry (s : GF128) (hs : s ≠ 0) (n : ℕ) :
    Operator ≃ₗ[F₂] Operator :=
  (frobeniusPower n).toLinearEquiv.arrowCongr
    ((frobeniusPower n).toLinearEquiv.trans (scale s hs))

theorem planeOperatorSymmetry_slice (s : GF128) (hs : s ≠ 0) (n : ℕ) (x : GF128) :
    planeOperatorSymmetry s hs n (slice x) = slice (s * (frobenius^[n]) x) := by
  ext y
  let f := frobeniusPower n
  change s * f (x * f.symm y) = (s * (frobenius^[n]) x) * y
  rw [← frobeniusPower_apply]
  change s * f (x * f.symm y) = (s * f x) * y
  simp [mul_assoc]

theorem planeOperatorSymmetry_sliceSpace (s : GF128) (hs : s ≠ 0) (n : ℕ) :
    sliceSpace.map (planeOperatorSymmetry s hs n).toLinearMap = sliceSpace := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, (planeOperatorSymmetry_slice s hs n x).symm⟩
  · rintro _ ⟨x, rfl⟩
    let y := (frobeniusPower n).symm (s⁻¹ * x)
    refine ⟨slice y, ⟨y, rfl⟩, ?_⟩
    change planeOperatorSymmetry s hs n (slice y) = slice x
    rw [planeOperatorSymmetry_slice, ← frobeniusPower_apply]
    congr 1
    simp [y, hs]

/-- Matrix-axis equivalences preserve operator rank. -/
theorem rank_arrowCongr (L R : GF128 ≃ₗ[F₂] GF128) (A : Operator) :
    finrank F₂ (LinearMap.range (L.arrowCongr R A)) = finrank F₂ (LinearMap.range A) := by
  have he : LinearMap.range (L.arrowCongr R A) =
      (LinearMap.range A).map R.toLinearMap := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      exact ⟨A (L.symm y), ⟨_, rfl⟩, rfl⟩
    · rintro _ ⟨v, ⟨y, rfl⟩, rfl⟩
      refine ⟨L y, ?_⟩
      change R (A (L.symm (L y))) = R (A y)
      rw [L.symm_apply_apply]
  rw [he, R.finrank_map_eq]

/-- Transporting a basis by a matrix-axis equivalence preserves rank-one
terms, independence, and the requirement that its span contain the slices. -/
theorem transport_slice_basis {ι : Type*} (L R : GF128 ≃ₗ[F₂] GF128)
    (hV : sliceSpace.map (L.arrowCongr R).toLinearMap = sliceSpace)
    (A : ι → Operator) (hA : ∀ i, IsRankOne (A i))
    (hli : LinearIndependent F₂ A) (hS : sliceSpace ≤ span F₂ (Set.range A)) :
    (∀ i, IsRankOne ((L.arrowCongr R ∘ A) i)) ∧
      LinearIndependent F₂ (L.arrowCongr R ∘ A) ∧
      sliceSpace ≤ span F₂ (Set.range (L.arrowCongr R ∘ A)) := by
  let G : Operator ≃ₗ[F₂] Operator := L.arrowCongr R
  have hi := hli.map' G.toLinearMap (LinearMap.ker_eq_bot.mpr G.injective)
  refine ⟨fun i => (rankOne_arrowCongr_iff L R (A i)).mpr (hA i), hi, ?_⟩
  change sliceSpace ≤ span F₂ (Set.range (G.toLinearMap ∘ A))
  rw [Set.range_comp, ← Submodule.map_span, ← hV]
  exact map_mono hS

end Lemmata.GF128Rank
