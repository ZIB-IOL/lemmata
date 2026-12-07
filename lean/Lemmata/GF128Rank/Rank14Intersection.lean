module

public import Lemmata.GF128Rank.Extension
public import Lemmata.GF128Rank.Weights

@[expose] public section

namespace Lemmata.GF128Rank

open Finset LinearMap Module Submodule

/-- The zero-fibre claim for all rank-13 restricted bases. -/
def Rank13ZeroFibreExclusion : Prop :=
  ∀ A : Fin 13 → Operator, LinearIndependent F₂ A → (∀ i, IsRankOne (A i)) →
    (∃ e : (Fin 3 → F₂) →ₗ[F₂] GF128, Function.Injective e ∧
      range (slice.comp e) ≤ span F₂ (Set.range A)) →
    ∀ C, IsRankOne C → C ∈ span F₂ (Set.range A) ⊔ sliceSpace →
      C ∈ span F₂ (Set.range A)

private theorem remove_basis_coeff {n : ℕ} (B : Fin (n + 1) → Operator)
    (hB : LinearIndependent F₂ B) (i : Fin (n + 1))
    (z : span F₂ (Set.range B)) :
    (z : Operator) = ((Basis.span hB).coord i) z • B i +
      ∑ j : Fin n, (Basis.span hB).coord (i.succAbove j) z • B (i.succAbove j) := by
  have h := congrArg (span F₂ (Set.range B)).subtype ((Basis.span hB).sum_repr z)
  rw [map_sum, Fin.sum_univ_succAbove _ i] at h
  simpa only [map_add, map_sum, map_smul, Basis.coord_apply, Basis.span_apply,
    Submodule.subtype_apply] using h.symm

/-- The rank-13 zero-fibre claim rules out a four-dimensional slice
intersection for an independent fourteen-term restricted span. -/
theorem rank14_intersection_le_three_of_rank13_zero (hzero : Rank13ZeroFibreExclusion)
    (B : Fin 14 → Operator) (hB : LinearIndependent F₂ B) (hR : ∀ i, IsRankOne (B i)) :
    finrank F₂ (RestrictedSpan B ⊓ sliceSpace : Submodule F₂ Operator) ≤ 3 := by
  let U := RestrictedSpan B
  let X : Submodule F₂ Operator := U ⊓ sliceSpace
  let inU : X →ₗ[F₂] U := inclusion inf_le_left
  by_contra! hbig
  change 3 < finrank F₂ X at hbig
  have hX : 0 < finrank F₂ X := by omega
  have : Nontrivial X := (Module.finrank_pos_iff (R := F₂)).mp hX
  obtain ⟨z, hz⟩ := exists_ne (0 : X)
  have hc : ∃ i : Fin 14, (Basis.span hB).coord i (inU z) ≠ 0 := by
    by_contra! hh
    apply hz
    have hu : inU z = 0 := by
      apply (Basis.span hB).repr.injective
      ext i
      simpa only [Basis.coord_apply, map_zero, Finsupp.zero_apply] using hh i
    exact (inclusion_injective inf_le_left) (hu.trans inU.map_zero.symm)
  obtain ⟨i, hi⟩ := hc
  let A : Fin 13 → Operator := B ∘ i.succAbove
  let V := span F₂ (Set.range A)
  let f : X →ₗ[F₂] F₂ := ((Basis.span hB).coord i).comp inU
  have hA : LinearIndependent F₂ A := hB.comp _ Fin.succAbove_right_injective
  have hsmall : finrank F₂ (range f) ≤ 1 := by
    have ht := finrank_le (range f)
    rwa [Module.finrank_self] at ht
  have hk : 3 ≤ finrank F₂ (ker f) := by
    have hs := LinearMap.finrank_range_add_finrank_ker (K := F₂) (V := X) (V₂ := F₂) f
    omega
  let inc : ker f →ₗ[F₂] Operator := X.subtype.comp (ker f).subtype
  have hinj : Function.Injective inc := X.subtype_injective.comp (ker f).subtype_injective
  have hsub (x : X) :
      ∑ j : Fin 13, (Basis.span hB).coord (i.succAbove j) (inU x) • B (i.succAbove j) ∈ V := by
    exact sum_mem fun j _ => smul_mem _ _ (subset_span ⟨j, rfl⟩)
  have hle : range inc ≤ V ⊓ sliceSpace := by
    rintro _ ⟨x, rfl⟩
    refine ⟨?_, x.val.property.2⟩
    have hfx : (Basis.span hB).coord i (inU x.val) = 0 := x.property
    change (x.val : Operator) ∈ V
    have hs := remove_basis_coeff B hB i (inU x.val)
    rw [hfx, zero_smul, zero_add] at hs
    exact hs.symm ▸ hsub x.val
  have hd : 3 ≤ finrank F₂ (V ⊓ sliceSpace : Submodule F₂ Operator) := by
    have ht := finrank_mono hle
    rw [finrank_range_of_inj hinj] at ht
    exact hk.trans ht
  have hcut := exists_slice_restriction_of_finrank V hd
  have hBmem : B i ∈ V ⊔ sliceSpace := by
    have he := remove_basis_coeff B hB i (inU z)
    have h1 := (eq_zero_or_one _).resolve_left hi
    rw [h1, one_smul] at he
    have hv : V ≤ V ⊔ sliceSpace := le_sup_left
    have hsl : sliceSpace ≤ V ⊔ sliceSpace := le_sup_right
    have hz' : (z : Operator) ∈ V ⊔ sliceSpace := hsl z.property.2
    have hs' := hv (hsub z)
    have ht := (V ⊔ sliceSpace).sub_mem hz' hs'
    change ((inU z : U) : Operator) - _ ∈ V ⊔ sliceSpace at ht
    rwa [he, add_sub_cancel_right] at ht
  have h := hzero A hA (fun j => hR (i.succAbove j)) hcut (B i) (hR i) hBmem
  have hset : Set.range A ⊆ B '' {j | j ≠ i} := by
    rintro _ ⟨j, rfl⟩
    exact ⟨i.succAbove j, Fin.succAbove_ne _ _, rfl⟩
  have hb := span_mono hset h
  exact hB.notMem_span_image (by simp) hb

/-- A fourteen-term basis supporting a three-dimensional cut has intersection
dimension three once the rank-13 zero-fibre claim is available. -/
theorem rank14_intersection_eq_three_of_rank13_zero (hzero : Rank13ZeroFibreExclusion)
    (B : Fin 14 → Operator) (hB : LinearIndependent F₂ B) (hR : ∀ i, IsRankOne (B i))
    (e : (Fin 3 → F₂) →ₗ[F₂] GF128) (he : Function.Injective e)
    (hs : range (slice.comp e) ≤ RestrictedSpan B) :
    finrank F₂ (RestrictedSpan B ⊓ sliceSpace : Submodule F₂ Operator) = 3 :=
  le_antisymm (rank14_intersection_le_three_of_rank13_zero hzero B hB hR)
    (finrank_intersection_ge_of_slice_restriction _ e he hs)

end Lemmata.GF128Rank
