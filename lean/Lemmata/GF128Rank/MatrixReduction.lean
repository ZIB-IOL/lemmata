module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

public section

namespace Lemmata.GF128Rank

open LinearMap Module Submodule

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Module.Finite K W]

/-- Equality in the rank bound for removing a summand is equivalent to the
image and preimage conditions used to enumerate common summands. -/
theorem rankDrop_iff (P E : V →ₗ[K] W) :
    finrank K (range P) = finrank K (range E) + finrank K (range (P - E)) ↔
      range E ≤ range P ∧ ∀ x, P x ∈ range E → E x = P x := by
  let S := range E
  let T := range (P - E)
  have hP : range P ≤ S ⊔ T := by
    have h := range_add_le E (P - E)
    rwa [add_sub_cancel] at h
  constructor
  · intro h
    change finrank K (range P) = finrank K S + finrank K T at h
    have heq : range P = S ⊔ T := by
      apply eq_of_le_of_finrank_le hP
      exact (finrank_add_le_finrank_add_finrank S T).trans h.symm.le
    have hd : Disjoint S T := by
      have hh := finrank_sup_add_finrank_inf_eq S T
      rw [← heq, h] at hh
      exact disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by omega))
    refine ⟨le_sup_left.trans (le_of_eq heq.symm), fun x hx => ?_⟩
    have hs : P x - E x ∈ S := S.sub_mem hx ⟨x, rfl⟩
    have ht : P x - E x ∈ T := ⟨x, rfl⟩
    exact (sub_eq_zero.mp (Submodule.disjoint_def.mp hd _ hs ht)).symm
  · rintro ⟨he, hpre⟩
    have heq : S ⊔ T = range P := by
      apply le_antisymm (sup_le he ?_) hP
      rintro _ ⟨x, rfl⟩
      exact (range P).sub_mem ⟨x, rfl⟩ (he ⟨x, rfl⟩)
    have hd : Disjoint S T := by
      apply Submodule.disjoint_def.mpr
      rintro _ hu ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := he (show E x ∈ S from ⟨x, rfl⟩)
      have hp : P (x - y) = P x - E x := by rw [map_sub, hy]
      have hEy : E y = E x := (hpre y (hy.symm ▸ (show E x ∈ S from ⟨x, rfl⟩))).trans hy
      have hExy : E (x - y) = P (x - y) := hpre _ (hp.symm ▸ hu)
      rw [hp, map_sub, hEy, sub_self] at hExy
      exact hExy.symm
    change finrank K (range P) = finrank K S + finrank K T
    have hh := finrank_sup_add_finrank_inf_eq S T
    rwa [heq, hd.eq_bot, finrank_bot, add_zero] at hh

/-- A splitting into as many rank-one terms as the operator's rank uses an
independent family of output columns spanning its image. -/
theorem minimal_split_image {r : ℕ} (A : V →ₗ[K] W)
    (b : Fin r → V →ₗ[K] K) (c : Fin r → W)
    (hA : A = ∑ i, (b i).smulRight (c i)) (hr : finrank K (range A) = r) :
    range A = span K (Set.range c) ∧ LinearIndependent K c := by
  have hspan : range A ≤ span K (Set.range c) := by
    rintro _ ⟨x, rfl⟩
    rw [hA, LinearMap.sum_apply]
    exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
  have hdim : finrank K (span K (Set.range c)) ≤ r := by
    simpa [Set.finrank] using finrank_range_le_card (R := K) c
  have heq := eq_of_le_of_finrank_le hspan (hdim.trans hr.symm.le)
  refine ⟨heq, linearIndependent_iff_card_eq_finrank_span.mpr ?_⟩
  rw [Set.finrank, ← heq, hr, Fintype.card_fin]

omit [Module.Finite K W] in
/-- Coordinates in any chosen image basis provide the corresponding rank-one
splitting. This gives the converse to the image-basis constraint. -/
theorem split_of_image_basis {r : ℕ} (A : V →ₗ[K] W)
    (B : Basis (Fin r) K (range A)) :
    A = ∑ i, ((B.coord i).comp (A.codRestrict (range A) fun x => ⟨x, rfl⟩)).smulRight
      (B i : W) := by
  ext x
  let Ax : range A := (A.codRestrict (range A) fun x => ⟨x, rfl⟩) x
  have hx := congrArg (range A).subtype (B.sum_repr Ax)
  have hAx : (range A).subtype Ax = A x := rfl
  rw [map_sum, hAx] at hx
  simpa only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply,
    Basis.coord_apply, map_smul, Submodule.subtype_apply, Ax] using hx.symm

/-- In a minimal rank-one splitting the output columns are an image basis,
and their coefficient forms are uniquely determined by that basis. -/
theorem minimal_split_of_image_basis {r : ℕ} (A : V →ₗ[K] W)
    (b : Fin r → V →ₗ[K] K) (c : Fin r → W)
    (hA : A = ∑ i, (b i).smulRight (c i)) (hr : finrank K (range A) = r) :
    ∃ B : Basis (Fin r) K (range A), (∀ i, (B i : W) = c i) ∧
      ∀ i, b i = (B.coord i).comp (A.codRestrict (range A) fun x => ⟨x, rfl⟩) := by
  obtain ⟨hspan, hind⟩ := minimal_split_image A b c hA hr
  let v (i : Fin r) : range A := ⟨c i, hspan.symm ▸ subset_span ⟨i, rfl⟩⟩
  have hv : LinearIndependent K v := LinearIndependent.of_comp (range A).subtype hind
  let B := basisOfLinearIndependentOfCardEqFinrank' v hv (by simp [hr])
  have hB (i) : B i = v i :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' v hv _) i
  refine ⟨B, fun i => congrArg Subtype.val (hB i), ?_⟩
  intro i
  ext x
  let Ax := A.codRestrict (range A) (fun x => ⟨x, rfl⟩)
  have he : Ax x = ∑ j, b j x • B j := by
    apply (range A).subtype_injective
    rw [map_sum]
    change A x = ∑ j, (range A).subtype (b j x • B j)
    simpa [hB, v, LinearMap.sum_apply] using DFunLike.congr_fun hA x
  have hc := congrArg (B.coord i) he
  simpa [LinearMap.comp_apply, Ax, Basis.coord_apply, Finsupp.single_apply] using hc.symm

end Lemmata.GF128Rank
