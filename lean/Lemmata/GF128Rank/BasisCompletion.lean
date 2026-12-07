module

public import Lemmata.GF128Rank.LowerReduction

@[expose] public section

namespace Lemmata.GF128Rank

open Finset LinearMap Module Submodule

/-- Extend an independent family inside a rank-one spanning family, using
only rank-one operators from the original spanning family for the extension. -/
theorem complete_operator_basis {m n : ℕ} (A : Fin n → Operator) (B : Fin m → Operator)
    (hA : LinearIndependent F₂ A) (hR : ∀ i, IsRankOne (A i)) (hB : LinearIndependent F₂ B)
    (hsub : span F₂ (Set.range B) ≤ span F₂ (Set.range A)) :
    ∃ C : Fin (n - m) → Operator, (∀ i, IsRankOne (C i)) ∧ LinearIndependent F₂ (Sum.elim B C) ∧
      span F₂ (Set.range (Sum.elim B C)) = span F₂ (Set.range A) := by
  classical
  let r := Set.range A ∪ Set.range B
  obtain ⟨t, htr, hBt, hrt, hti⟩ := exists_linearIndepOn_id_extension
    hB.linearIndepOn_id (Set.subset_union_right (s := Set.range A) (t := Set.range B))
  have hf : t.Finite := ((Set.finite_range A).union (Set.finite_range B)).subset htr
  let T := hf.toFinset
  have hT : (T : Set Operator) = t := Set.Finite.coe_toFinset _
  let S := (univ : Finset (Fin m)).image B
  have hS : (S : Set Operator) = Set.range B := by ext x; simp [S]
  have hST : S ⊆ T := by rw [← Finset.coe_subset, hS, hT]; exact hBt
  have hsc : S.card = m := by simp [S, card_image_of_injective _ hB.injective]
  have htspan : span F₂ t = span F₂ (Set.range A) := by
    apply le_antisymm
    · apply span_le.mpr
      intro X hX
      rcases htr hX with (ha | hb)
      · exact subset_span ha
      · exact hsub (subset_span hb)
    · exact span_le.mpr (fun X hX => hrt (Or.inl hX))
  have htc : T.card = n := by
    have hl := finrank_span_eq_card (R := F₂) (ι := T) (b := ((↑) : T → Operator))
      (show LinearIndepOn F₂ id (T : Set Operator) from hT.symm ▸ hti)
    have hr : Set.range ((↑) : T → Operator) = t := Subtype.range_coe.trans hT
    have hdim := congrArg (fun s : Set Operator => finrank F₂ (span F₂ s)) hr
    change finrank F₂ (span F₂ (Set.range ((↑) : T → Operator))) = finrank F₂ (span F₂ t) at hdim
    rw [htspan, finrank_span_eq_card hA, Fintype.card_fin] at hdim
    exact (Fintype.card_coe T).symm.trans (hl.symm.trans hdim)
  have hQ : (T \ S).card = n - m := by rw [card_sdiff_of_subset hST, hsc, htc]
  let q := (Finset.equivFinOfCardEq hQ).symm
  let C (i : Fin (n - m)) := (q i).val
  have hinC (i : Fin (n - m)) : C i ∈ t ∧ C i ∉ Set.range B := by
    have hh := mem_sdiff.mp (q i).property
    exact ⟨hT ▸ hh.1, hS ▸ hh.2⟩
  have hCR (i : Fin (n - m)) : IsRankOne (C i) := by
    obtain ⟨j, hj⟩ := (htr (hinC i).1).resolve_right (hinC i).2
    exact hj ▸ hR j
  have hset : Set.range (Sum.elim B C) = t := by
    ext X
    constructor
    · rintro ⟨i, rfl⟩
      cases i with
      | inl i => exact hBt ⟨i, rfl⟩
      | inr i => exact (hinC i).1
    · intro hXt
      by_cases h : X ∈ Set.range B
      · obtain ⟨i, rfl⟩ := h
        exact ⟨Sum.inl i, rfl⟩
      · have hXT : X ∈ (T : Set Operator) := hT.symm ▸ hXt
        have hXS : X ∉ (S : Set Operator) := hS.symm ▸ h
        have hx : X ∈ T \ S := mem_sdiff.mpr ⟨hXT, hXS⟩
        obtain ⟨i, hi⟩ := q.surjective ⟨X, hx⟩
        exact ⟨Sum.inr i, congrArg Subtype.val hi⟩
  have he : Function.Injective (Sum.elim B C) := by
    intro i j h
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (hB.injective h)
      | inr j => exact ((hinC j).2 ⟨i, h⟩).elim
    | inr i =>
      cases j with
      | inl j => exact ((hinC i).2 ⟨j, h.symm⟩).elim
      | inr j => exact congrArg Sum.inr (q.injective (Subtype.ext h))
  exact ⟨C, hCR, LinearIndependent.of_linearIndepOn_id_range he (hset.symm ▸ hti),
    hset.symm ▸ htspan⟩

/-- A thirteen-term rank-one span covering a three-dimensional cut supplies
a restricted algorithm with the fixed thirteen-term profile. -/
theorem restrictedAlgorithm13_of_span (B : Fin 13 → Operator) (hR : ∀ i, IsRankOne (B i))
    (e : MessageThree →ₗ[F₂] GF128) (he : Function.Injective e)
    (hs : range (slice.comp e) ≤ span F₂ (Set.range B)) :
    RestrictedAlgorithm [1, 2, 2, 2, 2, 2, 2] B := by
  classical
  obtain ⟨a, b, c, hterms, hmul⟩ := decomposition_of_sliceSpan_with_terms
    (Pi.basisFun F₂ (Fin 3)) (slice.comp e) B hR hs
  have h := rankSum_on_restriction (half := 4) a b c e he hmul (by decide)
  have hlen : (supportOfForms a).card = 13 := by
    have hh := card_le_univ (supportOfForms a)
    simp only [Fintype.card_fin] at hh
    norm_num at h
    omega
  have hn : ∀ i, a i ≠ 0 := by
    have hu : supportOfForms a = univ := eq_of_subset_of_card_le (subset_univ _)
      (by simpa only [card_univ, Fintype.card_fin] using hlen.ge)
    intro i
    exact (mem_filter.mp (hu.symm ▸ mem_univ i : i ∈ supportOfForms a)).2
  have hprof := profile13 _ (axisProfileThree_length a) ((axisProfileThree_sum a).trans hlen)
    ((axisProfileThree_minWeightSeven a).mpr (fun x hx =>
      seven_le_active a b c (fun h => hx (he (h.trans e.map_zero.symm))) (hmul x)))
  exact ⟨e, a, b, c, he, hterms, hn, hmul, hprof⟩

/-- If the rank-13 extension exclusion holds, a padded basis has no enclosed
thirteen-term rank-one span carrying a three-dimensional slice space. -/
theorem no_rank13_cut_inside (h13 : ExcludesExtensions 13 [1, 2, 2, 2, 2, 2, 2])
    (A : Fin 20 → Operator) (hA : LinearIndependent F₂ A) (hRA : ∀ i, IsRankOne (A i))
    (hS : sliceSpace ≤ span F₂ (Set.range A))
    (B : Fin 13 → Operator) (hB : LinearIndependent F₂ B) (hRB : ∀ i, IsRankOne (B i))
    (hsub : span F₂ (Set.range B) ≤ span F₂ (Set.range A))
    (e : MessageThree →ₗ[F₂] GF128) (he : Function.Injective e)
    (hcut : range (slice.comp e) ≤ span F₂ (Set.range B)) : False := by
  obtain ⟨C, hR, hLI, hc⟩ := complete_operator_basis A B hA hRA hB hsub
  exact h13 B C (restrictedAlgorithm13_of_span B hRB e he hcut) hR (hc.symm ▸ hS) hLI

end Lemmata.GF128Rank
