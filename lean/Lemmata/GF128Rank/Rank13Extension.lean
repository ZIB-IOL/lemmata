module

public import Lemmata.GF128Rank.FanoRelations
public import Lemmata.GF128Rank.FibreIncidence
public import Lemmata.GF128Rank.Rank14Intersection

@[expose] public section

namespace Lemmata.GF128Rank

open Finset LinearMap Module Submodule

/-- The extension is seen in the quotient by its thirteen-term seed, and
then in the quotient by the seed and the slices. -/
structure Rank13ExtensionQuotient (B C : Submodule F₂ Operator) (A : Fin 7 → Operator) where
  project : (Operator ⧸ B) →ₗ[F₂] (Operator ⧸ C)
  project_mkQ : ∀ a, project (B.mkQ a) = C.mkQ a
  independent : LinearIndependent F₂ (B.mkQ ∘ A)
  projectedRank : finrank F₂ (span F₂ (Set.range (C.mkQ ∘ A))) = 3
  projectedNonzero : ∀ i, C.mkQ (A i) ≠ 0

/-- A rank-13 restriction of a padded twenty-term basis produces seven
independent quotient terms whose projections span exactly dimension three. -/
theorem rank13_extension_quotient (B : Fin 13 → Operator) (A : Fin 7 → Operator)
    (hB : ∀ i, IsRankOne (B i)) (hA : ∀ i, IsRankOne (A i))
    (hli : LinearIndependent F₂ (Sum.elim B A))
    (hspan : sliceSpace ≤ span F₂ (Set.range (Sum.elim B A)))
    (hcut : ∃ e : MessageThree →ₗ[F₂] GF128, Function.Injective e ∧
      range (slice.comp e) ≤ span F₂ (Set.range B))
    (hzero : Rank13ZeroFibreExclusion) :
    Nonempty (Rank13ExtensionQuotient (span F₂ (Set.range B))
      (span F₂ (Set.range B) ⊔ sliceSpace) A) := by
  let U := span F₂ (Set.range B)
  let V := span F₂ (Set.range A)
  let S := U ⊔ sliceSpace
  let W := span F₂ (Set.range (Sum.elim B A))
  have hW : W = U ⊔ V := by
    change span F₂ (Set.range (Sum.elim B A)) = span F₂ (Set.range B) ⊔ span F₂ (Set.range A)
    rw [← Submodule.span_union]
    congr 1
    ext X
    constructor
    · rintro ⟨i, rfl⟩
      cases i with
      | inl i => exact Or.inl ⟨i, rfl⟩
      | inr i => exact Or.inr ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr i, rfl⟩
  have hS_W : S ≤ W := sup_le (hW.symm ▸ le_sup_left) hspan
  have hdimW : finrank F₂ W = 20 := by rw [finrank_span_eq_card hli]; decide
  obtain ⟨hlB, hlA, hdis⟩ := linearIndependent_sum.mp hli
  change LinearIndependent F₂ B at hlB
  change LinearIndependent F₂ A at hlA
  have hdimU : finrank F₂ U = 13 := by rw [finrank_span_eq_card hlB, Fintype.card_fin]
  obtain ⟨e, he, hse⟩ := hcut
  have hi : finrank F₂ (U ⊓ sliceSpace : Submodule F₂ Operator) = 3 :=
    le_antisymm (rank13_intersection_le_three B hB)
      (finrank_intersection_ge_of_slice_restriction _ e he hse)
  have hdimS : finrank F₂ S = 17 := by
    have hh := finrank_sup_add_finrank_inf_eq U sliceSpace
    change finrank F₂ S + _ = _ at hh
    rw [hi, hdimU, finrank_sliceSpace] at hh
    omega
  let p := S.mkQ.domRestrict W
  have hp : finrank F₂ (ker p) = 17 := by
    rw [ker_domRestrict, ker_mkQ, (comapSubtypeEquivOfLe hS_W).finrank_eq, hdimS]
  have hd : finrank F₂ (range p) = 3 := by
    have hh := finrank_range_add_finrank_ker (K := F₂) (V := W) (V₂ := Operator ⧸ S) p
    omega
  have hr : range p = span F₂ (Set.range (S.mkQ ∘ A)) := by
    rw [range_domRestrict, hW, Submodule.map_sup, Submodule.map_span, Submodule.map_span,
      ← Set.range_comp, ← Set.range_comp]
    have hb (i : Fin 13) : S.mkQ (B i) = 0 := (Quotient.mk_eq_zero S).mpr
      (mem_sup_left (subset_span ⟨i, rfl⟩))
    simp [Function.comp_def, hb]
  let π := U.mapQ S LinearMap.id le_sup_left
  have hl : LinearIndependent F₂ (U.mkQ ∘ A) := by
    apply (U.mkQ.linearIndependent_iff_of_disjoint ?_).2 hlA
    rw [ker_mkQ]
    exact hdis.symm
  refine ⟨⟨π, fun O => by simp [π, mapQ_apply], hl, hr ▸ hd, ?_⟩⟩
  intro i h
  have hA' := hzero B hlB hB ⟨e, he, hse⟩ (A i) (hA i) ((Quotient.mk_eq_zero S).mp h)
  exact hl.ne_zero i ((Quotient.mk_eq_zero U).mpr hA')

variable {V Q : Type*} [AddCommGroup V] [Module F₂ V] [Module.Finite F₂ V]
    [AddCommGroup Q] [Module F₂ Q] [Module.Finite F₂ Q]

/-- The support-to-subsum map of a binary independent family is injective. -/
theorem independent_subsums_injective {n : ℕ} (a : Fin n → V) (ha : LinearIndependent F₂ a) :
    Function.Injective (fun s : Finset (Fin n) => ∑ i ∈ s, a i) := by
  intro s t h
  let χ (p : Finset (Fin n)) (i : Fin n) : F₂ := if i ∈ p then 1 else 0
  have hsum (p : Finset (Fin n)) : (∑ i, χ p i • a i) = ∑ i ∈ p, a i := by
    simp only [χ, ite_smul, one_smul, zero_smul, ← sum_filter]
    congr 1
    ext i
    simp
  have hcoef := (Fintype.linearIndependent_iffₛ.mp ha) (χ s) (χ t) (by rwa [hsum, hsum])
  ext i
  have hh := hcoef i
  constructor
  · intro hs
    by_contra ht
    simp [χ, hs, ht] at hh
  · intro ht
    by_contra hs
    simp [χ, hs, ht] at hh

/-- Distinct nonzero projections furnish seven distinct nonzero three-term
relations. Their lifts all have odd parity in the span of the added terms. -/
theorem distinct_projection_odd_relations (π : V →ₗ[F₂] Q) (v : Fin 7 → V)
    (hLI : LinearIndependent F₂ v) (hi : Function.Injective (π ∘ v))
    (hn : ∀ i, π (v i) ≠ 0) (hd : finrank F₂ (span F₂ (Set.range (π ∘ v))) = 3) :
    ∃ (tags : Fin 7 → span F₂ (Set.range v)) (odd : span F₂ (Set.range v) →ₗ[F₂] F₂),
      Function.Injective tags ∧ ∀ j, odd (tags j) = 1 ∧ π (tags j).val = 0 ∧
        ∃ s : Finset (Fin 7), s.card = 3 ∧ (tags j).val = ∑ i ∈ s, v i := by
  classical
  let T := span F₂ (Set.range v)
  let β := Basis.span hLI
  let odd := β.constr F₂ (fun _ => (1 : F₂))
  obtain ⟨lines, hl, hs⟩ := fano_line_relations (π ∘ v) hi hn hd
  let tags (j : Fin 7) : T := ∑ i ∈ lines j, β i
  have hval (j : Fin 7) : (tags j).val = ∑ i ∈ lines j, v i := by
    change T.subtype (∑ i ∈ lines j, β i) = _
    simp only [map_sum, β, Basis.span_apply, Submodule.subtype_apply]
  refine ⟨tags, odd, ?_, ?_⟩
  · intro j k h
    apply hl
    exact independent_subsums_injective v hLI ((hval j).symm.trans ((congrArg Subtype.val h).trans (hval k)))
  · intro j
    have hodd : odd (tags j) = 1 := by
      simp only [odd, tags, map_sum, Basis.constr_basis, sum_const, (hs j).1]
      decide
    exact ⟨hodd, by rw [hval, map_sum]; exact (hs j).2, lines j, (hs j).1, hval j⟩

end Lemmata.GF128Rank
