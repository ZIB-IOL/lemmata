module

public import Lemmata.GF128Rank.GroupedSubsums

@[expose] public section

namespace Lemmata.GF128Rank

open Submodule Module

theorem mem_rankOneGroupedTargets_iff (relaxed field : List (BitVec 49)) (t : BitVec 49) :
    t ∈ rankOneGroupedTargets relaxed field ↔
      ∃ w ∈ rankOneCensus relaxed (addPackedSlices relaxed), ∃ v ∈ spanWords field,
        reduceEchelon (buildEchelon relaxed) (w ^^^ v) = 0 ∧ w ^^^ v = t := by
  simp only [rankOneGroupedTargets, List.mem_flatMap, List.mem_filterMap, beq_iff_eq]
  constructor
  · rintro ⟨w, hw, v, hv, he⟩
    split at he
    · rename_i h
      exact ⟨w, hw, v, hv, h, Option.some.inj he⟩
    · contradiction
  · rintro ⟨w, hw, v, hv, hz, rfl⟩
    exact ⟨w, hw, v, hv, by rw [ite_eq_left hz]⟩

/-- The Boolean tests cover exactly the shifted target words and the XOR
sums of the two supplied lists. -/
theorem checkGroupedZero_iff (relaxed field left right : List (BitVec 49)) :
    checkGroupedZero relaxed field left right = true ↔
      ∀ t ∈ rankOneGroupedTargets relaxed field, ∀ l ∈ left, ∀ r ∈ right, l ^^^ r ≠ t :=
  noGroupedSumHit_iff _ _ _

/-- The relaxed zero-fibre test applies to all splittings covered by its
two half-sum lists. -/
theorem grouped_zero_fibre_excluded (actual relaxed field left right : List (BitVec 49))
    (hAL : packedSpan actual ≤ packedSpan relaxed)
    (hD : packedSpan field ≤ sliceSpace)
    (hspan : packedSpan relaxed ⊔ packedSpan field = packedSpan relaxed ⊔ sliceSpace)
    (hI : packedSpan relaxed ⊓ sliceSpace ≤ packedSpan actual)
    (hcover : ∀ w ∈ spanWords actual, ∃ l ∈ left, ∃ r ∈ right, l ^^^ r = w)
    (hcheck : checkGroupedZero relaxed field left right = true)
    (A : Operator) (hA : IsRankOne A) (hAS : A ∈ packedSpan actual ⊔ sliceSpace) :
    A ∈ packedSpan actual := by
  by_contra! hAout
  obtain ⟨hLarge, hOutside⟩ := rankOne_outside_relaxed_span hAL hI hAS hAout
  obtain ⟨w, rfl⟩ := packedOperator_surjective A
  have hw : w ∈ rankOneCensus relaxed (addPackedSlices relaxed) := by
    apply (mem_rankOneCensus _ _ _).mpr
    rw [addPackedSlices, packedSpan_append, packedSpan_slices]
    exact ⟨hA, hLarge, hOutside⟩
  have haD : packedOperator w ∈ packedSpan actual ⊔ packedSpan field :=
    (same_sum_of_relaxed_complement hD hspan hI).symm ▸ hAS
  obtain ⟨a, ha, d, hd, he⟩ := Submodule.mem_sup.mp haD
  obtain ⟨a', rfl⟩ := packedOperator_surjective a
  obtain ⟨d', rfl⟩ := packedOperator_surjective d
  have he' : a' ^^^ d' = w := by
    apply packedOperator_injective
    rwa [packedOperator_xor]
  have hs : w ^^^ d' = a' := by rw [← he', BitVec.xor_assoc, BitVec.xor_self]; simp
  have hz : reduceEchelon (buildEchelon relaxed) (w ^^^ d') = 0 := by
    rw [hs, packedReduction_zero_iff]
    exact hAL ha
  have hd' := (packedOperator_mem_packedSpan_iff field d').mp hd
  have ht := (mem_rankOneGroupedTargets_iff relaxed field (w ^^^ d')).mpr
    ⟨w, hw, d', hd', hz, rfl⟩
  obtain ⟨l, hl, r, hr, hsum⟩ := hcover a' ((packedOperator_mem_packedSpan_iff actual a').mp ha)
  exact (checkGroupedZero_iff _ _ _ _).mp hcheck _ ht _ hl _ hr (hsum.trans hs.symm)

end Lemmata.GF128Rank
