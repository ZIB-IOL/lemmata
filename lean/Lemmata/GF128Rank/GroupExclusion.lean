module

public import Lemmata.GF128Rank.GroupExclusionCompute
public import Lemmata.GF128Rank.GroupedLowRank
public import Lemmata.GF128Rank.Rank14SieveBridge

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule LinearMap

private theorem packedQuotientTag_span_le (seed large words : List (BitVec 49))
    (hcover : ∀ w ∈ externalLowRank seed large, w ∈ words) :
    (span F₂ (lowRankTags (packedSpan seed) (packedSpan large))).map
      (packedQuotientEncoding seed) ≤ rowSpan (censusTags seed words) := by
  rw [Submodule.map_span]
  apply span_le.mpr
  rintro _ ⟨_, ⟨A, ⟨hA,hr⟩, rfl⟩, rfl⟩
  by_cases hm : A ∈ packedSpan seed
  · have hh : (packedSpan seed).mkQ A = 0 := (Quotient.mk_eq_zero _).mpr hm
    rw [hh, map_zero]
    exact zero_mem _
  · obtain ⟨w,rfl⟩ := packedOperator_surjective A
    rw [packedQuotientEncoding_apply]
    have hw := (mem_externalLowRank seed large w).mpr ⟨hA, hm, hr⟩
    exact subset_span ⟨_, List.mem_map.mpr ⟨w, hcover w hw, rfl⟩, rfl⟩

/-- Acceptance of a complete rank-two census implies exclusion for any
actual rank-14 seed with the three-dimensional slice intersection. -/
theorem checkRank14Census_sound (seed census : List (BitVec 49))
    (hlen : seed.length = 14)
    (hinter : finrank F₂ (packedSpan seed ⊓ sliceSpace : Submodule F₂ Operator) = 3)
    (hcover : ∀ w ∈ externalLowRank seed (addPackedSlices seed), w ∈ census)
    (hcheck : checkRank14Census seed census = true) :
    ExcludesPackedSeed seed := by
  let low := filterSplitCensus seed census
  have hc : ∀ w ∈ externalLowRank seed (addPackedSlices seed), w ∈ low := by
    intro w hw
    obtain ⟨hS,hU,_⟩ := (mem_externalLowRank _ _ _).mp hw
    exact (mem_filterSplitCensus _ _ _).mpr ⟨hcover w hw,hU,hS⟩
  have hbranches : (decide ((buildEchelon (censusTags seed low)).length ≤ 2) ||
      (low.all (fun w => packedExactRank w == 2) &&
        checkIncidences (incidenceEntriesFromWords seed low))) = true := hcheck
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hbranches
  rcases hbranches with hb | ⟨hRank,hIncidence⟩
  · apply excludesPackedSeed_of_low_rank_sieve hlen hinter
    have hh := finrank_mono (packedQuotientTag_span_le seed _ low hc)
    rw [(Submodule.equivMapOfInjective _ (packedQuotientEncoding_injective seed) _).finrank_eq.symm,
      ← (buildEchelon_spec (censusTags seed low)).2,
      finrank_echelon_span _ (buildEchelon_spec _).1] at hh
    rw [addPackedSlices, packedSpan_append, packedSpan_slices] at hh
    exact hh.trans (of_decide_eq_true hb)
  · let row (i : Fin 14) := seed[i.val]?.getD 0
    have he : List.ofFn row = seed := by
      apply List.ext_getElem
      · simpa using hlen.symm
      · intro i hi hj
        simp only [List.getElem_ofFn, row, List.getElem?_eq_getElem hj, Option.getD_some]
    have hFibres := pairFibreConditions_of_checked_words row low
      (by rw [he]; exact hc) hRank (by rw [he]; exact hIncidence)
    have hseed : packedSpan seed = RestrictedSpan (packedOperator ∘ row) :=
      he ▸ packedSpan_restriction row
    rw [hseed] at hinter
    exact fun C hC hs => rank14_extension_excluded _ C hC hs hinter hFibres

end Lemmata.GF128Rank
