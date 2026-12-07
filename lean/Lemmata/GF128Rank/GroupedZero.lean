module

public import Lemmata.GF128Rank.GroupedZeroCompute
public import Lemmata.GF128Rank.GroupedRank13Zero
public import Lemmata.GF128Rank.KernelForms
public import Lemmata.GF128Rank.ProjectedAtoms
public import Lemmata.GF128Rank.LowRankCover

@[expose] public section

namespace Lemmata.GF128Rank

open Submodule Module

theorem mem_fastGroupedTargets_iff (relaxed field : List (BitVec 49)) (t : BitVec 49) :
    t ∈ fastGroupedTargets relaxed field ↔ t ∈ rankOneGroupedTargets relaxed field := by
  simp only [fastGroupedTargets, rankOneGroupedTargets, List.mem_flatMap,
    mem_rankOneCensusFast, mem_rankOneCensus]

theorem splitBoxWord_covered (groups : SplitBox) (parts : List (List (BitVec 49)))
    (hp : parts ∈ chooseSplittings groups) (w : BitVec 49) (hw : w ∈ spanWords parts.flatten) :
    w ∈ splitBoxWords groups := by
  induction groups generalizing parts w with
  | nil =>
    obtain rfl : parts = [] := by simpa [chooseSplittings] using hp
    simpa [splitBoxWords, xorChoices, spanWords] using hw
  | cons g groups ih =>
    obtain ⟨p, hpg, rest, hr, rfl⟩ : ∃ p ∈ g, ∃ rest ∈ chooseSplittings groups, p :: rest = parts := by
      simpa only [chooseSplittings, List.mem_flatMap, List.mem_map] using hp
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_spanWords_append p rest.flatten w).mp hw
    apply List.mem_flatMap.mpr
    refine ⟨a, List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨p, hpg, ha⟩), ?_⟩
    exact List.mem_map.mpr ⟨b, ih rest hr b hb, rfl⟩

theorem splitBoxSpan_mono (groups : SplitBox) (parts : List (List (BitVec 49)))
    (hp : parts ∈ chooseSplittings groups) : packedSpan parts.flatten ≤ packedSpan (splitBoxRelaxation groups) := by
  have hsub : ∀ p ∈ parts, p ∈ groups.flatten := by
    induction groups generalizing parts with
    | nil =>
      have he : parts = [] := by simpa [chooseSplittings] using hp
      simp [he]
    | cons g gs ih =>
      intro p hp'
      obtain ⟨q, hq, rest, hr, rfl⟩ : ∃ q ∈ g, ∃ rest ∈ chooseSplittings gs, q :: rest = parts := by
        simpa only [chooseSplittings, List.mem_flatMap, List.mem_map] using hp
      rcases List.mem_cons.mp hp' with rfl | hh
      · exact List.mem_flatten.mpr ⟨g, by simp, hq⟩
      · exact List.mem_flatten.mpr (by
          obtain ⟨s, hs, hps⟩ := List.mem_flatten.mp (ih rest hr p hh)
          exact ⟨s, by simp [hs], hps⟩)
  rw [packedSpan_eq, packedSpan_eq]
  apply span_mono
  apply Set.image_mono
  intro w hw
  obtain ⟨p, hp', hw'⟩ := List.mem_flatten.mp hw
  exact List.mem_eraseDups.mpr (List.mem_flatten.mpr ⟨p, hsub p hp', hw'⟩)

theorem splitBoxWords_append (a b : SplitBox) (w : BitVec 49) :
    w ∈ splitBoxWords (a ++ b) ↔
      ∃ x ∈ splitBoxWords a, ∃ y ∈ splitBoxWords b, x ^^^ y = w := by
  induction a generalizing w with
  | nil => simp [splitBoxWords, xorChoices]
  | cons g a ih =>
    simp only [splitBoxWords, List.cons_append, List.map_cons, xorChoices,
      List.mem_flatMap, List.mem_map] at ih ⊢
    constructor
    · rintro ⟨x, hx, z, hz, rfl⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := (ih z).mp hz
      exact ⟨x ^^^ u, ⟨x, hx, u, hu, rfl⟩, v, hv, BitVec.xor_assoc _ _ _⟩
    · rintro ⟨_, ⟨x, hx, u, hu, rfl⟩, v, hv, rfl⟩
      exact ⟨x, hx, u ^^^ v, (ih _).mpr ⟨u, hu, v, hv, rfl⟩, (BitVec.xor_assoc _ _ _).symm⟩

/-- An accepted box excludes external rank-one operators for each of its
actual decompositions with at least three independent slices in its span. -/
theorem checkZeroBox_sound (groups : SplitBox) (field : List (BitVec 7))
    (h : checkZeroBox groups field = true) (parts : List (List (BitVec 49)))
    (hp : parts ∈ chooseSplittings groups)
    (hcut : 3 ≤ finrank F₂ (packedSpan parts.flatten ⊓ sliceSpace : Submodule F₂ Operator))
    (A : Operator) (hA : IsRankOne A) (hAS : A ∈ packedSpan parts.flatten ⊔ sliceSpace) :
    A ∈ packedSpan parts.flatten := by
  let L := packedSpan (splitBoxRelaxation groups)
  let U := packedSpan parts.flatten
  let extra := field.map sliceWord
  have hUL : U ≤ L := splitBoxSpan_mono groups parts hp
  simp only [checkZeroBox, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hdim, hspan⟩, htest⟩ := h
  have hX : finrank F₂ (L ⊓ sliceSpace : Submodule F₂ Operator) = 3 := by
    have hb := Submodule.finrank_sup_add_finrank_inf_eq L sliceSpace
    have hlen := hdim
    rw [← packedSpan_finrank_echelon, ← packedSpan_finrank_echelon, addPackedSlices, packedSpan_append,
      packedSpan_slices] at hlen
    change finrank F₂ (L ⊔ sliceSpace : Submodule F₂ Operator) = finrank F₂ L + 4 at hlen
    rw [finrank_sliceSpace, hlen] at hb
    omega
  have hI : L ⊓ sliceSpace ≤ U := by
    have he : U ⊓ sliceSpace = L ⊓ sliceSpace := eq_of_le_of_finrank_le
      (inf_le_inf_right _ hUL) (hX ▸ hcut)
    rw [← he]
    exact inf_le_left
  have hD : packedSpan extra ≤ sliceSpace := by
    rw [packedSpan_eq]
    apply span_le.mpr
    rintro A ⟨w, hw, rfl⟩
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hw
    rw [sliceWord_spec]
    exact ⟨_, rfl⟩
  have he : L ⊔ packedSpan extra = L ⊔ sliceSpace := by
    have h' := (checkSamePackedSpan_iff _ _).mp hspan
    have hh := congrArg (Submodule.map flatOperator.toLinearMap) h'
    change packedSpan (addPackedSlices (splitBoxRelaxation groups)) =
      packedSpan (splitBoxRelaxation groups ++ extra) at hh
    rw [addPackedSlices, packedSpan_append, packedSpan_slices, packedSpan_append] at hh
    exact hh.symm
  refine grouped_zero_fibre_excluded parts.flatten (splitBoxRelaxation groups) extra
    (splitBoxWords (groups.take 3)) (splitBoxWords (groups.drop 3)) hUL hD he hI ?_ ?_ A hA hAS
  · intro w hw
    apply (splitBoxWords_append _ _ _).mp
    rw [List.take_append_drop]
    exact splitBoxWord_covered groups parts hp w hw
  · apply (checkGroupedZero_iff _ _ _ _).mpr
    intro t ht
    exact (noGroupedSumHit_iff _ _ _).mp htest t ((mem_fastGroupedTargets_iff _ _ _).mpr ht)

/-- The projected test accepts exactly the same boxes when the projection
table is correct. -/
theorem checkZeroBoxProjected_iff (groups : SplitBox) (field : List (BitVec 7))
    (table : AtomProjectionTable) :
    checkZeroBoxProjected groups field table = true ↔
      checkAtomProjectionTable (buildEchelon (addPackedSlices (splitBoxRelaxation groups))) table = true ∧
      checkZeroBox groups field = true := by
  have htarget (h : checkAtomProjectionTable (buildEchelon (addPackedSlices (splitBoxRelaxation groups)))
      table = true) (t : BitVec 49) :
      t ∈ projectedGroupedTargets (splitBoxRelaxation groups) (field.map sliceWord) table ↔
        t ∈ fastGroupedTargets (splitBoxRelaxation groups) (field.map sliceWord) := by
    simp only [projectedGroupedTargets, fastGroupedTargets, List.mem_flatMap,
      mem_rankOneCensusProjected _ _ _ h, mem_rankOneCensusFast]
  simp only [checkZeroBoxProjected, checkZeroBox, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨hd, hs⟩, hp⟩, h⟩
    refine ⟨hp, ⟨hd, hs⟩, (noGroupedSumHit_iff _ _ _).mpr ?_⟩
    intro t ht
    exact (noGroupedSumHit_iff _ _ _).mp h t ((htarget hp t).mpr ht)
  · rintro ⟨hp, ⟨hd, hs⟩, h⟩
    refine ⟨⟨⟨hd, hs⟩, hp⟩, (noGroupedSumHit_iff _ _ _).mpr ?_⟩
    intro t ht
    exact (noGroupedSumHit_iff _ _ _).mp h t ((htarget hp t).mp ht)

end Lemmata.GF128Rank
