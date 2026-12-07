module

public import Lemmata.GF128Rank.ProjectedTags
public import Lemmata.GF128Rank.ProjectedRank14Compute
public import Lemmata.GF128Rank.Rank14Enumeration

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule LinearMap

/-- Each external low-rank word of a particular seed has a hit that accounts
for its still undecided groups, and computes its class modulo the seed. -/
def HitCoverage (budget : Nat) (seed : List SearchWord) (parts : List (List SearchWord))
    (hits : List ProjectedHit) : Prop :=
  ∀ w : SearchWord, packedOperator w ∈ packedSpan (addPackedSlices seed) →
    packedOperator w ∉ packedSpan seed →
    finrank F₂ (range (packedOperator w)) ≤ budget →
    ∃ hit ∈ hits, hit.word = w ∧ packedOperator (w ^^^ hit.shift) ∈ packedSpan seed ∧
      WordChoices (parts.map spanWords) hit.contributions

theorem HitCoverage.words {budget seed parts hits} (h : HitCoverage budget seed parts hits) :
    ∀ w : SearchWord, packedOperator w ∈ packedSpan (addPackedSlices seed) →
      packedOperator w ∉ packedSpan seed →
      finrank F₂ (range (packedOperator w)) ≤ budget → w ∈ hits.map ProjectedHit.word := by
  intro w hS hU hr
  obtain ⟨hit, hh, he, _, _⟩ := h w hS hU hr
  exact List.mem_map.mpr ⟨hit,hh,he⟩

theorem HitCoverage.tail {budget seed p ps hits} (h : HitCoverage budget seed (p :: ps) hits) :
    HitCoverage budget seed ps (retainSplitHits p hits) := by
  intro w hS hU hr
  obtain ⟨⟨word,shift,vals⟩,hh,he,hsmall,hvals⟩ := h w hS hU hr
  cases hvals with
  | cons hv hvs =>
    rename_i v vs
    refine ⟨⟨word,shift,vs⟩, List.mem_filterMap.mpr ⟨_,hh,?_⟩, he, hsmall, hvs⟩
    simp [hv]

theorem HitCoverage.of_split (budget : Nat) (groups : SplitBox) (parts : List (List SearchWord))
    (field : List SearchWord) (hp : parts ∈ chooseSplittings groups)
    (hc : checkGroupSumComplement groups field = true) :
    HitCoverage budget parts.flatten parts (projectedHits budget groups field) :=
  fun w hS hU hr => projectedHits_cover budget groups parts field hp hc w hS hU hr

private theorem projectedTags_rank_bound (seed : List SearchWord) (parts : List (List SearchWord))
    (hits : List ProjectedHit) (hcover : HitCoverage 2 seed parts hits)
    (h : packedRankLETwo (hits.map ProjectedHit.shift) = true) :
    finrank F₂ (span F₂ (lowRankTags (packedSpan seed) (packedSpan seed ⊔ sliceSpace))) ≤ 2 := by
  let U := packedSpan seed
  let tags := hits.map ProjectedHit.shift
  let π := U.mkQ.comp flatOperator.toLinearMap
  have hle : span F₂ (lowRankTags U (U ⊔ sliceSpace)) ≤ (rowSpan tags).map π := by
    apply span_le.mpr
    rintro _ ⟨A,⟨hA,hr⟩,rfl⟩
    by_cases hU : A ∈ U
    · have hq : U.mkQ A = 0 := (Quotient.mk_eq_zero U).mpr hU
      rw [hq]
      exact zero_mem _
    · obtain ⟨w,rfl⟩ := packedOperator_surjective A
      have hS : packedOperator w ∈ packedSpan (addPackedSlices seed) := by
        rwa [addPackedSlices,packedSpan_append,packedSpan_slices]
      obtain ⟨hit, hh, _, hshift, _⟩ := hcover w hS hU hr
      have hq : U.mkQ (packedOperator w) = U.mkQ (packedOperator hit.shift) := by
        have h₀ : U.mkQ (packedOperator (w ^^^ hit.shift)) = 0 := (Quotient.mk_eq_zero U).mpr hshift
        rw [packedOperator_xor, ← operator_sub_eq_add, map_sub] at h₀
        exact sub_eq_zero.mp h₀
      rw [hq]
      exact ⟨rowVector hit.shift,
        subset_span ⟨_, List.mem_map.mpr ⟨hit,hh,rfl⟩,rfl⟩,rfl⟩
  exact (finrank_mono hle).trans ((Submodule.finrank_map_le _ _).trans
    ((packedRankLETwo_iff _).mp h))

private theorem checkRank14ProjectedHits_sound (groups : SplitBox) (fixed : List SearchWord)
    (hits : List ProjectedHit) (parts : List (List SearchWord)) (hp : parts ∈ chooseSplittings groups)
    (hlen : (fixed ++ parts.flatten).length = 14)
    (hi : finrank F₂ (packedSpan (fixed ++ parts.flatten) ⊓ sliceSpace : Submodule F₂ Operator) = 3)
    (hcover : HitCoverage 2 (fixed ++ parts.flatten) parts hits)
    (h : checkRank14ProjectedHits fixed hits groups = true) :
    ExcludesPackedSeed (fixed ++ parts.flatten) := by
  induction groups generalizing fixed hits parts with
  | nil =>
    have : parts = [] := by simpa [chooseSplittings] using hp
    subst parts
    simp only [List.flatten_nil, List.append_nil] at hlen hi hcover ⊢
    have hi' : finrank F₂ (packedSpan fixed ⊓ sliceSpace : Submodule F₂ Operator) = 3 :=
      (congrArg (fun (rows : List SearchWord) =>
        finrank F₂ (packedSpan rows ⊓ sliceSpace : Submodule F₂ Operator) = 3)
        (List.append_nil fixed)).mp hi
    exact checkRank14Census_sound fixed (hits.map ProjectedHit.word) hlen hi'
      (fun w hw => by
        obtain ⟨hS,hU,hr⟩ := (mem_externalLowRank _ _ _).mp hw
        exact hcover.words w hS hU hr) h
  | cons g gs ih =>
    obtain ⟨p,hpg,ps,hps,rfl⟩ : ∃ p ∈ g, ∃ ps ∈ chooseSplittings gs, p :: ps = parts := by
      simpa only [chooseSplittings,List.mem_flatMap,List.mem_map] using hp
    rcases Bool.or_eq_true_iff.mp h with htag | hnext
    · exact excludesPackedSeed_of_low_rank_sieve hlen hi (projectedTags_rank_bound _ _ _ hcover htag)
    · rw [List.flatten_cons, ← List.append_assoc] at hlen hi ⊢
      exact ih (fixed ++ p) _ ps hps hlen hi
        (by simpa only [List.flatten_cons,List.append_assoc] using hcover.tail)
        (List.all_eq_true.mp hnext p hpg)

theorem checkRank14ProjectedBox_sound (groups : SplitBox) (field : List (BitVec 7))
    (h : checkRank14ProjectedBox groups field = true) : Rank14BoxExcludes groups := by
  obtain ⟨hc,hs⟩ := Bool.and_eq_true_iff.mp h
  intro parts hp hlen hi
  let shifts := field.map sliceWord
  let hits := projectedHits 2 groups shifts
  have hcover := HitCoverage.of_split 2 groups parts shifts hp hc
  rcases Bool.or_eq_true_iff.mp hs with htags | hsearch
  · have hsmall : packedRankLETwo (hits.map ProjectedHit.shift) = true :=
      checkProjectedTags_sound groups shifts htags
    exact excludesPackedSeed_of_low_rank_sieve hlen hi
      (projectedTags_rank_bound _ _ _ hcover hsmall)
  · exact checkRank14ProjectedHits_sound groups [] hits parts hp hlen hi hcover hsearch

private theorem sortTypeThreeBox_perm (groups : SplitBox) : (sortTypeThreeBox groups).Perm groups := by
  unfold sortTypeThreeBox
  split
  · exact List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _
      ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))))))
  · rfl

private theorem chooseSplittings_perm {groups groups' : SplitBox} (h : groups.Perm groups')
    (parts : List (List (BitVec 49))) (hp : parts ∈ chooseSplittings groups) :
    ∃ ys ∈ chooseSplittings groups', ys.flatten.Perm parts.flatten := by
  induction h generalizing parts with
  | nil => exact ⟨parts,hp,List.Perm.refl _⟩
  | cons g _ ih =>
    obtain ⟨p,hpg,ps,hps,rfl⟩ := by
      simpa only [chooseSplittings,List.mem_flatMap,List.mem_map] using hp
    obtain ⟨ys,hy,hperm⟩ := ih ps hps
    exact ⟨p :: ys,List.mem_flatMap.mpr ⟨p,hpg,List.mem_map.mpr ⟨ys,hy,rfl⟩⟩,hperm.append_left _⟩
  | swap x y xs =>
    obtain ⟨p,hpg,ps,hps,rfl⟩ := by
      simpa only [chooseSplittings,List.mem_flatMap,List.mem_map] using hp
    obtain ⟨q,hqg,qs,hqs,rfl⟩ := by
      simpa only [chooseSplittings,List.mem_flatMap,List.mem_map] using hps
    refine ⟨q :: p :: qs,List.mem_flatMap.mpr ⟨q,hqg,List.mem_map.mpr ⟨p :: qs,
      List.mem_flatMap.mpr ⟨p,hpg,List.mem_map.mpr ⟨qs,hqs,rfl⟩⟩,rfl⟩⟩,?_⟩
    simpa only [List.flatten_cons,List.append_assoc] using (List.perm_append_comm (l₁ := q) (l₂ := p)).append_right qs.flatten
  | trans _ _ ih ih' =>
    obtain ⟨xs,hxs,hx⟩ := ih parts hp
    obtain ⟨ys,hys,hy⟩ := ih' xs hxs
    exact ⟨ys,hys,hy.trans hx⟩

theorem typeThreeCheckedBox_of_projected (a : Rank13Anchor) (field : List (BitVec 7))
    (h : typeThreeProjectedAnchor a field = true) (t : Rank13Triangle) (ht : t ∈ typeThreeTriangles a)
    (htrace : typeThreeTraceFirst a t = true) :
    Rank14BoxExcludes (typeThreeGroupBox a t) := by
  have hc := List.all_eq_true.mp h t ht
  rw [htrace,Bool.not_true,Bool.false_or] at hc
  have hb := checkRank14ProjectedBox_sound _ _ hc
  intro parts hp hl hi
  obtain ⟨ys,hy,hperm⟩ := chooseSplittings_perm (sortTypeThreeBox_perm _).symm parts hp
  have hlen := hperm.length_eq.trans hl
  have hs := packedSpan_perm hperm
  intro D hD hspan hli
  have hSp := packedSpan_fourteen parts.flatten hl
  exact (hb ys hy hlen (hs.symm ▸ hi)).of_span hlen _ D (hSp.symm.trans hs.symm) hD hspan hli

theorem typeThreeCheckedBoxes_of_projected
    (h : ∀ b c, (b,c) ∈ planeRepresentatives → typeThreeProjectedPlane (wordPlane b c) = true) :
    TypeThreeCheckedBoxes := by
  intro a b c hbc hp ho hcommon t ht htrace
  exact typeThreeCheckedBox_of_projected a _
    (List.all_eq_true.mp (h b c hbc) a (mem_typeThreeAnchors_of_normalized a b c hbc hp ho hcommon))
    t ht htrace

theorem typeFiveCheckedBoxes_of_projected
    (h : ∀ b c, (b,c) ∈ planeRepresentatives → typeFiveProjectedPlane (wordPlane b c) = true) :
    TypeFiveCheckedBoxes := by
  intro b c hbc hfeasible r hr f g hg
  have hh := h b c hbc
  unfold typeFiveProjectedPlane at hh
  change (if typeFivePlaneFeasible b c then _ else true) = true at hh
  rw [hfeasible,ite_eq_left (show true = true from rfl)] at hh
  have ha := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp hh r hr) f (mem_allFieldWords f)) g hg
  intro common x hc hs htrace t ht
  change (if !typeFiveTraceFirst r f g then true else
    if matrixRankTwoExactly common && rankSixVertex common (x 0) then
      (typeFiveTrianglesQuick x common (typeFiveAllowedFrom
        (edgeFilterFromCache (wordPlane b c) (cacheEdgeFilters (wordPlane b c)) x))).all fun t =>
          checkRank14ProjectedBox (typeFiveGroupBox x common t) (rank14FieldShifts (wordPlane b c))
    else true) = true at ha
  rw [edgeFilterFromCache_eq] at ha
  rw [htrace, Bool.not_true, ite_eq_right (by decide : false ≠ true), matrixRankTwoExactly_eq,
    packedRankTwoExactlyFast_eq, hc, beq_self_eq_true, hs, Bool.and_self,
    ite_eq_left (show true = true from rfl)] at ha
  exact checkRank14ProjectedBox_sound _ _ (List.all_eq_true.mp ha t ht)

end Lemmata.GF128Rank
