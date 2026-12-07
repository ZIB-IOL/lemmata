module

public import Lemmata.GF128Rank.ProjectedRank14
public import Lemmata.GF128Rank.ProjectedRank13Compute
public import Lemmata.GF128Rank.Rank13Full
public import Lemmata.GF128Rank.Rank13StarSpec

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule LinearMap

private theorem checkRank13ProjectedSplits_sound (groups : SplitBox) (fixed : List SearchWord)
    (hits : List ProjectedHit) (parts : List (List SearchWord)) (hp : parts ∈ chooseSplittings groups)
    (hcover : HitCoverage 3 (fixed ++ parts.flatten) parts hits)
    (h : checkRank13ProjectedSplits fixed hits groups = true)
    (A : Fin 7 → Operator)
    (hQ : Rank13ExtensionQuotient (packedSpan (fixed ++ parts.flatten))
      (packedSpan (addPackedSlices (fixed ++ parts.flatten))) A)
    (hA : ∀ i, IsRankOne (A i)) : False := by
  induction groups generalizing fixed hits parts with
  | nil =>
    have : parts = [] := by simpa [chooseSplittings] using hp
    subst parts
    exact checkRank13Census_sound fixed (hits.map ProjectedHit.word)
      (by simpa using hcover.words) h A (by simpa using hQ) hA
  | cons g gs ih =>
    obtain ⟨p,hpg,ps,hps,rfl⟩ : ∃ p ∈ g, ∃ ps ∈ chooseSplittings gs, p :: ps = parts := by
      simpa only [chooseSplittings,List.mem_flatMap,List.mem_map] using hp
    apply ih (fixed ++ p) _ ps hps
      (by simpa only [List.flatten_cons,List.append_assoc] using hcover.tail)
      (List.all_eq_true.mp h p hpg)
    simpa only [List.flatten_cons,List.append_assoc] using hQ

theorem checkRank13ProjectedBox_sound (a : Rank13Anchor) (t : Rank13Triangle)
    (h : checkRank13ProjectedBox a t = true) : ExcludesStar13 a t := by
  let groups := rank13SplitBox a t
  let shifts := (rank14FieldShifts [a.x0,a.x1,a.x2,a.x3]).map sliceWord
  let hits := projectedHits 3 groups shifts
  change (checkGroupSumComplement groups shifts && hits.all (fun h => !packedSmallRank 1 h.word) &&
    checkRank13ProjectedSplits [] hits groups) = true at h
  obtain ⟨⟨hc,hzero⟩,hs⟩ := by simpa only [Bool.and_eq_true] using h
  have hcover (parts : List (List SearchWord)) (hp : parts ∈ chooseSplittings groups) :
      HitCoverage 3 parts.flatten parts hits := HitCoverage.of_split 3 groups parts shifts hp hc
  constructor
  · intro parts hp _ A hA hS
    by_contra hn
    obtain ⟨w,rfl⟩ := packedOperator_surjective A
    have hr := (rankOne_iff_finrank_range_le_one _).mp hA
    have hS' : packedOperator w ∈ packedSpan (addPackedSlices parts.flatten) := by
      rwa [addPackedSlices,packedSpan_append,packedSpan_slices]
    obtain ⟨hit,hh,he,_,_⟩ := hcover parts hp w hS' hn (hr.trans (by decide))
    have hz := List.all_eq_true.mp hzero hit hh
    rw [he, (packedSmallRank_iff _ _).mpr hr] at hz
    contradiction
  · intro parts hp A hQ hA
    exact checkRank13ProjectedSplits_sound groups [] hits parts hp (hcover parts hp)
      hs A hQ hA

private theorem rank13TrianglesHash_complete (a : Rank13Anchor) (t : Rank13Triangle)
    (h : t ∈ rank13Triangles a) : t ∈ rank13TrianglesHash a := by
  have hm (b c : BitVec 7) (w : BitVec 49) :
      w ∈ commonRankTwoEdges b c a.common →
      w ∈ (Std.HashSet.ofList (commonRankTwoEdges b c a.common)).toList := by
    intro hw
    exact Std.HashSet.mem_toList.mpr (Std.HashSet.mem_ofList.mpr (List.contains_iff_mem.mpr hw))
  have hb (b c : BitVec 7) (w : BitVec 49) :
      w ∈ commonRankTwoEdges b c a.common →
      (Std.HashSet.ofList (commonRankTwoEdges b c a.common)).contains w = true := by
    intro hw
    exact Std.HashSet.mem_ofList.mpr (List.contains_iff_mem.mpr hw)
  obtain ⟨h01,h02,h03,h12,h13,h23⟩ := (mem_rank13Triangles_iff _ _).mp h
  refine List.mem_flatMap.mpr ⟨t.edge01,hm _ _ _ h01,List.mem_flatMap.mpr
    ⟨t.edge02,hm _ _ _ h02,?_⟩⟩
  have he := hb _ _ _ h03
  change t ∈ (if (Std.HashSet.ofList (commonRankTwoEdges a.x0 a.x3 a.common)).contains
      (t.edge03 a) then _ else [])
  rw [he,ite_eq_left (show true = true from rfl)]
  refine List.mem_filterMap.mpr ⟨t.edge12,hm _ _ _ h12,?_⟩
  have h13' := hb _ _ _ h13
  have h23' := hb _ _ _ h23
  change (if (Std.HashSet.ofList (commonRankTwoEdges a.x1 a.x3 a.common)).contains (t.edge13 a) &&
      (Std.HashSet.ofList (commonRankTwoEdges a.x2 a.x3 a.common)).contains (t.edge23 a)
    then some ⟨t.edge01,t.edge02,t.edge12⟩ else none) = some t
  simp [h13',h23']

theorem checkRank13ProjectedAnchor_sound (a : Rank13Anchor) (h : checkRank13ProjectedAnchor a = true)
    (t : Rank13Triangle) (ht : t ∈ rank13Triangles a) :
    Rank13StarCertificate ExcludesStar13 a t := by
  have hm : normalizeRank13Triangle a t ∈ rank13ProjectedTriangles a :=
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨t,rank13TrianglesHash_complete a t ht,rfl⟩)
  have hc := List.all_eq_true.mp h _ hm
  have hcheck := checkRank13ProjectedBox_sound a _ hc
  rw [normalizeRank13Triangle] at hcheck
  split at hcheck
  · rename_i hpeer
    exact checkedTracePeer_certificate ExcludesStar13 a t _ (Bool.and_eq_true_iff.mp hpeer).2 hcheck
  · exact ⟨t, LinearEquiv.refl _ _, hcheck, (fun _ => rfl), Submodule.map_id _, rfl, (fun _ => rfl)⟩

end Lemmata.GF128Rank
