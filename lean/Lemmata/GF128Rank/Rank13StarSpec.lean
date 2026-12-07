module

public import Lemmata.GF128Rank.Rank13StarCompute
public import Lemmata.GF128Rank.WordTrieSpec
public import Lemmata.GF128Rank.EdgeEnumeration

@[expose] public section

namespace Lemmata.GF128Rank

open LinearMap Module

theorem mem_distinctEdges_iff (xs : List (BitVec 49)) (w : BitVec 49) :
    w ∈ distinctEdges xs ↔ w ∈ xs := by
  constructor
  · intro h
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp h
    obtain ⟨hlt, hc⟩ := (WordTrie.mem_words _ _).mp hn
    apply (WordTrie.contains_fromList_iff _ _).mp
    change (WordTrie.fromList xs).contains (n % 2 ^ 49) = true
    rwa [Nat.mod_eq_of_lt hlt]
  · intro h
    apply List.mem_map.mpr
    refine ⟨w.toNat, (WordTrie.mem_words _ _).mpr ⟨w.toFin.isLt,
      (WordTrie.contains_fromList_iff _ _).mpr h⟩, ?_⟩
    exact BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt w.toFin.isLt)

/-- A triangle is enumerated exactly when all six reconstructed edge
matrices occur in their common-summand lists. -/
theorem mem_rank13Triangles_iff (x : Rank13Anchor) (t : Rank13Triangle) :
    t ∈ rank13Triangles x ↔
      t.edge01 ∈ commonRankTwoEdges x.x0 x.x1 x.common ∧
      t.edge02 ∈ commonRankTwoEdges x.x0 x.x2 x.common ∧
      t.edge03 x ∈ commonRankTwoEdges x.x0 x.x3 x.common ∧
      t.edge12 ∈ commonRankTwoEdges x.x1 x.x2 x.common ∧
      t.edge13 x ∈ commonRankTwoEdges x.x1 x.x3 x.common ∧
      t.edge23 x ∈ commonRankTwoEdges x.x2 x.x3 x.common := by
  simp only [rank13Triangles, List.mem_flatMap, mem_distinctEdges_iff,
    WordTrie.contains_fromList_iff, Bool.and_eq_true]
  constructor
  · rintro ⟨a, ha, b, hb, hw⟩
    split at hw
    · rename_i h
      obtain ⟨c, hc, he⟩ := List.mem_filterMap.mp hw
      split at he
      · rename_i h'
        cases (Option.some.inj he)
        exact ⟨ha, hb, h, (mem_distinctEdges_iff _ _).mp hc, h'.1, h'.2⟩
      · contradiction
    · simp at hw
  · rintro ⟨ha, hb, hc, hd, he, hf⟩
    refine ⟨t.edge01, ha, t.edge02, hb, ?_⟩
    have hc' : residualWord x.x0 x.common ^^^ t.edge01 ^^^ t.edge02 ∈
        commonRankTwoEdges x.x0 x.x3 x.common := hc
    rw [ite_eq_left hc']
    apply List.mem_filterMap.mpr
    refine ⟨t.edge12, (mem_distinctEdges_iff _ _).mpr hd, ?_⟩
    have hh : (⟨t.edge01, t.edge02, t.edge12⟩ : Rank13Triangle) = t := rfl
    simp only [hh, Bool.and_eq_true, WordTrie.contains_fromList_iff, he, hf, and_self, ite_true]

theorem packedOperator_residualWord (x common : BitVec 7) :
    packedOperator (residualWord x common) = normalizedResidual x common := by
  rw [residualWord, packedOperator_xor, sliceWord_spec, packedAtom_operator]
  ext z
  change _ + decodeForm common z • decodeField 1 = _
  rw [decodeField_one]
  change slice (decodeField x) z + decodeForm common z • (1 : GF128) =
    slice (decodeField x) z - decodeForm common z • (1 : GF128)
  rw [CharTwo.sub_eq_add]

/-- The first three vertex equations force the three outgoing edge words. -/
theorem rank13_star_forced (x : Rank13Anchor) (t : Rank13Triangle)
    (e03 e13 e23 : BitVec 49)
    (h0 : packedOperator t.edge01 + packedOperator t.edge02 + packedOperator e03 =
      normalizedResidual x.x0 x.common)
    (h1 : packedOperator t.edge01 + packedOperator t.edge12 + packedOperator e13 =
      normalizedResidual x.x1 x.common)
    (h2 : packedOperator t.edge02 + packedOperator t.edge12 + packedOperator e23 =
      normalizedResidual x.x2 x.common) :
    t.edge03 x = e03 ∧ t.edge13 x = e13 ∧ t.edge23 x = e23 := by
  have force (a b c : BitVec 49) (v : BitVec 7)
      (hh : packedOperator a + packedOperator b + packedOperator c = normalizedResidual v x.common) :
      residualWord v x.common ^^^ a ^^^ b = c := by
    have h' : (a ^^^ b ^^^ c) = residualWord v x.common := by
      apply packedOperator_injective
      rwa [packedOperator_xor, packedOperator_xor, packedOperator_residualWord]
    rw [← h', BitVec.xor_assoc ((a ^^^ b) ^^^ c) a b, BitVec.xor_comm (a ^^^ b) c,
      BitVec.xor_assoc c (a ^^^ b) (a ^^^ b)]
    simp
  exact ⟨force _ _ _ _ h0, force _ _ _ _ h1, force _ _ _ _ h2⟩

end Lemmata.GF128Rank
