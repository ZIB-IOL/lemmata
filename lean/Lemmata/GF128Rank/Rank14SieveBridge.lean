module

public import Lemmata.GF128Rank.SeedTransport
public import Lemmata.GF128Rank.RankTwoSieve
public import Lemmata.GF128Rank.GroupSplittings

@[expose] public section

namespace Lemmata.GF128Rank

open Finset LinearMap Module Submodule

/-- In the rank-fourteen geometry every extension forces three
independent low-rank quotient classes. -/
theorem rank14_extension_low_rank_required (B : Fin 14 → Operator) (C : Fin 6 → Operator)
    (hC : ∀ i, IsRankOne (C i))
    (hspan : sliceSpace ≤ span F₂ (Set.range (Sum.elim B C)))
    (hinter : finrank F₂ (RestrictedSpan B ⊓ sliceSpace : Submodule F₂ Operator) = 3)
    (hli : LinearIndependent F₂ (Sum.elim B C)) :
    3 ≤ finrank F₂ (span F₂ (lowRankTags (RestrictedSpan B) (SumWithSlices B))) := by
  classical
  obtain ⟨L, hL, hind, hmem⟩ := rank14_extension_projection B C hspan hinter hli
  obtain ⟨q,r,_,_,_,hc⟩ := plane_points L hL
  let U := RestrictedSpan B
  let S := SumWithSlices B
  let π := U.mapQ S LinearMap.id le_sup_left
  let v := U.mkQ ∘ C
  have ho : (occupiedDirections π v).card ≤ 3 := by
    calc
      _ ≤ ((univ : Finset (Fin 3)).image (linePoints q r)).card := by
        apply card_le_card
        intro x hx
        obtain ⟨hn, hm⟩ := mem_erase.mp hx
        obtain ⟨i, _, rfl⟩ := mem_image.mp hm
        have he : π (v i) = S.mkQ (C i) := rfl
        have hm' : π (v i) ∈ L := by rw [he]; exact hmem i
        obtain ⟨j,hj⟩ := hc _ hm' hn
        exact mem_image.mpr ⟨j,mem_univ _,hj.symm⟩
      _ ≤ 3 := by
        have h := Finset.card_image_le (s := (univ : Finset (Fin 3))) (f := linePoints q r)
        simpa using h
  exact rankTwo_sieve_necessary U S le_sup_left C hC hind ho

/-- A packed seed that fails the rank-two sieve cannot extend. -/
theorem excludesPackedSeed_of_low_rank_sieve {rows : List (BitVec 49)} (hlen : rows.length = 14)
    (hinter : finrank F₂ (packedSpan rows ⊓ sliceSpace : Submodule F₂ Operator) = 3)
    (hs : finrank F₂ (span F₂ (lowRankTags (packedSpan rows) (packedSpan rows ⊔ sliceSpace))) ≤ 2) :
    ExcludesPackedSeed rows := by
  let B : Fin 14 → Operator := packedOperator ∘ fun i => rows[i.val]?.getD 0
  change ∀ C : Fin 6 → Operator, (∀ i, IsRankOne (C i)) →
    sliceSpace ≤ span F₂ (Set.range (Sum.elim B C)) → ¬ LinearIndependent F₂ (Sum.elim B C)
  intro C hC hspan hli
  have he : packedSpan rows = RestrictedSpan B := packedSpan_fourteen rows hlen
  rw [he] at hinter hs
  change finrank F₂ (span F₂ (lowRankTags (RestrictedSpan B) (SumWithSlices B))) ≤ 2 at hs
  have h := rank14_extension_low_rank_required B C hC hspan hinter hli
  exact (by omega : ¬ 3 ≤ finrank F₂ (span F₂ (lowRankTags (RestrictedSpan B) (SumWithSlices B)))) h

/-- The finite type-3 obligation after normalization and exact local
factorization. Every supplied split is an ordinary fourteen-word list. -/
def TypeThreeBoxExclusion : Prop :=
  ∀ (a : Rank13Anchor) (b c : BitVec 7), (b,c) ∈ planeRepresentatives →
    (List.ofFn a.vertex).Perm (wordPlane b c) →
    ∀ t ∈ typeThreeTriangles a, ∀ xs ∈ chooseSplittings (typeThreeGroupBox a t),
      xs.flatten.length = 14 → ExcludesPackedSeed xs.flatten

theorem excludesExtensions_typeThree_of_boxes (h : TypeThreeBoxExclusion) :
    ExcludesExtensions 14 type3Profile := by
  intro B C hB hC hs
  have hR (i : Fin 14) : IsRankOne (B i) := by
    obtain ⟨_,_,b,c,_,he,_,_,_⟩ := hB
    exact ⟨b i,c i,he i⟩
  obtain ⟨x,R,⟨star⟩⟩ := typeThree_star_of_restriction B hB
  obtain ⟨a,b,c,G,hbc,hverts,hRank,hSlices,hcommon,⟨normalized⟩⟩ := typeThree_normalize star
  have hR' (i : Fin 14) : IsRankOne ((G ∘ B) i) :=
    (rankOne_iff_finrank_range_le_one _).mpr (by
      change finrank F₂ (range (G (B i))) ≤ 1
      rw [hRank]
      exact (rankOne_iff_finrank_range_le_one _).mp (hR i))
  obtain ⟨t,ht,parts,hparts,hlen,hspan⟩ := normalized.packedSplittings a hcommon hR'
  exact (h a b c hbc hverts t ht parts hparts hlen).of_symmetry hlen B C G hRank hSlices
    hspan.symm hC hs

end Lemmata.GF128Rank
