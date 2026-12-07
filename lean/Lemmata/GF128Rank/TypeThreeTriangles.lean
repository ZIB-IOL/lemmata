module

public import Lemmata.GF128Rank.MatrixRankNative

public import Lemmata.GF128Rank.TypeThreeTrianglesCompute
public import Lemmata.GF128Rank.TypeThreeNormalize
public import Lemmata.GF128Rank.RankTwoFactors
public import Lemmata.GF128Rank.FastRankTwo

@[expose] public section

namespace Lemmata.GF128Rank

open Finset LinearMap Module

theorem mem_typeThreeTriangles_iff (a : Rank13Anchor) (t : Rank13Triangle) :
    t ∈ typeThreeTriangles a ↔
      t.edge01 ∈ commonRankTwoEdges a.x0 a.x1 a.common ∧
      t.edge02 ∈ commonRankTwoEdges a.x0 a.x2 a.common ∧
      t.edge12 ∈ commonRankOneEdges a.x1 a.x2 a.common ∧ typeThreeTriangleRanks a t = true := by
  constructor
  · intro h
    obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp h
    obtain ⟨y, hy, h⟩ := List.mem_flatMap.mp h
    dsimp only at h
    simp only [matrixRankNative_eq,matrixRankTwoExactly_eq,packedRankRows_eq,packedRankTwoExactlyFast_eq] at h
    split at h
    · rename_i h03
      obtain ⟨z, hz, h⟩ := List.mem_filterMap.mp h
      obtain ⟨hz,h13⟩ := List.mem_filter.mp hz
      split at h
      · rename_i h23
        obtain rfl : (⟨x,y,z⟩ : Rank13Triangle) = t := Option.some.inj h
        exact ⟨(mem_distinctEdges_iff _ _).mp hx, (mem_distinctEdges_iff _ _).mp hy,
          (mem_distinctEdges_iff _ _).mp hz, (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h03,h13⟩,h23⟩)⟩
      · contradiction
    · contradiction
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    obtain ⟨h0313,h23⟩ := Bool.and_eq_true_iff.mp h₄
    obtain ⟨h03,h13⟩ := Bool.and_eq_true_iff.mp h0313
    refine List.mem_flatMap.mpr ⟨_,(mem_distinctEdges_iff _ _).mpr h₁,List.mem_flatMap.mpr
      ⟨_,(mem_distinctEdges_iff _ _).mpr h₂,?_⟩⟩
    dsimp only
    simp only [matrixRankNative_eq,matrixRankTwoExactly_eq,packedRankRows_eq,packedRankTwoExactlyFast_eq]
    rw [if_pos (show (packedExactRank (residualWord a.x0 a.common ^^^ t.edge01 ^^^ t.edge02) == 2) = true from h03)]
    apply List.mem_filterMap.mpr
    refine ⟨_,List.mem_filter.mpr ⟨(mem_distinctEdges_iff _ _).mpr h₃,h13⟩,?_⟩
    change (if packedExactRank (t.edge23 a) == 3 then some ⟨t.edge01,t.edge02,t.edge12⟩
      else none) = some t
    rw [if_pos h23]

private theorem typeThree_labels :
    tetrahedronEdgeLabel 0 1 = 0 ∧ tetrahedronEdgeLabel 1 0 = 0 ∧
    tetrahedronEdgeLabel 0 2 = 1 ∧ tetrahedronEdgeLabel 2 0 = 1 ∧
    tetrahedronEdgeLabel 1 2 = 3 ∧ tetrahedronEdgeLabel 2 1 = 3 := by decide +kernel

/-- The packed type-3 search contains the inner triangle of every
normalized restriction and reconstructs its entire group family. -/
theorem TypeThreeStar.packedTriangle (a : Rank13Anchor) {B : Fin 14 → Operator} {R : Fin 7 → Operator}
    (h : TypeThreeStar B (decodeField ∘ a.vertex) R)
    (hc : R 6 = (decodeForm a.common).smulRight (1 : GF128)) :
    ∃ t ∈ typeThreeTriangles a,
      ∀ g : Fin 6, packedOperator ((t.edges a)[g.val]?.getD 0) = R g.castSucc := by
  have hr (g : Fin 7) : finrank F₂ (range (R g)) = groupedPattern3[g.val]?.getD 0 := h.groupRank g
  obtain ⟨e01, he01⟩ := packedOperator_surjective (R 0)
  obtain ⟨e02, he02⟩ := packedOperator_surjective (R 1)
  obtain ⟨e12, he12⟩ := packedOperator_surjective (R 3)
  obtain ⟨e03, he03⟩ := packedOperator_surjective (R 2)
  obtain ⟨e13, he13⟩ := packedOperator_surjective (R 4)
  obtain ⟨e23, he23⟩ := packedOperator_surjective (R 5)
  let t : Rank13Triangle := ⟨e01,e02,e12⟩
  obtain ⟨h03,h13,h23⟩ := h.forced
  have h₀ : R 0 + R 1 + R 2 = normalizedResidual a.x0 a.common := by
    unfold normalizedResidual
    change R 0 + R 1 + R 2 = slice ((decodeField ∘ a.vertex) 0) - _
    rw [← hc, h03]
    abel
  have h₁ : R 0 + R 3 + R 4 = normalizedResidual a.x1 a.common := by
    unfold normalizedResidual
    change R 0 + R 3 + R 4 = slice ((decodeField ∘ a.vertex) 1) - _
    rw [← hc, h13]
    abel
  have h₂ : R 1 + R 3 + R 5 = normalizedResidual a.x2 a.common := by
    unfold normalizedResidual
    change R 1 + R 3 + R 5 = slice ((decodeField ∘ a.vertex) 2) - _
    rw [← hc, h23]
    abel
  obtain ⟨hg03,hg13,hg23⟩ := rank13_star_forced a t e03 e13 e23
    (by change packedOperator e01 + packedOperator e02 + packedOperator e03 = _;
        rw [he01, he02, he03, h₀])
    (by change packedOperator e01 + packedOperator e12 + packedOperator e13 = _;
        rw [he01, he12, he13, h₁])
    (by change packedOperator e02 + packedOperator e12 + packedOperator e23 = _;
        rw [he02, he12, he23, h₂])
  have hn (i : Fin 4) : a.vertex i ≠ 0 := by
    intro hi
    apply h.vertexNonzero i
    change decodeField (a.vertex i) = 0
    rw [hi, decodeField_zero]
  have hf : decodeForm a.common ≠ 0 := by
    intro hf
    have hh := hr 6
    rw [hc, hf, show (0 : GF128 →ₗ[F₂] F₂).smulRight (1 : GF128) = 0 by ext y; simp,
      LinearMap.range_zero, finrank_bot] at hh
    contradiction
  have he (i : Fin 3) : decodeForm a.common (decodeField (a.vertex i.castSucc))⁻¹ = 1 := by
    have hh := h.commonDirect i
    rw [hc] at hh
    exact normalized_common_eval_inv _ (h.vertexNonzero _) _ hf hh
  have hed (i j : Fin 3) (hne : i ≠ j) :
      DirectOperatorSummand (normalizedResidual (a.vertex i.castSucc) a.common)
        (R (tetrahedronEdgeLabel i.castSucc j.castSucc)) := by
    have h' := h.edgeDirect i j.castSucc (fun he => hne (Fin.castSucc_injective _ he))
    rw [hc] at h'
    exact h'
  obtain ⟨l01,l10,l02,l20,l12,l21⟩ := typeThree_labels
  refine ⟨t, (mem_typeThreeTriangles_iff a t).mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · apply mem_commonRankTwoEdges_complete (hn 0) (hn 1) (he 0) (he 1)
    · exact he01 ▸ hr 0
    · exact he01 ▸ l01 ▸ hed 0 1 (by decide)
    · exact he01 ▸ l10 ▸ hed 1 0 (by decide)
  · apply mem_commonRankTwoEdges_complete (hn 0) (hn 2) (he 0) (he 2)
    · exact he02 ▸ hr 1
    · exact he02 ▸ l02 ▸ hed 0 2 (by decide)
    · exact he02 ▸ l20 ▸ hed 2 0 (by decide)
  · exact (mem_commonRankOneEdges_iff (hn 1) (hn 2) (he 1) (he 2) e12).mpr
      ⟨he12 ▸ hr 3, he12 ▸ l12 ▸ hed 1 2 (by decide), he12 ▸ l21 ▸ hed 2 1 (by decide)⟩
  · simp only [typeThreeTriangleRanks, Bool.and_eq_true, beq_iff_eq, hg03, hg13, hg23,
      packedExactRank_spec, ← finrank_packedOperator]
    rw [he03, he13, he23]
    exact ⟨⟨hr 2, hr 4⟩, hr 5⟩
  · intro g
    fin_cases g
    · exact he01
    · exact he02
    · exact (congrArg packedOperator hg03).trans he03
    · exact he12
    · exact (congrArg packedOperator hg13).trans he13
    · exact (congrArg packedOperator hg23).trans he23

end Lemmata.GF128Rank
