module

public import Lemmata.GF128Rank.Rank13Structure
public import Lemmata.GF128Rank.OrbitTransport
public import Lemmata.GF128Rank.Rank13StarSpec
public import Lemmata.GF128Rank.PlaneOrbitData

@[expose] public section

namespace Lemmata.GF128Rank

open Finset LinearMap Module Submodule

/-- The order on the four tight vertices can be chosen independently of
how the original restriction was presented. -/
theorem Rank13Star.reindex {x : Fin 4 → GF128} {R : Operator}
    {E : Fin 4 → Fin 4 → Operator} (h : Rank13Star x R E) (p : Equiv.Perm (Fin 4)) :
    Rank13Star (x ∘ p) R (fun i j => E (p i) (p j)) where
  vertexInjective := h.vertexInjective.comp p.injective
  vertexNonzero i := h.vertexNonzero (p i)
  vertexSum := (Equiv.sum_comp p x).trans h.vertexSum
  commonRank := h.commonRank
  commonDirect i := h.commonDirect (p i)
  edgeSymmetric i j := h.edgeSymmetric (p i) (p j)
  edgeZero i := h.edgeZero (p i)
  edgeRank i j hij := h.edgeRank (p i) (p j) (p.injective.ne hij)
  edgeDirect i j hij := h.edgeDirect (p i) (p j) (p.injective.ne hij)
  vertexIdentity i := (h.vertexIdentity (p i)).trans
    (congrArg (R + ·) (Equiv.sum_comp p (E (p i))).symm)

/-- Applying a slice-preserving rank isometry transports the complete
star identities. -/
theorem Rank13Star.transport {x : Fin 4 → GF128} {R : Operator}
    {E : Fin 4 → Fin 4 → Operator} (h : Rank13Star x R E)
    (G : Operator ≃ₗ[F₂] Operator) (f : GF128 ≃ₗ[F₂] GF128)
    (hRank : ∀ A : Operator, finrank F₂ (range (G A)) = finrank F₂ (range A))
    (hSlice : ∀ u, G (slice u) = slice (f u)) :
    Rank13Star (f ∘ x) (G R) (fun i j => G (E i j)) where
  vertexInjective := f.injective.comp h.vertexInjective
  vertexNonzero i := fun hz => h.vertexNonzero i (f.injective (hz.trans f.map_zero.symm))
  vertexSum := by simp [← map_sum, h.vertexSum]
  commonRank := (hRank R).trans h.commonRank
  commonDirect i := by
    change DirectOperatorSummand (slice (f (x i))) (G R)
    rw [← hSlice, DirectOperatorSummand, ← map_sub, hRank, hRank, hRank]
    exact h.commonDirect i
  edgeSymmetric i j := congrArg G (h.edgeSymmetric i j)
  edgeZero i := (congrArg G (h.edgeZero i)).trans G.map_zero
  edgeRank i j hij := (hRank _).trans (h.edgeRank i j hij)
  edgeDirect i j hij := by
    change DirectOperatorSummand (slice (f (x i)) - G R) (G (E i j))
    rw [← hSlice, ← map_sub, DirectOperatorSummand, ← map_sub, hRank, hRank, hRank]
    exact h.edgeDirect i j hij
  vertexIdentity i := by
    simpa only [Function.comp_apply, map_add, map_sum, hSlice] using congrArg G (h.vertexIdentity i)

/-- Interpret the ordered anchor vertices. -/
def Rank13Anchor.vertex (a : Rank13Anchor) : Fin 4 → BitVec 7 :=
  ![a.x0, a.x1, a.x2, a.x3]

private theorem star_first_row (a : Rank13Anchor) {E : Fin 4 → Fin 4 → Operator}
    (h : Rank13Star (decodeField ∘ a.vertex) ((decodeForm a.common).smulRight (1 : GF128)) E) :
    normalizedResidual a.x0 a.common = E 0 1 + E 0 2 + E 0 3 := by
  have he := h.vertexIdentity 0
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, h.edgeZero, zero_add,
    add_zero, Function.comp_apply, Rank13Anchor.vertex, Matrix.cons_val_zero] at he
  unfold normalizedResidual
  rw [he]
  abel

private theorem star_second_row (a : Rank13Anchor) {E : Fin 4 → Fin 4 → Operator}
    (h : Rank13Star (decodeField ∘ a.vertex) ((decodeForm a.common).smulRight (1 : GF128)) E) :
    normalizedResidual a.x1 a.common = E 0 1 + E 1 2 + E 1 3 := by
  have he := h.vertexIdentity 1
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    h.edgeZero, zero_add, add_zero, Function.comp_apply, Rank13Anchor.vertex,
    Matrix.cons_val_one, Matrix.cons_val_zero] at he
  change slice (decodeField a.x1) = _ at he
  unfold normalizedResidual
  rw [he, h.edgeSymmetric 1 0]
  abel

private theorem star_third_row (a : Rank13Anchor) {E : Fin 4 → Fin 4 → Operator}
    (h : Rank13Star (decodeField ∘ a.vertex) ((decodeForm a.common).smulRight (1 : GF128)) E) :
    normalizedResidual a.x2 a.common = E 0 2 + E 1 2 + E 2 3 := by
  have he := h.vertexIdentity 2
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at he
  change slice (decodeField a.x2) = (decodeForm a.common).smulRight (1 : GF128) +
    (E 2 0 + (E 2 1 + (E 2 2 + E 2 3))) at he
  unfold normalizedResidual
  rw [he, h.edgeZero 2, h.edgeSymmetric 2 0, h.edgeSymmetric 2 1]
  abel

/-- The packed triangle completely represents the six edges of a normalized
star, and the exact edge search contains it. -/
theorem Rank13Star.packedTriangle (a : Rank13Anchor) {E : Fin 4 → Fin 4 → Operator}
    (h : Rank13Star (decodeField ∘ a.vertex) ((decodeForm a.common).smulRight (1 : GF128)) E) :
    ∃ t ∈ rank13Triangles a,
      ∀ g : Fin 6, packedOperator ((t.edges a)[g.val]?.getD 0) =
        E (tetrahedronEdgeEnds g).1 (tetrahedronEdgeEnds g).2 := by
  obtain ⟨e01, he01⟩ := packedOperator_surjective (E 0 1)
  obtain ⟨e02, he02⟩ := packedOperator_surjective (E 0 2)
  obtain ⟨e12, he12⟩ := packedOperator_surjective (E 1 2)
  obtain ⟨e03, he03⟩ := packedOperator_surjective (E 0 3)
  obtain ⟨e13, he13⟩ := packedOperator_surjective (E 1 3)
  obtain ⟨e23, he23⟩ := packedOperator_surjective (E 2 3)
  let t : Rank13Triangle := ⟨e01, e02, e12⟩
  obtain ⟨hf03, hf13, hf23⟩ := rank13_star_forced a t e03 e13 e23
    (by change packedOperator e01 + packedOperator e02 + packedOperator e03 = _
        rw [he01, he02, he03, star_first_row a h])
    (by change packedOperator e01 + packedOperator e12 + packedOperator e13 = _
        rw [he01, he12, he13, star_second_row a h])
    (by change packedOperator e02 + packedOperator e12 + packedOperator e23 = _
        rw [he02, he12, he23, star_third_row a h])
  have hg03 := (congrArg packedOperator hf03).trans he03
  have hg13 := (congrArg packedOperator hf13).trans he13
  have hg23 := (congrArg packedOperator hf23).trans he23
  have hn (i : Fin 4) : a.vertex i ≠ 0 := by
    intro hi
    apply h.vertexNonzero i
    change decodeField (a.vertex i) = 0
    rw [hi]
    exact decodeField_zero
  have hform : decodeForm a.common ≠ 0 := by
    intro he
    have hh := h.commonRank
    rw [he, show (0 : GF128 →ₗ[F₂] F₂).smulRight (1 : GF128) = 0 by ext y; simp,
      LinearMap.range_zero, finrank_bot] at hh
    omega
  have hc (i : Fin 4) : decodeForm a.common (decodeField (a.vertex i))⁻¹ = 1 :=
    normalized_common_eval_inv _ (h.vertexNonzero i) _ hform (h.commonDirect i)
  have hedge (i j : Fin 4) (hij : i ≠ j) (w : BitVec 49) (hw : packedOperator w = E i j) :
      w ∈ commonRankTwoEdges (a.vertex i) (a.vertex j) a.common := by
    apply mem_commonRankTwoEdges_complete (hn i) (hn j) (hc i) (hc j) w
    · rw [hw]
      exact h.edgeRank i j hij
    · exact hw ▸ h.edgeDirect i j hij
    · rw [hw, h.edgeSymmetric i j]
      exact h.edgeDirect j i (Ne.symm hij)
  refine ⟨t, (mem_rank13Triangles_iff _ _).mpr ?_, ?_⟩
  · exact ⟨hedge 0 1 (by decide) _ he01, hedge 0 2 (by decide) _ he02,
      hedge 0 3 (by decide) _ hg03, hedge 1 2 (by decide) _ he12,
      hedge 1 3 (by decide) _ hg13, hedge 2 3 (by decide) _ hg23⟩
  · intro g
    fin_cases g
    · exact he01
    · exact he02
    · exact hg03
    · exact he12
    · exact hg13
    · exact hg23

end Lemmata.GF128Rank
