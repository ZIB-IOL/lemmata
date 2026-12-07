module

public import Lemmata.GF128Rank.LowerReduction
public import Lemmata.GF128Rank.EdgeEnumeration
public import Lemmata.GF128Rank.FibreIncidence

@[expose] public section

namespace Lemmata.GF128Rank

open Finset LinearMap Module

/-- The mask group corresponding to an unordered pair of vertices. The
diagonal value is used only as a total-function default. -/
def tetrahedronEdgeLabel : Fin 4 → Fin 4 → Fin 7 :=
  ![![6, 0, 1, 2], ![0, 6, 3, 4], ![1, 3, 6, 5], ![2, 4, 5, 6]]

theorem tetrahedronEdgeLabel_symmetric (i j : Fin 4) :
    tetrahedronEdgeLabel i j = tetrahedronEdgeLabel j i := by
  revert i j
  decide +kernel

theorem tetrahedronEdgeLabel_incident (i j : Fin 4) :
    tetrahedronEdgeLabel i j ∈ incidentGroups i := by
  revert i j
  decide +kernel

theorem tetrahedronEdgeLabel_ne_common (i j : Fin 4) (h : i ≠ j) :
    tetrahedronEdgeLabel i j ≠ 6 := by
  revert i j
  decide +kernel

theorem tetrahedronEdges_at_vertex (i : Fin 4) :
    insert 6 ((univ.erase i).image (tetrahedronEdgeLabel i)) = incidentGroups i := by
  revert i
  decide +kernel

theorem tetrahedronEdgeLabel_injective (i : Fin 4) :
    Function.Injective (tetrahedronEdgeLabel i) := by
  revert i
  decide +kernel

/-- The six edge matrices and the common term of a rank-13 restriction. -/
structure Rank13Star (x : Fin 4 → GF128) (R : Operator) (E : Fin 4 → Fin 4 → Operator) :
    Prop where
  vertexInjective : Function.Injective x
  vertexNonzero : ∀ i, x i ≠ 0
  vertexSum : ∑ i, x i = 0
  commonRank : finrank F₂ (range R) = 1
  commonDirect : ∀ i, DirectOperatorSummand (slice (x i)) R
  edgeSymmetric : ∀ i j, E i j = E j i
  edgeZero : ∀ i, E i i = 0
  edgeRank : ∀ i j, i ≠ j → finrank F₂ (range (E i j)) = 2
  edgeDirect : ∀ i j, i ≠ j → DirectOperatorSummand (slice (x i) - R) (E i j)
  vertexIdentity : ∀ i, slice (x i) = R + ∑ j, E i j

/-- The groups from the restriction include every original operator and
give the common operator and six edge operators. -/
structure Rank13Groups (B : Fin 13 → Operator) (R : Operator)
    (E : Fin 4 → Fin 4 → Operator) where
  positions : Fin 7 → Finset (Fin 13)
  cover : ∀ i, ∃ j, i ∈ positions j
  commonSize : (positions 6).card = 1
  edgeSize : ∀ g, g ≠ 6 → (positions g).card = 2
  commonSum : R = ∑ i ∈ positions 6, B i
  edgeSum : ∀ i j, i ≠ j → E i j = ∑ k ∈ positions (tetrahedronEdgeLabel i j), B k

/-- A thirteen-term restriction produces a tetrahedron of four tight field
slices with six rank-two edges and a shared rank-one term. -/
theorem rank13_grouped_star_of_restriction (B : Fin 13 → Operator)
    (hB : RestrictedAlgorithm [1, 2, 2, 2, 2, 2, 2] B) :
    ∃ (x : Fin 4 → GF128) (R : Operator) (E : Fin 4 → Fin 4 → Operator),
      Rank13Star x R E ∧ Nonempty (Rank13Groups B R E) := by
  classical
  obtain ⟨e, a, b, c, he, hterms, hnonzero, hmul, _⟩ := hB
  have hc : (axisProfileThree a).sum = 13 := by
    rw [axisProfileThree_sum]
    simp [supportOfForms, hnonzero]
  have hw := (axisProfileThree_minWeightSeven a).mpr
    (fun z hz => seven_le_active a b c (fun h => hz (he (h.trans e.map_zero.symm))) (hmul z))
  obtain ⟨w, _, hframe⟩ := List.any_eq_true.mp
    (profile13_hasFrame _ (axisProfileThree_length a) hc hw)
  have hv := ((frameMatches_spec _ _ (by decide : 4 ≤ 4) _).mp hframe).1
  have hvalid := (validFrame_spec w).mp hv
  let x (i : Fin 4) := e (rowVector (frameVertex w i))
  let G := tetrahedronGroup a b c w
  let R := G 6
  let E (i j : Fin 4) := if i = j then 0 else G (tetrahedronEdgeLabel i j)
  have hcard := frame_group_cardinalities a (by decide : 4 ≤ 4) hframe
  have hN (g : Fin 7) :
      (maskGroup a (frameGroup w g)).card = groupedPattern13[g.val]?.getD 0 := by
    have hh := congrArg (fun l : List ℕ => l[g.val]?.getD 0) hcard
    have hp : g.val < (List.ofFn fun j : Fin 7 => (maskGroup a (frameGroup w j)).card).length :=
      List.length_ofFn.symm ▸ g.isLt
    rw [List.getElem?_eq_getElem hp, Option.getD_some, List.getElem_ofFn] at hh
    exact hh
  have hK (g : Fin 7) :
      finrank F₂ (range (G g)) = groupedPattern13[g.val]?.getD 0 :=
    (tetrahedronGroup_rank_eq_card a b c e he hmul
      (by decide : 4 ≤ 4) (by decide : 3 ≤ 4) hframe g).trans (hN g)
  have hK' (g : Fin 7) (h : g ≠ 6) : groupedPattern13[g.val]?.getD 0 = 2 := by
    revert g
    decide +kernel
  have hgroupSum (g : Fin 7) : G g = ∑ k ∈ maskGroup a (frameGroup w g), B k := by
    simp [G, tetrahedronGroup, operatorSum, hterms]
  refine ⟨x, R, E, ?_, ?_⟩
  swap
  · refine ⟨⟨fun g => maskGroup a (frameGroup w g), ?_, hN 6,
        fun g hg => (hN g).trans (hK' g hg), hgroupSum 6, ?_⟩⟩
    · intro i
      have hn : formMaskThree (a i) ≠ 0 := fun h =>
        hnonzero i ((formMaskThree_eq_zero _).mp h)
      obtain ⟨g, hg⟩ := hvalid.2.2.2.2 _ hn
      exact ⟨g, by simp [maskGroup, hg]⟩
    · intro i j h
      exact (ite_eq_right h).trans (hgroupSum _)
  refine ⟨?_, ?_, ?_, hK 6, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact he.comp (rowVector_injective.comp hvalid.1)
  · intro i h
    exact hvalid.2.1 i (rowVector_injective ((he (h.trans e.map_zero.symm)).trans rowVector_zero.symm))
  · change (∑ i, e (rowVector (frameVertex w i))) = 0
    rw [← map_sum, frameVertex_zero_sum, map_zero]
  · intro i
    have ht := tetrahedronGroup_tight a b c e he hmul
      (by decide : 4 ≤ 4) hframe i.isLt (common_incident i)
    exact (rankDrop_iff _ _).mpr ht.2.2
  · intro i j
    by_cases h : i = j
    · simp [E, h]
    · have h' : j ≠ i := fun he => h he.symm
      simp only [E, ite_eq_right h, ite_eq_right h', tetrahedronEdgeLabel_symmetric i j]
  · intro i
    simp [E]
  · intro i j h
    rw [show E i j = G (tetrahedronEdgeLabel i j) from ite_eq_right h]
    exact (hK _).trans (hK' _ (tetrahedronEdgeLabel_ne_common i j h))
  · intro i j h
    rw [show E i j = G (tetrahedronEdgeLabel i j) from ite_eq_right h]
    exact tetrahedronEdge_tight_residual a b c e he hmul (by decide : 4 ≤ 4) hframe
      i.isLt (tetrahedronEdgeLabel_incident i j) (tetrahedronEdgeLabel_ne_common i j h)
  · intro i
    have hsum : (∑ j, E i j) = ∑ j ∈ univ.erase i, G (tetrahedronEdgeLabel i j) := by
      rw [← sum_erase_add _ _ (mem_univ i)]
      simp only [E, ite_true, add_zero]
      apply sum_congr rfl
      intro j hj
      rw [ite_eq_right (mem_erase.mp hj).1.symm]
    rw [slice_eq_tetrahedronSum a b c e hmul hv, ← tetrahedronEdges_at_vertex,
      sum_insert ?_, sum_image (tetrahedronEdgeLabel_injective i).injOn, hsum]
    intro h
    obtain ⟨j, hj, hj'⟩ := mem_image.mp h
    exact tetrahedronEdgeLabel_ne_common i j ((mem_erase.mp hj).1.symm) hj'

theorem rank13_star_of_restriction (B : Fin 13 → Operator)
    (hB : RestrictedAlgorithm [1, 2, 2, 2, 2, 2, 2] B) :
    ∃ (x : Fin 4 → GF128) (R : Operator) (E : Fin 4 → Fin 4 → Operator),
      Rank13Star x R E := by
  obtain ⟨x, R, E, h, _⟩ := rank13_grouped_star_of_restriction B hB
  exact ⟨x, R, E, h⟩

def tetrahedronEdgeEnds : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

theorem tetrahedronEdgeEnds_label (g : Fin 6) :
    tetrahedronEdgeLabel (tetrahedronEdgeEnds g).1 (tetrahedronEdgeEnds g).2 = g.castSucc := by
  revert g
  decide +kernel

theorem tetrahedronEdgeEnds_ne (g : Fin 6) :
    (tetrahedronEdgeEnds g).1 ≠ (tetrahedronEdgeEnds g).2 := by
  revert g
  decide +kernel

/-- Write the groups as one singleton and six explicit pairs, with equality
of the resulting atom set and the actual restricted basis. -/
theorem Rank13Groups.factors {B : Fin 13 → Operator} {R : Operator}
    {E : Fin 4 → Fin 4 → Operator} (h : Rank13Groups B R E) :
    ∃ A C : Fin 6 → Operator,
      (∀ g, E (tetrahedronEdgeEnds g).1 (tetrahedronEdgeEnds g).2 = A g + C g) ∧
      Set.range B = insert R (Set.range A ∪ Set.range C) := by
  classical
  obtain ⟨c, hc⟩ := card_eq_one.mp h.commonSize
  have hR : R = B c := by rw [h.commonSum, hc, sum_singleton]
  have hpair (g : Fin 6) : ∃ a b, a ≠ b ∧ h.positions g.castSucc = {a, b} :=
    card_eq_two.mp (h.edgeSize _ (by
      intro he
      have hh := congrArg Fin.val he
      change g.val = 6 at hh
      omega))
  choose a b hab hs using hpair
  refine ⟨B ∘ a, B ∘ b, ?_, ?_⟩
  · intro g
    rw [h.edgeSum _ _ (tetrahedronEdgeEnds_ne g), tetrahedronEdgeEnds_label, hs,
      sum_insert (by simpa using hab g), sum_singleton]
    rfl
  · ext X
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨g, hg⟩ := h.cover i
      by_cases hg6 : g = 6
      · subst g
        have hi : i = c := by simpa [hc] using hg
        exact Set.mem_insert_iff.mpr (Or.inl (hi ▸ hR.symm))
      · have hg' : g.val < 6 := by
          have hne : g.val ≠ 6 := fun h' => hg6 (Fin.ext h')
          omega
        let j : Fin 6 := ⟨g.val, hg'⟩
        have hj : j.castSucc = g := rfl
        rw [← hj, hs] at hg
        rcases mem_insert.mp hg with rfl | hi
        · exact Set.mem_insert_of_mem _ (Or.inl ⟨j, rfl⟩)
        · obtain rfl : i = b j := mem_singleton.mp hi
          exact Set.mem_insert_of_mem _ (Or.inr ⟨j, rfl⟩)
    · rintro (rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨c, hR.symm⟩
      · exact ⟨a j, rfl⟩
      · exact ⟨b j, rfl⟩

end Lemmata.GF128Rank
