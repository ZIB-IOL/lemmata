module

public import Lemmata.GF128Rank.TypeFiveNormalize

@[expose] public section

namespace Lemmata.GF128Rank

open Finset

/-- A vertex permutation relabels the six edges and fixes the common group. -/
def permuteTetrahedronGroup (p : Equiv.Perm (Fin 4)) (g : Fin 7) : Fin 7 :=
  if hg : g.val < 6 then
    let ends := tetrahedronEdgeEnds ⟨g.val,hg⟩
    tetrahedronEdgeLabel (p ends.1) (p ends.2)
  else 6

theorem permuteTetrahedronGroup_injective (p : Equiv.Perm (Fin 4)) :
    Function.Injective (permuteTetrahedronGroup p) := by
  revert p
  decide +kernel

theorem permuteTetrahedronGroup_cover (p : Equiv.Perm (Fin 4)) (i : Fin 4) :
    (incidentGroups i).image (permuteTetrahedronGroup p) = incidentGroups (p i) := by
  revert p i
  decide +kernel

noncomputable def TypeFiveStar.reindex {B : Fin 14 → Operator} {x : Fin 4 → GF128} {R : Fin 7 → Operator}
    (h : TypeFiveStar B x R) (p : Equiv.Perm (Fin 4)) :
    TypeFiveStar B (x ∘ p) (R ∘ permuteTetrahedronGroup p) where
  positions := h.positions ∘ permuteTetrahedronGroup p
  cover i := by
    obtain ⟨g,hg⟩ := h.cover i
    obtain ⟨j,rfl⟩ := (Finite.injective_iff_surjective.mp (permuteTetrahedronGroup_injective p)) g
    exact ⟨j,hg⟩
  disjoint i j hij := h.disjoint _ _ ((permuteTetrahedronGroup_injective p).ne hij)
  vertexInjective := h.vertexInjective.comp p.injective
  vertexNonzero i := h.vertexNonzero (p i)
  vertexSum := (Equiv.sum_comp p x).trans h.vertexSum
  groupSize i := h.groupSize _
  groupSum i := h.groupSum _
  groupRank i := h.groupRank _
  vertexIdentity i := by
    change slice (x (p i)) = ∑ g ∈ incidentGroups i, R (permuteTetrahedronGroup p g)
    rw [← Finset.sum_image (fun _ _ _ _ h => permuteTetrahedronGroup_injective p h),
      permuteTetrahedronGroup_cover]
    exact h.vertexIdentity _
  residualRank i := h.residualRank (p i)
  someRankSix := h.someRankSix.elim fun i hi => ⟨p.symm i, by
    change Module.finrank F₂ (LinearMap.range (slice (x (p (p.symm i))) - R 6)) = 6
    rw [p.apply_symm_apply]
    exact hi⟩

end Lemmata.GF128Rank
