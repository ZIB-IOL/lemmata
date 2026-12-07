module

public import Lemmata.GF128Rank.ResidualCatalogueCompute
public import Lemmata.GF128Rank.TwoCutTransfer

@[expose] public section

namespace Lemmata.GF128Rank

/-- The catalogue includes every retained lift and validates its recorded
change of message coordinates. -/
theorem checkResidualCatalogue_covers (tail : Fin 5 → BitVec 4) (reps : List (List (BitVec 6)))
    (rows : List ResidualLiftRecord) (hcheck : checkResidualCatalogue tail reps rows = true)
    (a b c : BitVec 5) (h : (b,c) ∈ retainedResidual13 tail a) :
    ∃ r ∈ reps, ∃ T : (Fin 6 → F₂) ≃ₗ[F₂] (Fin 6 → F₂),
      (((normalizeResidual13 tail a b c).map rowVector).map T).Perm (r.map rowVector) := by
  simp only [checkResidualCatalogue, Bool.and_eq_true, List.all_eq_true] at hcheck
  have he := hcheck.1 a (mem_maskWords a)
  change (retainedResidual13 tail a == _) = true at he
  rw [beq_iff_eq.mp he] at h
  obtain ⟨record, hrecord, he⟩ := List.mem_map.mp h
  obtain ⟨hmem,ha⟩ := List.mem_filter.mp hrecord
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  have hh := hcheck.2 record hmem
  unfold checkResidualRecord at hh
  split at hh
  · rename_i hlt
    rw [← beq_iff_eq.mp ha]
    exact ⟨_,List.getElem_mem hlt,checkColumnEquivalence_sound _ _ _ _ hh⟩
  · contradiction

end Lemmata.GF128Rank
