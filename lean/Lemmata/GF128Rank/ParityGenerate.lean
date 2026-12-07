module

public import Lemmata.GF128Rank.ParityGenerateCompute
public import Lemmata.GF128Rank.PackedCodes

@[expose] public section

namespace Lemmata.GF128Rank

theorem checkGeneratedParity_covers (reps : List (List Nat)) (hc : checkGeneratedParity reps = true)
    (tail : List (BitVec 4)) (hlen : tail.length = 5) (hn : ∀ x ∈ tail, x ≠ 0) :
    ∃ dst ∈ reps, ∃ T : (Fin 4 → F₂) ≃ₗ[F₂] (Fin 4 → F₂),
      (((parityColumns tail).map rowVector).map T).Perm
        ((parityColumns (dst.map (BitVec.ofNat 4))).map rowVector) := by
  let xs := (sortMasks tail).map BitVec.toNat
  have hx : xs ∈ sortedMask 5 16 1 := by
    apply mem_sortedMask.mpr
    refine ⟨by simpa [xs, (sortMasks_perm tail).length_eq] using hlen, ?_, ?_⟩
    · exact (sortMasks_sorted tail).imp_of_mem (by intro a b _ _ hle; exact hle) |>.map _
        (fun _ _ hle => hle)
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      have hw0 := hn w ((sortMasks_perm tail).mem_iff.mp hw)
      have hp : w.toNat ≠ 0 := fun h' => hw0 (BitVec.eq_of_toNat_eq h')
      exact ⟨by omega, w.isLt⟩
  unfold checkGeneratedParity at hc
  have hh := List.all_eq_true.mp hc xs hx
  split at hh
  · contradiction
  · rename_i row _
    obtain ⟨he,hrow⟩ := Bool.and_eq_true_iff.mp hh
    unfold checkParityOrbitRow at hrow
    split at hrow
    · contradiction
    · rename_i dst hdst
      obtain ⟨T, hT⟩ := checkColumnEquivalence_sound _ _ _ _ hrow
      have hsort : row.tail.map (BitVec.ofNat 4) = sortMasks tail := by
        rw [beq_iff_eq.mp he]
        simp [xs,List.map_map,Function.comp_def,BitVec.ofNat_toNat]
      rw [hsort] at hT
      exact ⟨dst, List.mem_of_getElem? hdst, T,
        ((((sortMasks_perm tail).symm.append_left [1,2,4,8]).map rowVector).map T).trans hT⟩

end Lemmata.GF128Rank
