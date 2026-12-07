module

public import Lemmata.GF128Rank.PlaneNormalization
public import Lemmata.GF128Rank.PlaneOrbitDataCompute
public meta import Lemmata.GF128Rank.PlaneOrbitDataCompute

@[expose] public section

namespace Lemmata.GF128Rank

private theorem generatedPlaneOrbit_checked : checkGeneratedOrbit = true := by native_decide

private theorem generatedOrbitShard_checked (b : BitVec 7) :
    checkOrbitShard planeRepresentatives b (generatedOrbitShard b) = true := by
  apply List.all_eq_true.mp generatedPlaneOrbit_checked b
  refine List.mem_map.mpr ⟨b.toNat, List.mem_range.mpr b.isLt, ?_⟩
  apply BitVec.eq_of_toNat_eq
  exact Nat.mod_eq_of_lt b.isLt

/-- Every normalized plane is covered by one of the proposed representatives. -/
theorem planeRepresentatives_cover_normalized {b c : BitVec 7}
    (hc : normalizedPlanePair b c) :
    ∃ (p q s : BitVec 7) (n : ℕ), (p, q) ∈ planeRepresentatives ∧ s ≠ 0 ∧ n < 7 ∧
      ∀ x, x ∈ wordPlane b c ↔ x ∈ wordPlaneAction s n (wordPlane p q) :=
  representatives_cover_normalized planeRepresentatives
    generatedOrbitShard generatedOrbitShard_checked hc

/-- The representatives cover all field affine planes avoiding zero. -/
theorem planeRepresentatives_cover_affine (x : Fin 4 → GF128)
    (hi : Function.Injective x) (hn : ∀ i, x i ≠ 0) (hx : ∑ i, x i = 0) :
    ∃ (p q : BitVec 7) (s : GF128) (n : ℕ), (p, q) ∈ planeRepresentatives ∧ s ≠ 0 ∧ n < 7 ∧
      ∀ z, (∃ i, x i = z) ↔
        ∃ w ∈ wordPlane p q, s * (frobenius^[n]) (decodeField w) = z :=
  representatives_cover_affine planeRepresentatives
    generatedOrbitShard generatedOrbitShard_checked x hi hn hx

theorem planeRepresentatives_length : planeRepresentatives.length = 93 := by decide +kernel

end Lemmata.GF128Rank
