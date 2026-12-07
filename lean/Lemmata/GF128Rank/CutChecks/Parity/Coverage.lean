module

public import Lemmata.GF128Rank.ParityGenerate
public import Lemmata.GF128Rank.CutChecks.Parity.Representatives
public meta import Lemmata.GF128Rank.ParityGenerateCompute
public meta import Lemmata.GF128Rank.CutChecks.Parity.Representatives

@[expose] public section

namespace Lemmata.GF128Rank.CutChecks.Parity

set_option maxHeartbeats 0 in
private theorem generated_checked : checkGeneratedParity representatives = true := by native_decide

theorem systematic_parity_covered (tail : List (BitVec 4)) (hlen : tail.length = 5)
    (hn : ∀ x ∈ tail, x ≠ 0) :
    ∃ dst ∈ representatives, ∃ T : (Fin 4 → F₂) ≃ₗ[F₂] (Fin 4 → F₂),
      (((parityColumns tail).map rowVector).map T).Perm
        ((parityColumns (dst.map (BitVec.ofNat 4))).map rowVector) :=
  checkGeneratedParity_covers representatives generated_checked tail hlen hn

end Lemmata.GF128Rank.CutChecks.Parity
