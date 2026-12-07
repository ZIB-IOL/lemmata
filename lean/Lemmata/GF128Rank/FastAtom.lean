module

public import Lemmata.GF128Rank.FastAtomCompute
public import Lemmata.GF128Rank.OperatorWords
public meta import Lemmata.GF128Rank.FastAtomCompute

@[expose] public section

namespace Lemmata.GF128Rank

set_option maxHeartbeats 0 in
private theorem packedAtomFast_checked :
    allFieldWords.all (fun a => allFieldWords.all (fun f => packedAtomFast a f == packedAtom a f)) = true := by
  native_decide

theorem packedAtomFast_eq (a f : BitVec 7) : packedAtomFast a f = packedAtom a f :=
  beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp packedAtomFast_checked a
    (mem_allFieldWords a)) f (mem_allFieldWords f))

end Lemmata.GF128Rank
