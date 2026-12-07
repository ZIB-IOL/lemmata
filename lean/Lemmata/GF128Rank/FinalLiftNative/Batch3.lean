module

public import Lemmata.GF128Rank.FinalCutCompute
public meta import Lemmata.GF128Rank.FinalCutCompute

@[expose] public section

namespace Lemmata.GF128Rank.FinalLiftNative.Batch3

def tasks : List FinalLiftTask := [
  ⟨[1, 7, 11, 25, 22, 42, 44, 48, 2, 4, 8, 16, 32], []⟩,
  ⟨[1, 7, 11, 51, 22, 42, 44, 48, 2, 4, 8, 16, 32], []⟩,
  ⟨[1, 7, 11, 53, 22, 42, 44, 48, 2, 4, 8, 16, 32], []⟩,
  ⟨[1, 7, 11, 57, 22, 42, 44, 48, 2, 4, 8, 16, 32], []⟩,
  ⟨[1, 7, 25, 63, 22, 42, 44, 48, 2, 4, 8, 16, 32], [
    ⟨2, 4, 24⟩, ⟨2, 4, 16⟩, ⟨2, 5, 24⟩, ⟨3, 4, 25⟩, ⟨3, 4, 16⟩, ⟨3, 5, 16⟩, ⟨3, 5, 24⟩,
    ⟨3, 5, 25⟩, ⟨3, 4, 17⟩, ⟨2, 5, 17⟩, ⟨3, 5, 17⟩, ⟨3, 4, 24⟩]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem checked : tasks.all FinalLiftTask.check = true := by native_decide

end Lemmata.GF128Rank.FinalLiftNative.Batch3
