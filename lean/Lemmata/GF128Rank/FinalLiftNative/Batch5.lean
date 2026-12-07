module

public import Lemmata.GF128Rank.FinalCutCompute
public meta import Lemmata.GF128Rank.FinalCutCompute

@[expose] public section

namespace Lemmata.GF128Rank.FinalLiftNative.Batch5

def tasks : List FinalLiftTask := [
  ⟨[1, 11, 37, 63, 22, 42, 44, 48, 2, 4, 8, 16, 32], [
    ⟨2, 4, 8⟩, ⟨2, 4, 24⟩, ⟨3, 4, 9⟩, ⟨2, 5, 9⟩, ⟨3, 4, 8⟩, ⟨3, 5, 9⟩, ⟨3, 5, 8⟩,
    ⟨2, 5, 24⟩, ⟨3, 5, 24⟩, ⟨3, 4, 24⟩, ⟨3, 5, 25⟩, ⟨3, 4, 25⟩]⟩,
  ⟨[1, 15, 55, 57, 22, 42, 44, 48, 2, 4, 8, 16, 32], [
    ⟨2, 4, 8⟩, ⟨3, 5, 8⟩, ⟨3, 4, 9⟩, ⟨2, 5, 9⟩, ⟨2, 4, 24⟩, ⟨2, 4, 16⟩, ⟨2, 5, 24⟩,
    ⟨3, 4, 24⟩, ⟨3, 4, 16⟩, ⟨3, 5, 16⟩, ⟨3, 5, 24⟩, ⟨3, 4, 17⟩, ⟨2, 5, 17⟩, ⟨3, 5, 25⟩,
    ⟨3, 4, 25⟩, ⟨3, 5, 17⟩]⟩,
  ⟨[1, 25, 47, 55, 22, 42, 44, 48, 2, 4, 8, 16, 32], [
    ⟨2, 4, 8⟩, ⟨3, 5, 8⟩, ⟨3, 4, 9⟩, ⟨2, 5, 9⟩]⟩,
  ⟨[1, 7, 11, 19, 46, 50, 52, 56, 2, 4, 8, 16, 32], [
    ⟨3, 4, 9⟩, ⟨2, 4, 8⟩, ⟨3, 5, 9⟩, ⟨3, 4, 8⟩]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem checked : tasks.all FinalLiftTask.check = true := by native_decide

end Lemmata.GF128Rank.FinalLiftNative.Batch5
