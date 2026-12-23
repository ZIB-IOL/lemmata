module

public import Lemmata.TspBounds.TspKit.PrismJointPart0
public import Lemmata.TspBounds.TspKit.PrismJointPart1
public import Lemmata.TspBounds.TspKit.PrismJointPart2
public import Lemmata.TspBounds.TspKit.PrismJointPart3
public import Lemmata.TspBounds.TspKit.PrismJointPart4
public import Lemmata.TspBounds.TspKit.PrismJointPart5
public import Lemmata.TspBounds.TspKit.PrismJointPart6
public import Lemmata.TspBounds.TspKit.PrismJointPart7

@[expose] public section

namespace Lemmata.TspBounds

namespace Prism.Tensor.Joint
set_option maxHeartbeats 1300000
lemma ready_all (d : Signs) : Ready d := by
  have he : d = ![d 0,d 1,d 2,d 3,d 4] := by funext i;fin_cases i <;> rfl
  rw [he]
  cases d 0 <;> cases d 1 <;> cases d 2 <;> cases d 3 <;> cases d 4
  · exact ready0
  · exact ready1
  · exact ready2
  · exact ready3
  · exact ready4
  · exact ready5
  · exact ready6
  · exact ready7
  · exact ready8
  · exact ready9
  · exact ready10
  · exact ready11
  · exact ready12
  · exact ready13
  · exact ready14
  · exact ready15
  · exact ready16
  · exact ready17
  · exact ready18
  · exact ready19
  · exact ready20
  · exact ready21
  · exact ready22
  · exact ready23
  · exact ready24
  · exact ready25
  · exact ready26
  · exact ready27
  · exact ready28
  · exact ready29
  · exact ready30
  · exact ready31

theorem bound : Bound := of_checks ready_all
end Prism.Tensor.Joint
