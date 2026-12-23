module

public import Lemmata.TspBounds.TspKit.PrismSpin00
public import Lemmata.TspBounds.TspKit.PrismSpin01
public import Lemmata.TspBounds.TspKit.PrismSpin02
public import Lemmata.TspBounds.TspKit.PrismSpin03
public import Lemmata.TspBounds.TspKit.PrismSpin04
public import Lemmata.TspBounds.TspKit.PrismSpin05
public import Lemmata.TspBounds.TspKit.PrismSpin06
public import Lemmata.TspBounds.TspKit.PrismSpin07
public import Lemmata.TspBounds.TspKit.PrismSpin08
public import Lemmata.TspBounds.TspKit.PrismSpin09
public import Lemmata.TspBounds.TspKit.PrismSpin10
public import Lemmata.TspBounds.TspKit.PrismSpin11
public import Lemmata.TspBounds.TspKit.PrismSpin12
public import Lemmata.TspBounds.TspKit.PrismSpin13
public import Lemmata.TspBounds.TspKit.PrismSpin14
public import Lemmata.TspBounds.TspKit.PrismSpin15
public import Lemmata.TspBounds.TspKit.PrismSpin16
public import Lemmata.TspBounds.TspKit.PrismSpin17
public import Lemmata.TspBounds.TspKit.PrismSpin18
public import Lemmata.TspBounds.TspKit.PrismSpin19
public import Lemmata.TspBounds.TspKit.PrismSpin20
public import Lemmata.TspBounds.TspKit.PrismSpin21
public import Lemmata.TspBounds.TspKit.PrismSpin22
public import Lemmata.TspBounds.TspKit.PrismSpin23
public import Lemmata.TspBounds.TspKit.PrismSpin24
public import Lemmata.TspBounds.TspKit.PrismSpin25
public import Lemmata.TspBounds.TspKit.PrismSpin26
public import Lemmata.TspBounds.TspKit.PrismSpin27
public import Lemmata.TspBounds.TspKit.PrismSpin28
public import Lemmata.TspBounds.TspKit.PrismSpin29
public import Lemmata.TspBounds.TspKit.PrismSpin30
public import Lemmata.TspBounds.TspKit.PrismSpin31

@[expose] public section

namespace Lemmata.TspBounds

/-! The first of the three arithmetic inputs. -/
namespace Prism.Tensor
set_option maxHeartbeats 1300000
lemma ready_all (d : Signs) : Cube.Ready d := by
  have he : d = ![d 0,d 1,d 2,d 3,d 4] := by funext i;fin_cases i <;> rfl
  rw [he]
  cases d 0 <;> cases d 1 <;> cases d 2 <;> cases d 3 <;> cases d 4
  · exact Cube.ready0
  · exact Cube.ready1
  · exact Cube.ready2
  · exact Cube.ready3
  · exact Cube.ready4
  · exact Cube.ready5
  · exact Cube.ready6
  · exact Cube.ready7
  · exact Cube.ready8
  · exact Cube.ready9
  · exact Cube.ready10
  · exact Cube.ready11
  · exact Cube.ready12
  · exact Cube.ready13
  · exact Cube.ready14
  · exact Cube.ready15
  · exact Cube.ready16
  · exact Cube.ready17
  · exact Cube.ready18
  · exact Cube.ready19
  · exact Cube.ready20
  · exact Cube.ready21
  · exact Cube.ready22
  · exact Cube.ready23
  · exact Cube.ready24
  · exact Cube.ready25
  · exact Cube.ready26
  · exact Cube.ready27
  · exact Cube.ready28
  · exact Cube.ready29
  · exact Cube.ready30
  · exact Cube.ready31

theorem boundary : Boundary := Cube.of_checks ready_all
end Prism.Tensor
