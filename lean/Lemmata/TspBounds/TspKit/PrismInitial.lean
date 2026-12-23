module

public import Lemmata.TspBounds.TspKit.PrismSeedCheck0
public import Lemmata.TspBounds.TspKit.PrismSeedCheck1
public import Lemmata.TspBounds.TspKit.PrismSeedCheck2
public import Lemmata.TspBounds.TspKit.PrismSeedCheck3
public import Lemmata.TspBounds.TspKit.PrismSeedCheck4
public import Lemmata.TspBounds.TspKit.PrismSeedCheck5
public import Lemmata.TspBounds.TspKit.PrismSeedCheck6
public import Lemmata.TspBounds.TspKit.PrismSeedCheck7

@[expose] public section

namespace Lemmata.TspBounds

namespace Prism.Tensor.Pack
set_option maxHeartbeats 1300000
def initial (d : Signs) : ℕ :=
  (if d 0 then (if d 1 then (if d 2 then (if d 3 then (if d 4 then row31 else row30) else (if d 4 then row29 else row28)) else (if d 3 then (if d 4 then row27 else row26) else (if d 4 then row25 else row24))) else (if d 2 then (if d 3 then (if d 4 then row23 else row22) else (if d 4 then row21 else row20)) else (if d 3 then (if d 4 then row19 else row18) else (if d 4 then row17 else row16)))) else (if d 1 then (if d 2 then (if d 3 then (if d 4 then row15 else row14) else (if d 4 then row13 else row12)) else (if d 3 then (if d 4 then row11 else row10) else (if d 4 then row9 else row8))) else (if d 2 then (if d 3 then (if d 4 then row7 else row6) else (if d 4 then row5 else row4)) else (if d 3 then (if d 4 then row3 else row2) else (if d 4 then row1 else row0)))))

lemma initial_ok (d : Signs) : fits d (initial d) = true := by
  have he : d = ![d 0,d 1,d 2,d 3,d 4] := by funext i;fin_cases i <;> rfl
  rw [he]
  cases d 0 <;> cases d 1 <;> cases d 2 <;> cases d 3 <;> cases d 4
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29
  · exact checked30
  · exact checked31
end Prism.Tensor.Pack
