module

public import Lemmata.TspBounds.TspKit.Warp.Seed00
public import Lemmata.TspBounds.TspKit.Warp.Seed01
public import Lemmata.TspBounds.TspKit.Warp.Seed02
public import Lemmata.TspBounds.TspKit.Warp.Seed03
public import Lemmata.TspBounds.TspKit.Warp.Seed04
public import Lemmata.TspBounds.TspKit.Warp.Seed05
public import Lemmata.TspBounds.TspKit.Warp.Seed06
public import Lemmata.TspBounds.TspKit.Warp.Seed07

@[expose] public section

namespace Lemmata.TspBounds

/-! Produced by Envelope/seedgen.py. -/
namespace Prism.Warp.Basis
open Tensor
set_option maxHeartbeats 120000000
set_option maxRecDepth 8192
def cache (d : Signs) : ℕ :=
  (if d 0 then (if d 1 then (if d 2 then (if d 3 then (if d 4 then bits31 else bits30) else (if d 4 then bits29 else bits28)) else (if d 3 then (if d 4 then bits27 else bits26) else (if d 4 then bits25 else bits24))) else (if d 2 then (if d 3 then (if d 4 then bits23 else bits22) else (if d 4 then bits21 else bits20)) else (if d 3 then (if d 4 then bits19 else bits18) else (if d 4 then bits17 else bits16)))) else (if d 1 then (if d 2 then (if d 3 then (if d 4 then bits15 else bits14) else (if d 4 then bits13 else bits12)) else (if d 3 then (if d 4 then bits11 else bits10) else (if d 4 then bits9 else bits8))) else (if d 2 then (if d 3 then (if d 4 then bits7 else bits6) else (if d 4 then bits5 else bits4)) else (if d 3 then (if d 4 then bits3 else bits2) else (if d 4 then bits1 else bits0)))))
lemma seed_cache (d : Signs) : seed d = cache d := by
  have he : d = ![d 0,d 1,d 2,d 3,d 4] := by funext i;fin_cases i <;> rfl
  rw [he]
  cases d 0 <;> cases d 1 <;> cases d 2 <;> cases d 3 <;> cases d 4
  · exact bits_eq0
  · exact bits_eq1
  · exact bits_eq2
  · exact bits_eq3
  · exact bits_eq4
  · exact bits_eq5
  · exact bits_eq6
  · exact bits_eq7
  · exact bits_eq8
  · exact bits_eq9
  · exact bits_eq10
  · exact bits_eq11
  · exact bits_eq12
  · exact bits_eq13
  · exact bits_eq14
  · exact bits_eq15
  · exact bits_eq16
  · exact bits_eq17
  · exact bits_eq18
  · exact bits_eq19
  · exact bits_eq20
  · exact bits_eq21
  · exact bits_eq22
  · exact bits_eq23
  · exact bits_eq24
  · exact bits_eq25
  · exact bits_eq26
  · exact bits_eq27
  · exact bits_eq28
  · exact bits_eq29
  · exact bits_eq30
  · exact bits_eq31
end Prism.Warp.Basis
