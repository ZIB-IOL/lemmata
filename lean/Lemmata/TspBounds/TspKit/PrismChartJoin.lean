module

public import Lemmata.TspBounds.TspKit.PrismChartTree

@[expose] public section

namespace Lemmata.TspBounds

/-! Explicit equality checks at negative signed centres. -/
namespace Prism.Chart
deriving instance DecidableEq for Rect

theorem joinAt (r : Rect) (d : Bool) (h : r.can d = true) {a b : Rect}
    (l : Verified a) (s : Verified b)
    (ha : r.child d false = a) (hb : r.child d true = b) : Verified r := by
  apply Verified.join r d h
  · rw [ha];exact l
  rw [hb];exact s

end Prism.Chart
