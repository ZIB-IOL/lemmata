module

public import Lemmata.TspBounds.TspKit.PrismMenuTree

@[expose] public section

namespace Lemmata.TspBounds

/-! Local choice of the splitting direction in a certificate of coverage. -/
namespace Prism.Chart.Divide
open Scalar (Label)
variable {f : Input → Bool}

inductive Plan where
  | leaf
  | branch (horizontal : Bool) (a b : Plan)

def inspect (test : Input → Bool) (r : Rect) : Plan → Bool
  | .leaf => test r.input
  | .branch d l s => r.can d && inspect test (r.child d false) l &&
      inspect test (r.child d true) s

theorem coverPlan (r : Rect) (a : Plan) (ok : inspect f r a = true) : Complete f r := by
  induction a generalizing r with
  | leaf => exact fun _ h => ⟨r,h,ok⟩
  | branch d l s hl hs =>
    simp only [inspect,Bool.and_eq_true] at ok
    exact split_complete ok.1.1 (hl _ ok.1.2) (hs _ ok.2)

theorem joinPlan (r : Rect) (d : Bool) (h : r.can d = true) {a b : Rect}
    (l : Complete f a) (s : Complete f b)
    (ha : r.child d false = a) (hb : r.child d true = b) : Complete f r := by
  apply split_complete h
  · rw [ha];exact l
  rw [hb];exact s

end Prism.Chart.Divide
