module

public import Lemmata.TspBounds.TspKit.Ten.Moment
public import Lemmata.TspBounds.TspKit.PrismAlignment
public import Lemmata.TspBounds.TspKit.BernsteinDegree

@[expose] public section

namespace Lemmata.TspBounds

/-! A conditional estimate on the degree (4,1) remainder controls the
original degree (6,3) mean. Positions are deleted with multiplicity. -/
noncomputable section
namespace Prism.Tensor.Pack.Ten
open TspKit Bernstein Conditional Finset
open scoped BigOperators
set_option maxHeartbeats 1800000
abbrev Z := A × C
abbrev LawZ := Law Z
abbrev X := Fin 330
abbrev Y := Fin 5
abbrev Kernel := X → Y → Z → Z → ℝ

def raised (F : Kernel) : Field 1716 35 :=
  raiseT xe6 fun a => raiseT xe5 fun b =>
    raiseC ye3 fun u => raiseC ye2 fun v => fun i j => F i j (a,u) (b,v)

lemma markLeft {k n l d m B k' D : ℕ} [NeZero k] [NeZero n] [NeZero l]
    {L : Bernstein.Level k n B} {U : Bernstein.Level k l B} {e : Edge k n l d}
    (h : e.Good L U) (R : Bernstein.Level k' m D) (p q) (f : Fin k → Field n m) :
    Bernstein.mean U R p q (raiseT e f) = d * p.integrate (fun i => Bernstein.mean L R p q (f i)) :=
  markT h R p q f
lemma markRight {k n l d m B k' D : ℕ} [NeZero k'] [NeZero m] [NeZero l]
    {R : Bernstein.Level k' m D} {V : Bernstein.Level k' l D} {e : Edge k' m l d}
    (h : e.Good R V) (L : Bernstein.Level k n B) (p q) (f : Fin k' → Field n m) :
    Bernstein.mean L V p q (raiseC e f) = d * q.integrate (fun i => Bernstein.mean L R p q (f i)) :=
  markC h L p q f

theorem marked (k : LawZ) (F : Kernel) :
    Bernstein.mean x6 y3 k.left k.right (raised F) =
      180 * Bernstein.mean x4 y1 k.left k.right (fun i j => four k (F i j)) := by
  simp only [raised,markLeft xe6_ok,markLeft xe5_ok,markRight ye3_ok,markRight ye2_ok,
    four,mean_integral,Law.integrate_mul]
  push_cast
  ring

theorem bound {W} (h : Aligned W) (k : LawZ) (F : Kernel) (b : ℝ)
    (hc : ∀ i j, four k (F i j) ≤ b) :
    Bernstein.mean x6 y3 k.left k.right (raised F) ≤ 180 * b := by
  have hn := ((((h.normal k.left k.right).lowerT xe6_ok).lowerT xe5_ok).lowerC ye3_ok).lowerC ye2_ok
  rw [marked]
  exact mul_le_mul_of_nonneg_left ((Bernstein.mean_le x4 y1 k.left k.right hc).trans_eq
    (hn.const b)) (by norm_num)

end Prism.Tensor.Pack.Ten
