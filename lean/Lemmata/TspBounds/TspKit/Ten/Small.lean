module

public import Lemmata.TspBounds.TspKit.Ten.Data

@[expose] public section

namespace Lemmata.TspBounds

/-! Only 13-by-13 Gram entries per state. The rectangular cross terms
are restored by bilinearity in the proof. -/
namespace Prism.Tensor.Pack.Ten
open TspKit.FiniteCheck
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def sumZ : ℕ → (ℕ → ℤ) → ℤ
  | 0,_ => 0
  | n+1,f => sumZ n f + f n
def value (c i j : ℕ) (g : ℤ) :=
  288230376151711744 + g + sumZ 5 (fun r => posAt i r * posAt j r)
    - sumZ 6 (fun r => negAt c i r * negAt c j r)
def tileTest (c i j : ℕ) (g : ℤ) :=
  decide ((block c i j : ℤ) = value c i j g)
def checkTiles (c : ℕ) :=
  (every 8 fun a =>
    (every 8 fun b => tileTest c a b (affAt c a)) &&
    (every 5 fun v => tileTest c a (nextC v) 0)) &&
  (every 5 fun u =>
    (every 8 fun b => tileTest c (nextC u) b 0) &&
    (every 5 fun v => tileTest c (nextC u) (nextC v) (affAt c (nextC u))))
def slopeValue (d c a u : ℕ) :=
  affAt c a + affAt c (nextC u) +
    sumZ 5 (fun r => let p := posAt a r + posAt (nextC u) r; p*p) +
    sumZ 6 (fun r => let t := tipAt d c r
                     t*t + (-2*t)*(negAt c a r + negAt c (nextC u) r))
def billTest (d c a u : ℕ) :=
  decide (slopeValue d c a u ≤ 262144 * billAt d a u)

lemma left_ok : every 330 (fun x => Nat.beq (add 5 (lx x)) 268435456) = true := by decide +kernel
lemma right_ok : every 5 (fun y => Nat.beq (add 2 (ry y)) 268435456) = true := by decide +kernel
lemma entries_ok : every 5 (fun k => every 2 (fun l => checkTiles (fuse 2 k l))) = true := by
  decide +kernel
lemma prices_ok : every 4 (fun d => every 5 fun k => every 2 fun l =>
    every 8 fun a => every 5 (billTest d (fuse 2 k l) a)) = true := by decide +kernel

end Prism.Tensor.Pack.Ten
