module

public import Lemmata.PolyhedralPPAD.Complexity.WeakCircPC

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Uniform generation of the door circuit: the move codes are `Poly`

Parameters `n : α → ℕ` (unary) and `nb : α → List Bool` (binary `N = NB nb`), as in
`WeakCircPC`. The forward move compares with the constant `N - 1` (`eqKN1Fn`).

* `wirePFn`, `swapNFn`, `cycInvFn`; numberings `lEFFn`, `lQFFn`, `lPFFn` of `nbF`.
* `swpGRFn`, `bwdQRFn`, `bwdGRFn`, `topGRFn`, `fwdERFn`, `fwdQRFn`, `fwdPRFn`, `fwdGRFn`,
  **`RGRFn`**.
-/

namespace Lemmata.PolyhedralPPAD
namespace WeakCirc

open Superstring.BitCode Superstring.BitCode.Poly WeakBits Circ

variable {α : Type} [Coded α] {n : α → ℕ} {nb : α → List Bool} {k : α → ℕ}

@[fun_prop] theorem decideAndFn {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : Poly (fun a => decide (p a))) (hq : Poly (fun a => decide (q a))) :
    Poly (fun a => decide (p a ∧ q a)) := by
  simp only [Bool.decide_and]; fun_prop

theorem wirePFn {K c : α → ℕ} {g : α → ℕ → ℕ → ℕ} (hK : Poly K) (hc : Poly c)
    (hg : Poly (fun q : α × ℕ × ℕ => g q.1 q.2.1 q.2.2)) : Poly (fun a => wireP (K a) (c a) (g a)) := by
  unfold wireP
  have h : Poly (fun q : α × ℕ => g q.1 (q.2 / c q.1) (q.2 % c q.1)) :=
    hg.comp (show Poly (fun q : α × ℕ => (q.1, q.2 / c q.1, q.2 % c q.1)) by fun_prop)
  have := ofFnFn (K := fun a => K a * c a) (g := fun (a : α) (j : ℕ) => g a (j / c a) (j % c a)) h
    (by fun_prop)
  fun_prop

@[fun_prop] theorem swapNFn {x y z : α → ℕ} (hx : Poly x) (hy : Poly y) (hz : Poly z) :
    Poly (fun a => swapN (x a) (y a) (z a)) := by unfold swapN; fun_prop
@[fun_prop] theorem cycInvFn {x y : α → ℕ} (hx : Poly x) (hy : Poly y) :
    Poly (fun a => cycInv (x a) (y a)) := by unfold cycInv; fun_prop

local notation "BF" a => nbF (n a) (NB (nb a))

@[fun_prop] theorem lEFFn (hn : Poly n) : Poly (fun a => lE (n a) (BF a)) := by
  unfold lE; exact ofFnFn (K := fun a => Nat.size (n a)) (g := fun (_ : α) (t : ℕ) => t)
    (by fun_prop) (by fun_prop)
@[fun_prop] theorem lQFFn {i : α → ℕ} (hn : Poly n) (hb : Poly nb) (hi : Poly i) :
    Poly (fun a => lQ (NB (nb a)) (BF a) (i a)) := by
  unfold lQ; exact ofFnFn (K := fun a => Nat.size (NB (nb a)))
    (g := fun (a : α) (t : ℕ) => eQW (n a) (NB (nb a)) (i a) t) (by fun_prop) (by fun_prop)
@[fun_prop] theorem lPFFn {i : α → ℕ} (hn : Poly n) (hb : Poly nb) (hi : Poly i) :
    Poly (fun a => lP (n a) (BF a) (i a)) := by
  unfold lP; exact ofFnFn (K := fun a => Nat.size (n a))
    (g := fun (a : α) (t : ℕ) => ePW (n a) (NB (nb a)) (i a) t) (by fun_prop) (by fun_prop)

@[fun_prop] theorem swpGRFn (hn : Poly n) (hb : Poly nb) (hk : Poly k) :
    Poly (fun a => swpGR (n a) (NB (nb a)) (k a)) := by
  unfold swpGR
  have h1 := wirePFn (K := n) (c := fun a => Nat.size (NB (nb a)))
    (g := fun a => eQW (n a) (NB (nb a))) hn (by fun_prop) (by fun_prop)
  have h2 := wirePFn (K := n) (c := fun a => Nat.size (n a))
    (g := fun a i t => ePW (n a) (NB (nb a)) (swapN (k a - 1) (k a) i) t) hn (by fun_prop)
    (by fun_prop)
  fun_prop

@[fun_prop] theorem bwdQRFn {i : α → ℕ} (hn : Poly n) (hb : Poly nb) (hk : Poly k) (hi : Poly i) :
    Poly (fun a => bwdQR (n a) (NB (nb a)) (k a) (i a)) := by
  unfold bwdQR; fun_prop

@[fun_prop] theorem bwdGRFn (hn : Poly n) (hb : Poly nb) (hk : Poly k) :
    Poly (fun a => bwdGR (n a) (NB (nb a)) (k a)) := by
  unfold bwdGR
  have h1 := ofFnFn (K := n) (g := fun (a : α) (i : ℕ) => bwdQR (n a) (NB (nb a)) (k a) i)
    (by fun_prop) hn
  have h2 := wirePFn (K := n) (c := fun a => Nat.size (n a))
    (g := fun a i t => ePW (n a) (NB (nb a)) (cycInv (k a - 1) i) t) hn (by fun_prop)
    (by fun_prop)
  fun_prop

@[fun_prop] theorem topGRFn (hn : Poly n) (hb : Poly nb) :
    Poly (fun a => topGR (n a) (NB (nb a))) := by
  unfold topGR
  have he : Poly (fun q : α × ℕ => eqK (width (n q.1) (NB (nb q.1))) (Nat.size (NB (nb q.1)))
      (lQ (NB (nb q.1)) (BF q.1) q.2) (NB (nb q.1) - 1)) :=
    eqKN1Fn (by fun_prop) (by fun_prop) (by fun_prop)
  have hg : Poly (fun q : α × ℕ => andBR (eqK (width (n q.1) (NB (nb q.1))) (Nat.size (n q.1))
      (lP (n q.1) (BF q.1) 0) q.2) (eqK (width (n q.1) (NB (nb q.1))) (Nat.size (NB (nb q.1)))
      (lQ (NB (nb q.1)) (BF q.1) q.2) (NB (nb q.1) - 1))) := by fun_prop
  exact anyVRFn (x := n) (g := fun (a : α) (i : ℕ) => andBR (eqK (width (n a) (NB (nb a)))
    (Nat.size (n a)) (lP (n a) (BF a) 0) i) (eqK (width (n a) (NB (nb a))) (Nat.size (NB (nb a)))
    (lQ (NB (nb a)) (BF a) i) (NB (nb a) - 1))) hg hn

@[fun_prop] theorem fwdERFn (hn : Poly n) (hb : Poly nb) :
    Poly (fun a => fwdER (n a) (NB (nb a))) := by unfold fwdER; fun_prop
@[fun_prop] theorem fwdQRFn {i : α → ℕ} (hn : Poly n) (hb : Poly nb) (hi : Poly i) :
    Poly (fun a => fwdQR (n a) (NB (nb a)) (i a)) := by unfold fwdQR; fun_prop
@[fun_prop] theorem fwdPRFn {p : α → ℕ} (hn : Poly n) (hb : Poly nb) (hp : Poly p) :
    Poly (fun a => fwdPR (n a) (NB (nb a)) (p a)) := by unfold fwdPR; fun_prop

@[fun_prop] theorem fwdGRFn (hn : Poly n) (hb : Poly nb) :
    Poly (fun a => fwdGR (n a) (NB (nb a))) := by
  unfold fwdGR
  have h1 := ofFnFn (K := n) (g := fun (a : α) (i : ℕ) => fwdQR (n a) (NB (nb a)) i)
    (by fun_prop) hn
  have h2 := ofFnFn (K := n) (g := fun (a : α) (p : ℕ) => fwdPR (n a) (NB (nb a)) p)
    (by fun_prop) hn
  fun_prop

/-- **The result code of candidate `k` is `Poly`.** -/
@[fun_prop] theorem RGRFn (hn : Poly n) (hb : Poly nb) (hk : Poly k) :
    Poly (fun a => RGR (n a) (NB (nb a)) (k a)) := by
  unfold RGR
  have h1 : Poly (fun a => decide (k a = 0 ∧ 0 < n a)) := by fun_prop
  have h2 : Poly (fun a => decide (0 < k a ∧ k a < n a)) := by fun_prop
  have h3 : Poly (fun a => decide (0 < k a ∧ k a ≤ n a)) := by fun_prop
  refine poly_iteD h1 (by fun_prop) (poly_iteD h2 ?_ (poly_iteD h3 (by fun_prop) (by fun_prop)))
  have hA : Poly (fun a => gtK (width (n a) (NB (nb a))) (Nat.size (n a)) (lE (n a) (BF a)) (k a)) := by
    fun_prop
  have hS : Poly (fun a => swpGR (n a) (NB (nb a)) (k a)) := swpGRFn hn hb hk
  have hB : Poly (fun a => bwdGR (n a) (NB (nb a)) (k a)) := bwdGRFn hn hb hk
  have l1 : Poly (fun a => (gtK (width (n a) (NB (nb a))) (Nat.size (n a)) (lE (n a) (BF a))
    (k a)).2.length) := Poly.length.comp (snd.comp hA)
  have l2 : Poly (fun a => (swpGR (n a) (NB (nb a)) (k a)).2.length) := Poly.length.comp (snd.comp hS)
  exact seqRFn (parRFn hA (parRFn hS hB)) (muxWRFn (widthFn hn hb) l1 l2)

end WeakCirc
end Lemmata.PolyhedralPPAD
