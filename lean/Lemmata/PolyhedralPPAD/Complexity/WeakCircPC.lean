module

public import Lemmata.PolyhedralPPAD.Complexity.WeakCircPB

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Uniform generation of the door circuit: colour and candidate stages are `Poly`

Parameters `n : α → ℕ` (unary) and `nb : α → List Bool` (binary `N`, read as `NB nb`, any list).
Every `N`-dependence goes through `Nat.size (NB nb)` (`sizeNBFn`, the length of `normB nb`) or
the constants `N`, `N - 1` (`ltKNFn`, `eqKNFn`, `eqKN1Fn`: bits `normB nb`, `decB (normB nb)`).
Unary constants: `decide (v < 2 ^ w) = decide (Nat.size v ≤ w)` (`decide_lt_two_pow`).

* Numbers: `sizeNBFn`, `widthFn`, `eQWFn`, `ePWFn`, `M1Fn`.
* Colour stage: `tGRFn`, `vertWRFn`, `colWRFn`, **`colStageRFn`**.
* Candidates: `EWRFn … sgnBRFn`, **`candGRFn`**, **`accGRFn`**, **`candStageRFn`**.
-/

namespace Lemmata.PolyhedralPPAD
namespace WeakCirc

open Superstring.BitCode Superstring.BitCode.Poly WeakBits Circ

variable {α : Type} [Coded α] {n : α → ℕ} {nb : α → List Bool}

lemma decide_lt_two_pow (v w : ℕ) : decide (v < 2 ^ w) = decide (Nat.size v ≤ w) := by
  simp [Nat.size_le]

/-! ### Numbers -/

@[fun_prop] theorem sizeNBFn (hb : Poly nb) : Poly (fun a => Nat.size (NB (nb a))) := by
  simp only [size_NB]; fun_prop

@[fun_prop] theorem widthFn (hn : Poly n) (hb : Poly nb) : Poly (fun a => width (n a) (NB (nb a))) := by
  unfold width; fun_prop

@[fun_prop] theorem eQWFn {i t : α → ℕ} (hn : Poly n) (hb : Poly nb) (hi : Poly i) (ht : Poly t) :
    Poly (fun a => eQW (n a) (NB (nb a)) (i a) (t a)) := by
  unfold eQW; fun_prop

@[fun_prop] theorem ePWFn {i t : α → ℕ} (hn : Poly n) (hb : Poly nb) (hi : Poly i) (ht : Poly t) :
    Poly (fun a => ePW (n a) (NB (nb a)) (i a) (t a)) := by
  unfold ePW; fun_prop

@[fun_prop] theorem M1Fn (hn : Poly n) (hb : Poly nb) : Poly (fun a => M1 (n a) (NB (nb a))) := by
  unfold M1; fun_prop

/-! ### Constant comparators -/

section K
variable {M w v : α → ℕ} {la : α → List ℕ}

@[fun_prop] theorem ltKFn (hM : Poly M) (hw : Poly w) (hl : Poly la) (hv : Poly v) :
    Poly (fun a => ltK (M a) (w a) (la a) (v a)) := by
  unfold ltK; simp only [decide_lt_two_pow]; fun_prop
@[fun_prop] theorem eqKFn (hM : Poly M) (hw : Poly w) (hl : Poly la) (hv : Poly v) :
    Poly (fun a => eqK (M a) (w a) (la a) (v a)) := by
  unfold eqK; simp only [decide_lt_two_pow]; fun_prop
@[fun_prop] theorem gtKFn (hM : Poly M) (hw : Poly w) (hl : Poly la) (hv : Poly v) :
    Poly (fun a => gtK (M a) (w a) (la a) (v a)) := by
  unfold gtK; simp only [decide_lt_two_pow]; fun_prop

theorem ltKNFn (hM : Poly M) (hl : Poly la) (hb : Poly nb) :
    Poly (fun a => ltK (M a) (Nat.size (NB (nb a))) (la a) (NB (nb a))) := by
  unfold ltK; simp only [bitsL_NB, lt_NB]; fun_prop
theorem eqKNFn (hM : Poly M) (hl : Poly la) (hb : Poly nb) :
    Poly (fun a => eqK (M a) (Nat.size (NB (nb a))) (la a) (NB (nb a))) := by
  unfold eqK; simp only [bitsL_NB, lt_NB]; fun_prop
theorem eqKN1Fn (hM : Poly M) (hl : Poly la) (hb : Poly nb) :
    Poly (fun a => eqK (M a) (Nat.size (NB (nb a))) (la a) (NB (nb a) - 1)) := by
  unfold eqK; simp only [bitsL_NB_sub_one, lt_NB_sub_one]; fun_prop

end K

/-! ### The colour stage -/

section Col
variable {M j i : α → ℕ}

@[fun_prop] theorem tGRFn (hn : Poly n) (hb : Poly nb) (hM : Poly M) (hj : Poly j) (hi : Poly i) :
    Poly (fun a => tGR (n a) (M a) (j a) (i a) (ePW (n a) (NB (nb a)))) := by
  unfold tGR
  have hl := ofFnFn (K := fun q : α × ℕ => Nat.size (n q.1))
    (g := fun (q : α × ℕ) (t : ℕ) => ePW (n q.1) (NB (nb q.1)) q.2 t) (by fun_prop) (by fun_prop)
  have hg : Poly (fun q : α × ℕ => if q.2 < j q.1 then eqCGR (M q.1) (Nat.size (n q.1))
      (List.ofFn fun t : Fin (Nat.size (n q.1)) => ePW (n q.1) (NB (nb q.1)) q.2 t.val)
      (bitsL (Nat.size (n q.1)) (i q.1)) true else constR false) := by fun_prop
  have hf := famRFn (K := n) (g := fun (a : α) (p : ℕ) => if p < j a then
      eqCGR (M a) (Nat.size (n a))
      (List.ofFn fun t : Fin (Nat.size (n a)) => ePW (n a) (NB (nb a)) p t.val)
      (bitsL (Nat.size (n a)) (i a)) true else constR false) hg hn
  exact seqRFn hf (by fun_prop)

@[fun_prop] theorem vertWRFn (hn : Poly n) (hb : Poly nb) (hM : Poly M) (hj : Poly j) (hi : Poly i) :
    Poly (fun a => vertWR (n a) (NB (nb a)) (M a) (j a) (i a) (eQW (n a) (NB (nb a)))
      (ePW (n a) (NB (nb a)))) := by
  unfold vertWR
  have hl : Poly (fun a => List.ofFn fun t : Fin (Nat.size (NB (nb a))) =>
      eQW (n a) (NB (nb a)) (i a) t.val) :=
    ofFnFn (K := fun a => Nat.size (NB (nb a))) (g := fun a t => eQW (n a) (NB (nb a)) (i a) t)
      (by fun_prop) (by fun_prop)
  fun_prop

@[fun_prop] theorem colWRFn {Rc : α → RC} (hn : Poly n) (hb : Poly nb) (hM : Poly M) (hj : Poly j)
    (hR : Poly Rc) :
    Poly (fun a => colWR (n a) (NB (nb a)) (M a) (j a) (eQW (n a) (NB (nb a)))
      (ePW (n a) (NB (nb a))) (Rc a)) := by
  unfold colWR
  have hl := ofFnFn (K := n) (g := fun a i => vertWR (n a) (NB (nb a)) (M a) (j a) i (eQW (n a) (NB (nb a)))
      (ePW (n a) (NB (nb a)))) (by fun_prop) hn
  fun_prop

/-- **The colour stage is `Poly`.** -/
@[fun_prop] theorem colStageRFn {Rc : α → RC} (hn : Poly n) (hb : Poly nb) (hR : Poly Rc) :
    Poly (fun a => colStageR (n a) (NB (nb a)) (Rc a)) := by
  unfold colStageR
  have hl := ofFnFn (K := fun a => n a + 1) (g := fun a j => trimN (Nat.size (n a) + 1) (colWR (n a) (NB (nb a))
      (width (n a) (NB (nb a))) j (eQW (n a) (NB (nb a))) (ePW (n a) (NB (nb a))) (Rc a)))
      (by fun_prop) (show Poly (fun a => n a + 1) by fun_prop)
  fun_prop

end Col

/-! ### Candidates -/

section Cand
variable {k j : α → ℕ}

local notation "B1" a => nbW1 (n a) (NB (nb a))

@[fun_prop] theorem nbW1MFn (hn : Poly n) (hb : Poly nb) : Poly (fun a => (B1 a).M) := M1Fn hn hb

@[fun_prop] theorem lEW1Fn (hn : Poly n) : Poly (fun a => lE (n a) (B1 a)) := by
  unfold lE; exact ofFnFn (K := fun a => Nat.size (n a)) (g := fun a t => t) (by fun_prop) (by fun_prop)
@[fun_prop] theorem lQW1Fn {i : α → ℕ} (hn : Poly n) (hb : Poly nb) (hi : Poly i) :
    Poly (fun a => lQ (NB (nb a)) (B1 a) (i a)) := by
  unfold lQ; exact ofFnFn (K := fun a => Nat.size (NB (nb a))) (g := fun a t => eQW (n a) (NB (nb a)) (i a) t) (by fun_prop) (by fun_prop)
@[fun_prop] theorem lPW1Fn {i : α → ℕ} (hn : Poly n) (hb : Poly nb) (hi : Poly i) :
    Poly (fun a => lP (n a) (B1 a) (i a)) := by
  unfold lP; exact ofFnFn (K := fun a => Nat.size (n a)) (g := fun a t => ePW (n a) (NB (nb a)) (i a) t) (by fun_prop) (by fun_prop)
@[fun_prop] theorem lCW1Fn (hn : Poly n) (hb : Poly nb) (hj : Poly j) :
    Poly (fun a => lC (n a) (B1 a) (j a)) := by
  unfold lC
  exact ofFnFn (K := fun a => Nat.size (n a) + 1) (g := fun a t => width (n a) (NB (nb a)) + (j a * (Nat.size (n a) + 1) + t))
    (by fun_prop) (by fun_prop)

@[fun_prop] theorem EWRFn (hn : Poly n) (hb : Poly nb) : Poly (fun a => EWR (n a) (B1 a)) := by
  unfold EWR
  exact famRFn (K := fun a => Nat.size (n a) + 1) (g := fun a t => if t < Nat.size (n a) then wireR [t] else constR false)
    (by fun_prop) (by fun_prop)

@[fun_prop] theorem leKRFn (hn : Poly n) (hb : Poly nb) (hk : Poly k) :
    Poly (fun a => leKR (n a) (B1 a) (k a)) := by unfold leKR; fun_prop
@[fun_prop] theorem dWRFn (hn : Poly n) (hb : Poly nb) (hk : Poly k) :
    Poly (fun a => dWR (n a) (B1 a) (k a)) := by unfold dWR; fun_prop
@[fun_prop] theorem jleRFn (hn : Poly n) (hb : Poly nb) (hk : Poly k) (hj : Poly j) :
    Poly (fun a => jleR (n a) (B1 a) (k a) (j a)) := by unfold jleR; fun_prop
@[fun_prop] theorem labWRFn (hn : Poly n) (hb : Poly nb) (hk : Poly k) (hj : Poly j) :
    Poly (fun a => labWR (n a) (B1 a) (k a) (j a)) := by unfold labWR; fun_prop

@[fun_prop] theorem injGRFn (hn : Poly n) (hb : Poly nb) (hk : Poly k) :
    Poly (fun a => injGR (n a) (B1 a) (k a)) := by
  unfold injGR
  refine allVRFn (x := fun a => n a + 1) (g := fun a j => allVR (n a + 1) fun j' : Fin (n a + 1) => if j < j'.val then
    notBR (eqWR (Nat.size (n a) + 1) (labWR (n a) (B1 a) (k a) j)
      (labWR (n a) (B1 a) (k a) j'.val)) else constR true) ?_ (by fun_prop)
  exact allVRFn (x := fun q : α × ℕ => n q.1 + 1) (g := fun q j' => if q.2 < j' then
    notBR (eqWR (Nat.size (n q.1) + 1) (labWR (n q.1) (B1 q.1) (k q.1) q.2)
      (labWR (n q.1) (B1 q.1) (k q.1) j')) else constR true) (by fun_prop) (by fun_prop)

@[fun_prop] theorem labParRFn (hn : Poly n) (hb : Poly nb) (hk : Poly k) :
    Poly (fun a => labParR (n a) (B1 a) (k a)) := by
  unfold labParR
  exact parVRFn (x := fun a => (n a + 1) * (n a + 1)) (g := fun a t => if t % (n a + 1) < t / (n a + 1) then
    notBR (ltWR (Nat.size (n a) + 1) (labWR (n a) (B1 a) (k a) (t % (n a + 1)))
      (labWR (n a) (B1 a) (k a) (t / (n a + 1)))) else constR false) (by fun_prop) (by fun_prop)

@[fun_prop] theorem piParRFn (hn : Poly n) (hb : Poly nb) : Poly (fun a => piParR (n a) (B1 a)) := by
  unfold piParR
  exact parVRFn (x := fun a => n a * n a) (g := fun a t => if t % n a < t / n a then
    notBR (ltR (Nat.size (n a)) (lP (n a) (B1 a) (t % n a)) (lP (n a) (B1 a) (t / n a)))
    else constR false) (by fun_prop) (by fun_prop)

@[fun_prop] theorem oddERFn (hn : Poly n) (hb : Poly nb) : Poly (fun a => oddER (n a) (B1 a)) := by
  unfold oddER; fun_prop
@[fun_prop] theorem dOddRFn (hn : Poly n) (hb : Poly nb) (hk : Poly k) :
    Poly (fun a => dOddR (n a) (B1 a) (k a)) := by
  unfold dOddR; simp only [Nat.odd_iff]; fun_prop
@[fun_prop] theorem inRGRFn (hn : Poly n) (hb : Poly nb) (hk : Poly k) :
    Poly (fun a => inRGR (n a) (B1 a) (k a)) := by unfold inRGR; fun_prop
@[fun_prop] theorem dOKRFn (hn : Poly n) (hb : Poly nb) (hk : Poly k) :
    Poly (fun a => dOKR (n a) (B1 a) (k a)) := by
  unfold dOKR; simp only [Bool.decide_and]; fun_prop
@[fun_prop] theorem sgnBRFn {sb : α → Bool} (hn : Poly n) (hb : Poly nb) (hs : Poly sb)
    (hk : Poly k) : Poly (fun a => sgnBR (n a) (B1 a) (sb a) (k a)) := by unfold sgnBR; fun_prop

/-- **The candidate bit is `Poly`.** -/
@[fun_prop] theorem candGRFn {sb : α → Bool} (hn : Poly n) (hb : Poly nb) (hs : Poly sb)
    (hk : Poly k) : Poly (fun a => candGR (n a) (B1 a) (sb a) (k a)) := by
  unfold candGR; fun_prop

@[fun_prop] theorem pairRFn {i : α → ℕ} (hn : Poly n) (hb : Poly nb) (hi : Poly i) (hj : Poly j) :
    Poly (fun a => pairR (n a) (B1 a) (i a) (j a)) := by unfold pairR; fun_prop

/-- **The acceptance code is `Poly`.** -/
@[fun_prop] theorem accGRFn (hn : Poly n) (hb : Poly nb) :
    Poly (fun a => accGR (n a) (NB (nb a)) (B1 a)) := by
  unfold accGR
  have g1 : Poly (fun q : α × ℕ => ltK (B1 q.1).M (Nat.size (n q.1)) (lP (n q.1) (B1 q.1) q.2)
      (n q.1)) := by fun_prop
  have h1 := allVRFn (x := n) (g := fun (a : α) (i : ℕ) => ltK (B1 a).M (Nat.size (n a))
    (lP (n a) (B1 a) i) (n a)) g1 hn
  have g2 : Poly (fun q : (α × ℕ) × ℕ => pairR (n q.1.1) (B1 q.1.1) q.1.2 q.2) := by fun_prop
  have g2' := allVRFn (x := fun q : α × ℕ => n q.1)
    (g := fun (q : α × ℕ) (j : ℕ) => pairR (n q.1) (B1 q.1) q.2 j) g2 (by fun_prop)
  have h2 := allVRFn (x := n) (g := fun (a : α) (i : ℕ) => allVR (n a) fun j : Fin (n a) =>
    pairR (n a) (B1 a) i j.val) g2' hn
  have hlt : Poly (fun q : α × ℕ => ltK (B1 q.1).M (Nat.size (NB (nb q.1)))
      (lQ (NB (nb q.1)) (B1 q.1) q.2) (NB (nb q.1))) :=
    ltKNFn (by fun_prop) (by fun_prop) (by fun_prop)
  have heq : Poly (fun q : α × ℕ => eqK (B1 q.1).M (Nat.size (NB (nb q.1)))
      (lQ (NB (nb q.1)) (B1 q.1) q.2) (NB (nb q.1))) :=
    eqKNFn (by fun_prop) (by fun_prop) (by fun_prop)
  have g3 : Poly (fun q : α × ℕ => andBR
      (orBR (notBR (gtK (B1 q.1).M (Nat.size (n q.1)) (lE (n q.1) (B1 q.1)) q.2))
        (ltK (B1 q.1).M (Nat.size (NB (nb q.1))) (lQ (NB (nb q.1)) (B1 q.1) q.2) (NB (nb q.1))))
      (orBR (gtK (B1 q.1).M (Nat.size (n q.1)) (lE (n q.1) (B1 q.1)) q.2)
        (andBR (eqK (B1 q.1).M (Nat.size (NB (nb q.1))) (lQ (NB (nb q.1)) (B1 q.1) q.2)
          (NB (nb q.1))) (eqK (B1 q.1).M (Nat.size (n q.1)) (lP (n q.1) (B1 q.1) q.2) q.2)))) := by
    fun_prop
  have h3 := allVRFn (x := n) (g := fun (a : α) (i : ℕ) => andBR
      (orBR (notBR (gtK (B1 a).M (Nat.size (n a)) (lE (n a) (B1 a)) i))
        (ltK (B1 a).M (Nat.size (NB (nb a))) (lQ (NB (nb a)) (B1 a) i) (NB (nb a))))
      (orBR (gtK (B1 a).M (Nat.size (n a)) (lE (n a) (B1 a)) i)
        (andBR (eqK (B1 a).M (Nat.size (NB (nb a))) (lQ (NB (nb a)) (B1 a) i) (NB (nb a)))
          (eqK (B1 a).M (Nat.size (n a)) (lP (n a) (B1 a) i) i)))) g3 hn
  have h4 : Poly (fun a => notBR (gtK (B1 a).M (Nat.size (n a)) (lE (n a) (B1 a)) (n a))) := by
    fun_prop
  exact andBRFn (andBRFn (andBRFn h1 h2) h4) h3

/-- **The candidate stage is `Poly`.** -/
@[fun_prop] theorem candStageRFn {sb : α → Bool} (hn : Poly n) (hb : Poly nb) (hs : Poly sb) :
    Poly (fun a => candStageR (n a) (NB (nb a)) (sb a)) := by
  unfold candStageR
  have hl := ofFnFn (K := fun a => n a + 2) (g := fun a k => trim1 (candGR (n a) (B1 a) (sb a) k)) (by fun_prop)
    (show Poly (fun a => n a + 2) by fun_prop)
  fun_prop

end Cand

end WeakCirc
end Lemmata.PolyhedralPPAD
