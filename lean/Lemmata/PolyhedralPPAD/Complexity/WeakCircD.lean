module

public import Lemmata.PolyhedralPPAD.Complexity.WeakCircC

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The door-graph circuit, part D: the candidate gadgets

On any wire type with field wires `F` and colour words `Cw j` (`|n| + 1` bits, `j ≤ n`):

* canonical words `Gad ι (Fin w) (fun x => toBits w (v x))`: `inV`, `iteV`, `ltV`, `eqV`;
* `EW` (the dimension, zero-extended), `leK` (`k ≤ e`), `dW` (`d = dOf`), `jle`, `labW` (labels),
  `injG`, `labPar`, `piPar`, `dOdd`, `inRG` (`k < e + 2`), `dOK` (`1 ≤ d ≤ n`), `sgnB`;
* `candG s k`, with **`candG_spec`**: on the bits of a valid node with correct colours below
  `e`, the candidate bit is `decide (k < e + 2) && isLinkS col s x k`.
-/

namespace Lemmata.PolyhedralPPAD
namespace Circ

open WeakBits

variable {ι : Type} {w : ℕ}

lemma ofBits_toBits_mod (w v : ℕ) : ofBits (toBits w v) = v % 2 ^ w := by simp [ofBits, toBits]

/-- An input word, canonically. -/
def inV (a : Fin w → ι) : Gad ι (Fin w) (fun x => toBits w (ofBits fun t => x (a t))) :=
  (wire a).cast (by funext x t; rw [toBits_ofBits])

/-- Multiplexer of canonical words. -/
def iteV {fs : (ι → Bool) → Unit → Bool} {va vb : (ι → Bool) → ℕ} (S : Gad ι Unit fs)
    (A : Gad ι (Fin w) (fun x => toBits w (va x))) (B : Gad ι (Fin w) (fun x => toBits w (vb x))) :
    Gad ι (Fin w) (fun x => toBits w (if fs x () then va x else vb x)) :=
  (iteW S A B).cast (by funext x t; cases fs x () <;> rfl)

def ltV {va vb : (ι → Bool) → ℕ} (A : Gad ι (Fin w) (fun x => toBits w (va x)))
    (B : Gad ι (Fin w) (fun x => toBits w (vb x))) :
    Gad ι Unit (fun x _ => decide (va x % 2 ^ w < vb x % 2 ^ w)) :=
  (ltW A B).cast (by funext x _; simp only [ofBits_toBits_mod])

def eqV {va vb : (ι → Bool) → ℕ} (A : Gad ι (Fin w) (fun x => toBits w (va x)))
    (B : Gad ι (Fin w) (fun x => toBits w (vb x))) :
    Gad ι Unit (fun x _ => decide (va x % 2 ^ w = vb x % 2 ^ w)) :=
  (eqW A B).cast (by funext x _; simp only [ofBits_toBits_mod])

lemma odd_ofBits {w : ℕ} (f : Fin w → Bool) (h : 0 < w) : Odd (ofBits f) ↔ f ⟨0, h⟩ = true := by
  obtain ⟨w, rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  rw [Nat.odd_iff, ofBits_mod_two]
  show (f 0).toNat = 1 ↔ f 0 = true
  cases f 0 <;> simp

end Circ

namespace WeakCirc

open WeakEOL WeakBits Circ Function Finset

variable {n N : ℕ} {col : (Fin n → ℕ) → ℕ}
variable {ι : Type} (F : FI n N → ι) (Cw : Fin (n + 1) → Fin (Nat.size n + 1) → ι)

/-! ### Values on the wires -/

def eX (x : ι → Bool) : ℕ := ofBits (fun t => x (F (iE t)))
def pX (x : ι → Bool) (i : Fin n) : ℕ := ofBits (fun t => x (F (iP i t)))
def cX (x : ι → Bool) (j : Fin (n + 1)) : ℕ := ofBits (fun t => x (Cw j t))
def dX (x : ι → Bool) (k : ℕ) : ℕ := if k ≤ eX F x then eX F x else k
def lX (x : ι → Bool) (k : ℕ) (j : Fin (n + 1)) : ℕ :=
  if j.val = k then dX F x k else if j.val ≤ dX F x k then cX Cw x j else j.val

lemma lt_two_pow_wL : n + 1 < 2 ^ (Nat.size n + 1) := by
  have := Nat.lt_size_self n; rw [pow_succ]; omega

lemma eX_lt (x : ι → Bool) : eX F x < 2 ^ (Nat.size n + 1) :=
  (ofBits_lt _).trans (Nat.pow_lt_pow_right (by norm_num) (by omega))

lemma lX_lt (x : ι → Bool) {k : ℕ} (hk : k ≤ n + 1) (j : Fin (n + 1)) :
    lX F Cw x k j < 2 ^ (Nat.size n + 1) := by
  have h1 := eX_lt F x
  have h2 := lt_two_pow_wL (n := n)
  have h3 : cX Cw x j < 2 ^ (Nat.size n + 1) := ofBits_lt _
  unfold lX dX
  split_ifs <;> omega

/-! ### The gadgets -/

/-- The dimension word, zero-extended to `|n| + 1` bits. -/
def EW : Gad ι (Fin (Nat.size n + 1)) (fun x => toBits _ (eX F x)) :=
  (wordV _ (fun t => gDite (t.val < Nat.size n) (fun h => inG (F (iE ⟨t.val, h⟩)))
    (constG false))).cast (by
      funext x t
      have : (fun t : Fin (Nat.size n + 1) =>
          if h : t.val < Nat.size n then x (F (iE ⟨t.val, h⟩)) else false) = toBits _ (eX F x) := by
        rw [← toBits_ofBits (fun t : Fin (Nat.size n + 1) =>
          if h : t.val < Nat.size n then x (F (iE ⟨t.val, h⟩)) else false)]
        congr 1
        rw [ofBits_snoc]
        simp [eX]
      exact congrFun this t)

/-- `k ≤ e`. -/
def leK (k : ℕ) : Gad ι Unit (fun x _ => decide (k ≤ eX F x)) :=
  (notB (ltCG _ (fun t => F (iE t)) k)).cast (by
    funext x _; rw [Bool.eq_iff_iff, decide_eq_true_iff]; simp [eX])

/-- The candidate dimension `d`. -/
def dW (k : ℕ) : Gad ι (Fin (Nat.size n + 1)) (fun x => toBits _ (dX F x k)) :=
  (iteV (leK F k) (EW F) (constW _ k)).cast (by funext x t; simp only [dX, decide_eq_true_eq])

/-- `j ≤ d`. -/
def jle (k j : ℕ) : Gad ι Unit (fun x _ => decide (j ≤ dX F x k)) :=
  (iteB (leK F k) (notB (ltCG _ (fun t => F (iE t)) j)) (constG (decide (j ≤ k)))).cast (by
    funext x _
    simp only [dX, eX]
    by_cases h : k ≤ ofBits (fun t => x (F (iE t))) <;> simp [h, ← decide_not])

/-- The label word at `j`. -/
def labW (k : ℕ) (j : Fin (n + 1)) : Gad ι (Fin (Nat.size n + 1)) (fun x => toBits _ (lX F Cw x k j)) :=
  (gIte (j.val = k) (dW F k) (iteV (jle F k j.val) (inV (Cw j)) (constW _ j.val))).cast (by
    funext x t
    simp only [lX, cX]
    by_cases h1 : j.val = k
    · simp [h1]
    · simp only [h1, ↓reduceIte, decide_eq_true_eq])

/-- Pairwise distinct labels. -/
def injG (k : ℕ) : Gad ι Unit (fun x _ => decide (∀ j j' : Fin (n + 1), j < j' →
    lX F Cw x k j % 2 ^ (Nat.size n + 1) ≠ lX F Cw x k j' % 2 ^ (Nat.size n + 1))) :=
  (allV _ (fun j => allV _ (fun j' => gIte (j < j') (notB (eqV (labW F Cw k j) (labW F Cw k j')))
    (constG true)))).cast (by
      funext x _
      simp only [decide_eq_decide]
      refine forall_congr' fun j => ?_
      simp only [decide_eq_true_eq]
      refine forall_congr' fun j' => ?_
      by_cases h : j < j' <;> simp [h])

/-- The pair `(a, b)` with index `t`. -/
abbrev pr {m : ℕ} (t : Fin (m * m)) : Fin m × Fin m := finProdFinEquiv.symm t

/-- Parity of inverted label pairs. -/
def labPar (k : ℕ) : Gad ι Unit (fun x _ => parF (fun t => decide ((pr t).2 < (pr t).1 ∧
    ¬ lX F Cw x k (pr t).2 % 2 ^ (Nat.size n + 1) < lX F Cw x k (pr t).1 % 2 ^ (Nat.size n + 1)))) :=
  (parV _ (fun t => gIte ((pr t).2 < (pr t).1)
    (notB (ltV (labW F Cw k (pr t).2) (labW F Cw k (pr t).1))) (constG false))).cast (by
      funext x _
      congr 1
      funext t
      by_cases h : (pr t).2 < (pr t).1 <;> simp [h, ← decide_not])

/-- Parity of inverted pairs of `π`. -/
def piPar : Gad ι Unit (fun x _ => parF (fun t : Fin (n * n) => decide ((pr t).2 < (pr t).1 ∧
    ¬ pX F x (pr t).2 < pX F x (pr t).1))) :=
  (parV _ (fun t => gIte ((pr t).2 < (pr t).1)
    (notB (ltG _ (fun s => F (iP (pr t).2 s)) (fun s => F (iP (pr t).1 s)))) (constG false))).cast (by
      funext x _
      congr 1
      funext t
      by_cases h : (pr t).2 < (pr t).1 <;> simp [h, pX, ← decide_not])

/-- `Odd e`. -/
def oddE : Gad ι Unit (fun x _ => decide (Odd (eX F x))) :=
  (gDite (0 < Nat.size n) (fun h => inG (F (iE ⟨0, h⟩))) (constG false)).cast (by
    funext x _
    by_cases h : 0 < Nat.size n
    · simp only [h, ↓reduceDIte]
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact (odd_ofBits (fun t => x (F (iE t))) h).symm
    · have h0 : Nat.size n = 0 := by omega
      have : eX F x = 0 := by
        unfold eX; rw [ofBits_eq_sum]
        exact Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
      simp [h, this])

/-- `Odd d`. -/
def dOdd (k : ℕ) : Gad ι Unit (fun x _ => decide (Odd (dX F x k))) :=
  (iteB (leK F k) (oddE F) (constG (decide (Odd k)))).cast (by
    funext x _
    simp only [dX]
    by_cases h : k ≤ eX F x <;> simp [h])

/-- `k < e + 2`. -/
def inRG (k : ℕ) : Gad ι Unit (fun x _ => decide (k < eX F x + 2)) :=
  (orB (leK F k) (gIte (1 ≤ k) (eqCG _ (fun t => F (iE t)) (k - 1)) (constG false))).cast (by
    funext x _
    have e : ofBits (fun t => x (F (iE t))) = eX F x := rfl
    simp only [e]
    by_cases h : 1 ≤ k
    · simp only [h, ↓reduceIte]
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega
    · simp only [h, ↓reduceIte]
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.false_eq_true, or_false]
      omega)

/-- `1 ≤ d ≤ n`. -/
def dOK (k : ℕ) : Gad ι Unit (fun x _ => decide (1 ≤ dX F x k ∧ dX F x k ≤ n)) :=
  (iteB (leK F k) (andB (gtCG _ (fun t => F (iE t)) 0) (notB (gtCG _ (fun t => F (iE t)) n)))
    (constG (decide (1 ≤ k ∧ k ≤ n)))).cast (by
      funext x _
      simp only [dX, eX]
      by_cases h : k ≤ ofBits (fun t => x (F (iE t)))
      · simp only [h, decide_true, ↓reduceIte]
        rw [Bool.eq_iff_iff]; simp; omega
      · simp [h])

lemma ite_xor (b : Bool) (s : ℤˣ) : (if s = -1 then b else !b) = decide (b = decide (s = -1)) := by
  by_cases h : s = -1 <;> cases b <;> simp [h]

/-- The sign test. -/
def sgnB (s : ℤˣ) (k : ℕ) : Gad ι Unit (fun x _ => decide (xor (xor (decide (Odd (dX F x k)))
    (parF (fun t : Fin (n * n) => decide ((pr t).2 < (pr t).1 ∧ ¬ pX F x (pr t).2 < pX F x (pr t).1))))
    (parF (fun t => decide ((pr t).2 < (pr t).1 ∧ ¬ lX F Cw x k (pr t).2 % 2 ^ (Nat.size n + 1) <
      lX F Cw x k (pr t).1 % 2 ^ (Nat.size n + 1)))) = decide (s = -1))) :=
  (gIte (s = -1) (xorB (xorB (dOdd F k) (piPar F)) (labPar F Cw k))
    (notB (xorB (xorB (dOdd F k) (piPar F)) (labPar F Cw k)))).cast (by
      funext x _
      exact ite_xor _ s)

/-- The candidate bit as a function of the wires. -/
def candF (s : ℤˣ) (k : ℕ) (x : ι → Bool) : Bool :=
  (decide (k < eX F x + 2) && decide (1 ≤ dX F x k ∧ dX F x k ≤ n)) &&
    (decide (∀ j j' : Fin (n + 1), j < j' →
      lX F Cw x k j % 2 ^ (Nat.size n + 1) ≠ lX F Cw x k j' % 2 ^ (Nat.size n + 1)) &&
    decide (xor (xor (decide (Odd (dX F x k)))
      (parF (fun t : Fin (n * n) => decide ((pr t).2 < (pr t).1 ∧ ¬ pX F x (pr t).2 < pX F x (pr t).1))))
      (parF (fun t => decide ((pr t).2 < (pr t).1 ∧ ¬ lX F Cw x k (pr t).2 % 2 ^ (Nat.size n + 1) <
        lX F Cw x k (pr t).1 % 2 ^ (Nat.size n + 1)))) = decide (s = -1)))

/-- **The candidate bit** of candidate `k` for sign `s`. -/
def candG (s : ℤˣ) (k : ℕ) : Gad ι Unit (fun x _ => candF F Cw s k x) :=
  (andB (andB (inRG F k) (dOK F k)) (andB (injG F Cw k) (sgnB F Cw s k))).cast (by
    funext x _; rfl)

/-! ### Correctness -/

lemma parF_pr {m : ℕ} (b : Fin m × Fin m → Bool) :
    parF (fun t : Fin (m * m) => b (pr t)) = decide (Odd (univ.filter (fun p => b p = true)).card) := by
  rw [parF_eq, card_filter_equiv finProdFinEquiv.symm b]

variable {F Cw}

/-- **The candidate bit is the link test.** -/
theorem candG_spec (hc : Colouring n N col) {x : ι → Bool} {xn : Node n}
    (hr : Rep (fun z => x (F z)) xn) (hv : Valid N xn)
    (hcol : ∀ j : Fin (n + 1), j.val ≤ xn.e → cX Cw x j = col (vert xn j)) (s : ℤˣ) {k : ℕ}
    (hk : k ≤ n + 1) :
    candF F Cw s k x =
      (decide (k < xn.e + 2) && isLinkS col s xn k) := by
  have he : eX F x = xn.e := hr.e
  have hp : ∀ i, pX F x i = (xn.π i).val := hr.p
  let c : ℕ → ℕ := fun j => if h : j < n + 1 then cX Cw x ⟨j, h⟩ else 0
  have hcol' : ∀ j ≤ xn.e, c j = col (vert xn j) := fun j hj => by
    have hjn : j < n + 1 := by have := hv.e_le; omega
    simp only [c, hjn, ↓reduceDIte]
    exact hcol ⟨j, hjn⟩ hj
  have hd : dX F x k = dOf xn k := by rw [dX, he, dOf_eq]
  have hl : ∀ j : Fin (n + 1), lX F Cw x k j % 2 ^ (Nat.size n + 1) = labV c xn k j.val := fun j => by
    rw [Nat.mod_eq_of_lt (lX_lt F Cw x hk j), lX, hd, labV]
    simp [c, Fin.is_le j]
  simp only [candF, hl, hp, hd, he]
  by_cases hk2 : k < xn.e + 2
  · simp only [hk2, decide_true, Bool.true_and, isLinkS]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [link_iff hc hv hk2 hcol']
    constructor
    · rintro ⟨hdk, hi, hs⟩
      refine ⟨⟨hdk.1, hdk.2, hi⟩, ?_⟩
      rw [isignC_eq_iff hc hv hk2 hcol' ((link_iff hc hv hk2 hcol').2 ⟨hdk.1, hdk.2, hi⟩)]
      have q1 := parF_pr (fun p : Fin n × Fin n => decide (p.2 < p.1 ∧ ¬ (xn.π p.2).val < (xn.π p.1).val))
      have q2 := parF_pr (fun p : Fin (n + 1) × Fin (n + 1) =>
        decide (p.2 < p.1 ∧ ¬ labV c xn k p.2.val < labV c xn k p.1.val))
      rw [← hs, q1, q2]
      congr 3
    · rintro ⟨⟨h1, h2, hi⟩, hs⟩
      refine ⟨⟨h1, h2⟩, hi, ?_⟩
      rw [isignC_eq_iff hc hv hk2 hcol' ((link_iff hc hv hk2 hcol').2 ⟨h1, h2, hi⟩)] at hs
      have q1 := parF_pr (fun p : Fin n × Fin n => decide (p.2 < p.1 ∧ ¬ (xn.π p.2).val < (xn.π p.1).val))
      have q2 := parF_pr (fun p : Fin (n + 1) × Fin (n + 1) =>
        decide (p.2 < p.1 ∧ ¬ labV c xn k p.2.val < labV c xn k p.1.val))
      rw [← hs, q1, q2]
      congr 3
  · simp [hk2]

end WeakCirc
end Lemmata.PolyhedralPPAD
