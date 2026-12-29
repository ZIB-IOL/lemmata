module

public import Lemmata.PolyhedralPPAD.Complexity.PDBinCirc

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Binary data, part 2: the augmented test matrix and the door instance

`tests n m a b e D J` encodes the primal and dual affine tests of the system `D = aug Ai bi`
and the matching matrix `J = srcZ M` in one matrix of signed binary words (`form_left`,
`form_right`); **`signs_matching`** gives `Signs` for the field of the matching. `srcMat`
(`rep_src`); the grid/repair bound `bLen n m D = n + m + bitSize D + 1` from the bit length of
the coefficient table (`len_ok`, **`data_bound`**); the door instance bytes `emit` and the
decoder `recover` (`PDDec.solve` on the `qDec`-read base point), **`poly_emit`**,
**`poly_recover`**.
-/

namespace Lemmata.PolyhedralPPAD.PDBin

open Superstring.BitCode Superstring.BitCode.Poly PDDec WeakBits WeakEOL WeakCirc Circ
open Complexity (bv QEnt qval)
open PDColour PDRepair Repair PDScales
open PDCirc (blk sum_blk mem_blk tval_lt sum_lt_pow wval_eq lsum_fin blkFn)

variable {α : Type} [Coded α] {d w n m : ℕ}
variable {G : (Fin d → ℝ) → Fin d → ℝ} {e : ℕ} {A : Mat}


/-! Encode the primal and dual affine tests in one augmented matrix. -/
variable {D J : Mat} {Ai : Fin m → Fin n → ℤ} {bi : Fin m → ℤ}
  {Z : Matrix (Fin n) (Fin n) ℤ} {a b : ℕ}

def shift (k : ℕ) (x : PDDec.Word) : PDDec.Word :=
  wmul (powBits k,[]) x
@[simp] lemma val_shift (k : ℕ) (x : PDDec.Word) :
    PDDec.val (shift k x) = 2^k * PDDec.val x := by
  rw [shift, val_mul]
  simp [PDDec.val, bv_powBits]
@[fun_prop] theorem poly_shift {k : α → ℕ} {x : α → PDDec.Word} (hk : Poly k) (hx : Poly x) :
    Poly (fun q => shift (k q) (x q)) :=
  poly_mul ((poly_powBits hk).pair (const [])) hx

def coeffW (n m a b e : ℕ) (D J : Mat) (i j : ℕ) : PDDec.Word :=
  if decide (i < n) then
    if decide (j < n) then entry J i j
    else if decide (j = n + m) then zw else wneg (shift (a+b) (entry D (j-n) i))
  else
    if decide (j < n) then entry D (i-n) j
    else if decide (j = n + m) then shift e (entry D (i-n) n) else zw

def tests (n m a b e : ℕ) (D J : Mat) : Mat :=
  table (n+m) (n+m+1) (coeffW n m a b e D J)

lemma row_coeff (hD : PDDec.Rep D (aug Ai bi)) (k : Fin m) (i : Fin n) :
    PDDec.val (entry D k.val i.val) = Ai k i := by
  have he := hD k i.castSucc
  simp only [aug, Fin.snoc_castSucc, Fin.val_castSucc] at he
  exact he
lemma last_coeff (hD : PDDec.Rep D (aug Ai bi)) (k : Fin m) :
    PDDec.val (entry D k.val n) = -bi k := by
  have he := hD k (Fin.last n)
  simp only [aug, Fin.snoc_last, Fin.val_last] at he
  exact he

theorem form_left (hD : PDDec.Rep D (aug Ai bi)) (hJ : PDDec.Rep J Z)
    (a b e : ℕ) (v : Fin (n+m) → ℕ) (i : Fin n) :
    form (tests n m a b e D J) v (Fin.castAdd m i) =
      (∑ j : Fin n, (v (Fin.castAdd m j) : ℤ) * Z i j) -
        2 ^ (a+b) * ∑ k : Fin m, (v (Fin.natAdd n k) : ℤ) * Ai k i := by
  rw [form, Fin.sum_univ_add]
  have hi : (Fin.castAdd m i).val < n+m := (Fin.castAdd m i).isLt
  have hc : PDDec.val (entry (tests n m a b e D J) (Fin.castAdd m i).val (n+m)) = 0 := by
    rw [tests, entry_table _ hi (by omega)]
    simp [coeffW, i.isLt, show ¬ n+m < n by omega]
  rw [hc, add_zero, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [tests, entry_table _ hi (show (Fin.castAdd m j).val < n+m+1 by simp; omega)]
    simp [coeffW, i.isLt, j.isLt, hJ i j]
  · apply Finset.sum_congr rfl
    intro k _
    rw [tests, entry_table _ hi (show (Fin.natAdd n k).val < n+m+1 by simp)]
    simp only [coeffW, Fin.val_castAdd, Fin.val_natAdd, i.isLt, decide_true,
      show ¬ n+k.val < n by omega, show ¬ n+k.val = n+m by omega, decide_false,
      Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left, val_neg, val_shift, row_coeff hD k i]
    ring

theorem form_right (hD : PDDec.Rep D (aug Ai bi)) (J : Mat)
    (a b e : ℕ) (v : Fin (n+m) → ℕ) (k : Fin m) :
    form (tests n m a b e D J) v (Fin.natAdd n k) =
      (∑ j : Fin n, (v (Fin.castAdd m j) : ℤ) * Ai k j) - 2 ^ e * bi k := by
  rw [form, Fin.sum_univ_add]
  have hk : (Fin.natAdd n k).val < n+m := (Fin.natAdd n k).isLt
  have hc : PDDec.val (entry (tests n m a b e D J) (Fin.natAdd n k).val (n+m)) =
      -(2 ^ e * bi k) := by
    rw [tests, entry_table _ hk (by omega)]
    simp [coeffW, show ¬ n+m < n by omega, last_coeff hD k]
  rw [hc, sub_eq_add_neg]
  congr 1
  have h0 : ∀ l : Fin m, PDDec.val (entry (tests n m a b e D J)
      (Fin.natAdd n k).val (Fin.natAdd n l).val) = 0 := by
    intro l
    rw [tests, entry_table _ hk (show (Fin.natAdd n l).val < n+m+1 by simp)]
    simp [coeffW, Nat.ne_of_lt l.isLt]
  simp only [h0, mul_zero, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [tests, entry_table _ hk (show (Fin.castAdd m j).val < n+m+1 by simp; omega)]
  simp [coeffW, j.isLt, row_coeff hD k j]

@[fun_prop] theorem poly_coeffW {n m a b e i j : α → ℕ} {D J : α → Mat}
    (hn : Poly n) (hm : Poly m) (ha : Poly a) (hb : Poly b) (he : Poly e)
    (hD : Poly D) (hJ : Poly J) (hi : Poly i) (hj : Poly j) :
    Poly (fun q => coeffW (n q) (m q) (a q) (b q) (e q) (D q) (J q) (i q) (j q)) := by
  unfold coeffW
  fun_prop

@[fun_prop] theorem poly_tests {n m a b e : α → ℕ} {D J : α → Mat}
    (hn : Poly n) (hm : Poly m) (ha : Poly a) (hb : Poly b) (he : Poly e)
    (hD : Poly D) (hJ : Poly J) :
    Poly (fun q => tests (n q) (m q) (a q) (b q) (e q) (D q) (J q)) := by
  unfold tests
  exact poly_table (f := fun q => coeffW (n q) (m q) (a q) (b q) (e q) (D q) (J q))
    (by fun_prop) (by fun_prop) (by fun_prop)


open PDSign PDData PDSystems

def srcZ (M : Matching (Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if M.src i = some j then 1 else 0

def srcMat (n : ℕ) (xs : List ℕ) : Mat :=
  table n n fun i j => if decide (xs[i]?.getD 0 = j+1) then natW 1 else zw

theorem rep_src {M : Matching (Fin n)} {xs : List ℕ}
    (hs : ∀ i : Fin n, xs[i.val]?.getD 0 = ((M.src i).map (fun j => j.val+1)).getD 0) :
    PDDec.Rep (srcMat n xs) (srcZ M) := by
  intro i j
  rw [srcMat, entry_table _ i.isLt j.isLt, hs i]
  rcases h : M.src i with _|k
  · simp [srcZ, h]
  · by_cases hk : k = j <;> simp [srcZ, h, Fin.val_inj, hk]

@[fun_prop] theorem poly_srcMat {n : α → ℕ} {xs : α → List ℕ}
    (hn : Poly n) (hx : Poly xs) : Poly (fun a => srcMat (n a) (xs a)) := by
  exact poly_table (f := fun q i j =>
    if decide ((xs q)[i]?.getD 0 = j+1) then natW 1 else zw) hn hn (by fun_prop)

lemma src_sum (M : Matching (Fin n)) (v : Fin n → ℤ) (i : Fin n) :
    ∑ j : Fin n, v j * srcZ M i j = srcVal M v i := by
  rcases h : M.src i with _|k <;> simp [srcZ, srcVal, h]

theorem signs_matching {M : Matching (Fin n)} (hD : PDDec.Rep D (aug Ai bi))
    (hJ : PDDec.Rep J (srcZ M)) (b e : ℕ) :
    Signs (tests n m 0 b e D J) e (pdF M.apply (rA Ai) (rb bi) (2^b)) := by
  intro v c
  have hN : 0 < (2 : ℕ) ^ e := by positivity
  have he : 0 < pdF M.apply (rA Ai) (rb bi) (2^b) (sc (2^e) v) c ↔
      0 < pdNum M Ai bi (2^b) (2^e) v c := by
    have hh := pdNum_eq M Ai bi (2^b) hN v c
    push_cast at hh
    rw [← mul_pos_iff_of_pos_left (show (0:ℝ) < 2 ^ e by positivity), hh]
    exact_mod_cast Iff.rfl
  rw [he]
  refine Fin.addCases (fun i => ?_) (fun k => ?_) c
  · rw [form_left hD hJ, Nat.zero_add, pdNum, Fin.append_left,
      src_sum M (fun j => (v (Fin.castAdd m j) : ℤ)) i]
    simp only [mul_comm]
  · rw [form_right hD, pdNum, Fin.append_right,
      mul_pos_iff_of_pos_left (show (0 : ℤ) < 2 ^ b by positivity)]
    push_cast
    simp only [mul_comm]


def bLen (n m : ℕ) (D : Mat) : ℕ := n + m + bitSize D + 1

@[fun_prop] theorem poly_bLen {n m : α → ℕ} {D : α → Mat}
    (hn : Poly n) (hm : Poly m) (hD : Poly D) : Poly (fun q => bLen (n q) (m q) (D q)) := by
  have hs : Poly (fun q => bitSize (D q)) := Poly.size.comp hD
  unfold bLen; fun_prop

theorem len_ok (n m : ℕ) (D : Mat) :
    1 ≤ bLen n m D ∧ n+1 ≤ 2 ^ bLen n m D ∧ m ≤ 2 ^ bLen n m D := by
  have := Nat.lt_two_pow_self (n := bLen n m D)
  unfold bLen at *
  omega

lemma word_abs {w : PDDec.Word} {l : ℕ} (h : PDDec.width w ≤ l) :
    |(PDDec.val w : ℝ)| ≤ 2 ^ l := by
  obtain ⟨hl,hr⟩ := max_le_iff.mp h
  have hp := (bv_lt w.1).le.trans (Nat.pow_le_pow_right (by omega) hl)
  have hn := (bv_lt w.2).le.trans (Nat.pow_le_pow_right (by omega) hr)
  have hp' : (bv w.1 : ℝ) ≤ 2 ^ l := by exact_mod_cast hp
  have hn' : (bv w.2 : ℝ) ≤ 2 ^ l := by exact_mod_cast hn
  simp only [PDDec.val, Int.cast_sub, Int.cast_natCast, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (bv w.1), Nat.cast_nonneg (α := ℝ) (bv w.2)]

theorem data_bound (hD : PDDec.Rep D (aug Ai bi)) :
    (∀ j i, |(Ai j i : ℝ)| ≤ 2 ^ bLen n m D) ∧ (∀ j, |(bi j : ℝ)| ≤ 2 ^ bLen n m D) := by
  have he (j i : ℕ) : |(PDDec.val (entry D j i) : ℝ)| ≤ 2 ^ bLen n m D :=
    word_abs ((fits_size D j i).trans (by unfold bLen; omega))
  constructor
  · intro j i; rw [← row_coeff hD j i]; exact he _ _
  · intro j
    have hh := he j.val n
    rwa [last_coeff hD j, Int.cast_neg, abs_neg] at hh

def emit (n m a r : ℕ) (D J : Mat) : BitString :=
  let l := bLen n m D
  let e := nE n m l r
  let b := PDScales.bE n m l r
  if decide (n+m = 0) then dummyE.encode
  else eolEnc (n+m) (powBits e) (affCode (n+m) e (tests n m a b e D J))

def recover (n m r : ℕ) (D : Mat) (bs : BitString) : List QEnt :=
  let l := bLen n m D
  let e := nE n m l r
  solve n m e (tE n m l r) (kE n l) (qDec (n+m) (powBits e) bs) D

@[fun_prop] theorem poly_kE {n l : α → ℕ} (hn : Poly n) (hl : Poly l) :
    Poly (fun q => kE (n q) (l q)) := by unfold kE wE; fun_prop
@[fun_prop] theorem poly_tE {n m l r : α → ℕ}
    (hn : Poly n) (hm : Poly m) (hl : Poly l) (hr : Poly r) :
    Poly (fun q => tE (n q) (m q) (l q) (r q)) := by unfold tE dE wE; fun_prop
@[fun_prop] theorem poly_bE {n m l r : α → ℕ}
    (hn : Poly n) (hm : Poly m) (hl : Poly l) (hr : Poly r) :
    Poly (fun q => PDScales.bE (n q) (m q) (l q) (r q)) := by unfold PDScales.bE; fun_prop
@[fun_prop] theorem poly_nE {n m l r : α → ℕ}
    (hn : Poly n) (hm : Poly m) (hl : Poly l) (hr : Poly r) :
    Poly (fun q => nE (n q) (m q) (l q) (r q)) := by unfold nE cE; fun_prop

@[fun_prop] theorem poly_emit {n m a r : α → ℕ} {D J : α → Mat}
    (hn : Poly n) (hm : Poly m) (ha : Poly a) (hr : Poly r)
    (hD : Poly D) (hJ : Poly J) :
    Poly (fun q => emit (n q) (m q) (a q) (r q) (D q) (J q)) := by
  have hd := Poly.add.comp (hn.pair hm)
  have hl := poly_bLen hn hm hD
  have he := poly_nE hn hm hl hr
  have hc := poly_aff hd he (poly_tests hn hm ha (poly_bE hn hm hl hr) he hD hJ)
  have hx := poly_eolEnc.comp (hd.pair ((poly_powBits he).pair hc))
  simp only [Function.comp_def] at hx hd
  exact Poly.ite (poly_zero_test.comp hd) (const dummyE.encode) hx

@[fun_prop] theorem poly_recover {n m r : α → ℕ} {D : α → Mat} {bs : α → BitString}
    (hn : Poly n) (hm : Poly m) (hr : Poly r) (hD : Poly D) (hs : Poly bs) :
    Poly (fun q => recover (n q) (m q) (r q) (D q) (bs q)) := by
  have hd := Poly.add.comp (hn.pair hm)
  have hl := poly_bLen hn hm hD
  have he := poly_nE hn hm hl hr
  have hx := poly_qDec.comp (hd.pair ((poly_powBits he).pair hs))
  simp only [Function.comp_def] at hx
  exact poly_solve hn hm he (poly_tE hn hm hl hr) (poly_kE hn hl) hx hD

end Lemmata.PolyhedralPPAD.PDBin
