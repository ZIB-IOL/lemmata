module

public import Lemmata.PolyhedralPPAD.Complexity.Binary

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The sign-table decoder on rational witnesses

Level III, decoding in the bit-stack cost model.

**Witnesses.** A rational witness is a list of entries `((neg, |p|), q)` with `|p|`, `q` in
little-endian binary; its value is `±bv |p| / bv q` (`qval`, Lean division: `q = 0` gives `0`).

**Queries.** A query `(terms, one)` is a list of signed coordinate indices with an optional
constant `−1`; its value at `xs` is `∑ ±xs[i] − [one]` (`qeval`). Indices are coded in unary:
a query of the decoders has polynomially many terms of index below the witness length.

**Tables.** A table is a list of rows; a row is a list of pairs (query, expected sign). The
decoded bit of a row is `true` iff every query has the expected sign
(`tabDec`, specified by `tabDec_eq`).

* **`signQ_eq`**: `signQ xs q = decide (0 < qeval xs q)`. `signQ` evaluates the signed sum by
  accumulating the positive and the negative part as two binary fractions and comparing them
  by cross-multiplication: no real arithmetic, no unit-cost operations on numbers.
* **`poly_tabDec`**: `tabDec` is `Poly` (a finite bit-stack program, polynomial time in the
  encoded length of (table, witness)).
-/

namespace Lemmata.PolyhedralPPAD.Complexity

open Superstring.BitCode

/-- A witness entry `((neg, |p|), q)`. -/
abbrev QEnt := (Bool × List Bool) × List Bool

/-- Its value. -/
def qval (r : QEnt) : ℚ := (if r.1.1 then -(bv r.1.2 : ℚ) else bv r.1.2) / bv r.2

/-- A binary fraction (numerator, denominator). -/
abbrev Fr := List Bool × List Bool

def fval (f : Fr) : ℚ := bv f.1 / bv f.2

/-- Fraction addition, smaller factor first in each product. -/
def fracAdd (f g : Fr) : Fr := (addB (mulB g.2 f.1) (mulB g.1 f.2), mulB g.2 f.2)

lemma fracAdd_den (f g : Fr) (hf : bv f.2 ≠ 0) (hg : bv g.2 ≠ 0) : bv (fracAdd f g).2 ≠ 0 := by
  simp [fracAdd, bv_mulB, hf, hg]

lemma fracAdd_val (f g : Fr) (hf : bv f.2 ≠ 0) (hg : bv g.2 ≠ 0) :
    fval (fracAdd f g) = fval f + fval g := by
  unfold fval fracAdd
  simp only [bv_addB, bv_mulB, Nat.cast_add, Nat.cast_mul]
  have hf' : (bv f.2 : ℚ) ≠ 0 := by exact_mod_cast hf
  have hg' : (bv g.2 : ℚ) ≠ 0 := by exact_mod_cast hg
  field_simp

/-- The default entry (value `0`). -/
def dflt : QEnt := ((false, []), [])

/-- The entry at index `i`. -/
def entry (xs : List QEnt) (i : ℕ) : QEnt := xs[i]?.getD dflt

/-- A signed term `(positive, index)`. -/
abbrev Term := Bool × ℕ

def tval (xs : List QEnt) (t : Term) : ℚ := (if t.1 then 1 else -1) * qval (entry xs t.2)

/-- A query: signed terms and the optional constant `−1`. -/
abbrev Query := List Term × Bool

def qeval (xs : List QEnt) (q : Query) : ℚ := (q.1.map (tval xs)).sum - (if q.2 then 1 else 0)

/-- The state: the witness, the positive and the negative part. -/
abbrev SSt := List QEnt × (Fr × Fr)

/-- One term. -/
def termStep (st : SSt) (t : Term) : SSt :=
  if zeroB (entry st.1 t.2).2 then st
  else if xor t.1 (entry st.1 t.2).1.1 then
    (st.1, (fracAdd st.2.1 ((entry st.1 t.2).1.2, (entry st.1 t.2).2), st.2.2))
  else (st.1, (st.2.1, fracAdd st.2.2 ((entry st.1 t.2).1.2, (entry st.1 t.2).2)))

/-- Positive denominators and the value of `P − N`. -/
lemma termStep_inv (st : SSt) (t : Term) (hP : bv st.2.1.2 ≠ 0) (hN : bv st.2.2.2 ≠ 0) :
    (termStep st t).1 = st.1 ∧ bv (termStep st t).2.1.2 ≠ 0 ∧ bv (termStep st t).2.2.2 ≠ 0 ∧
      fval (termStep st t).2.1 - fval (termStep st t).2.2 =
        fval st.2.1 - fval st.2.2 + tval st.1 t := by
  unfold termStep
  set r := entry st.1 t.2
  have htv : tval st.1 t = (if t.1 then 1 else -1) * qval r := rfl
  by_cases hz : zeroB r.2 = true
  · simp only [hz, ite_true]
    rw [zeroB_eq, decide_eq_true_eq] at hz
    refine ⟨trivial, hP, hN, ?_⟩
    rw [htv]; unfold qval; rw [hz]; simp
  · have hz' : zeroB r.2 = false := by simpa using hz
    simp only [hz', Bool.false_eq_true, ite_false]
    rw [zeroB_eq, decide_eq_true_eq] at hz
    have hq : fval (r.1.2, r.2) = bv r.1.2 / bv r.2 := rfl
    rcases ht : t.1 <;> rcases hr : r.1.1
    · simp only [Bool.xor_false, Bool.false_eq_true, ite_false, Bool.xor_true,
        Bool.not_false, Bool.not_true, ite_true]
      refine ⟨trivial, hP, fracAdd_den _ _ hN hz, ?_⟩
      rw [fracAdd_val _ _ hN hz, hq, htv, ht]; unfold qval; rw [hr]; simp; ring
    · simp only [Bool.xor_false, Bool.false_eq_true, ite_false, Bool.xor_true,
        Bool.not_false, Bool.not_true, ite_true]
      refine ⟨trivial, fracAdd_den _ _ hP hz, hN, ?_⟩
      rw [fracAdd_val _ _ hP hz, hq, htv, ht]; unfold qval; rw [hr]; simp; ring
    · simp only [Bool.xor_false, Bool.false_eq_true, ite_false, Bool.xor_true,
        Bool.not_false, Bool.not_true, ite_true]
      refine ⟨trivial, fracAdd_den _ _ hP hz, hN, ?_⟩
      rw [fracAdd_val _ _ hP hz, hq, htv, ht]; unfold qval; rw [hr]; simp; ring
    · simp only [Bool.xor_false, Bool.false_eq_true, ite_false, Bool.xor_true,
        Bool.not_false, Bool.not_true, ite_true]
      refine ⟨trivial, hP, fracAdd_den _ _ hN hz, ?_⟩
      rw [fracAdd_val _ _ hN hz, hq, htv, ht]; unfold qval; rw [hr]; simp; ring

lemma foldl_termStep (Q : List Term) (st : SSt) (hP : bv st.2.1.2 ≠ 0) (hN : bv st.2.2.2 ≠ 0) :
    (Q.foldl termStep st).1 = st.1 ∧ bv (Q.foldl termStep st).2.1.2 ≠ 0 ∧
      bv (Q.foldl termStep st).2.2.2 ≠ 0 ∧
      fval (Q.foldl termStep st).2.1 - fval (Q.foldl termStep st).2.2 =
        fval st.2.1 - fval st.2.2 + (Q.map (tval st.1)).sum := by
  induction Q generalizing st with
  | nil => simp [hP, hN]
  | cons t Q ih =>
    obtain ⟨h1, h2, h3, h4⟩ := termStep_inv st t hP hN
    obtain ⟨g1, g2, g3, g4⟩ := ih (termStep st t) h2 h3
    refine ⟨g1.trans h1, g2, g3, ?_⟩
    rw [List.foldl_cons, g4, h4, h1, List.map_cons, List.sum_cons]; ring

/-- The fraction `0/1`. -/
def fr0 : Fr := ([], [true])

/-- The final comparison `P > N + [one]` by cross-multiplication. -/
def signFin (P N : Fr) (one : Bool) : Bool :=
  gtB (mulB P.1 N.2) (mulB (if one then addB N.1 N.2 else N.1) P.2)

/-- **The sign of a query**, by binary arithmetic only. -/
def signQ (xs : List QEnt) (q : Query) : Bool :=
  signFin (q.1.foldl termStep (xs, (fr0, fr0))).2.1 (q.1.foldl termStep (xs, (fr0, fr0))).2.2 q.2

lemma cross (a b c d : ℕ) (hb : 0 < b) (hd : 0 < d) :
    c * b < a * d ↔ (0 : ℚ) < a / b - c / d := by
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  rw [sub_pos, div_lt_div_iff₀ hd' hb']
  norm_cast

theorem signQ_eq (xs : List QEnt) (q : Query) : signQ xs q = decide (0 < qeval xs q) := by
  have h0 : bv fr0.2 ≠ 0 := by simp [fr0]
  unfold signQ signFin qeval
  obtain ⟨-, hP, hN, hv⟩ := foldl_termStep q.1 (xs, (fr0, fr0)) h0 h0
  have hf0 : fval fr0 = 0 := by simp [fval, fr0]
  simp only [hf0, sub_zero, zero_add] at hv
  rw [gtB_eq, ← hv]
  generalize q.1.foldl termStep (xs, (fr0, fr0)) = st at hP hN
  have hP' := Nat.pos_of_ne_zero hP
  have hN' := Nat.pos_of_ne_zero hN
  unfold fval
  rw [decide_eq_decide]
  cases q.2
  · simp only [Bool.false_eq_true, ite_false, sub_zero, bv_mulB]
    exact cross _ _ _ _ hP' hN'
  · simp only [ite_true, bv_mulB, bv_addB]
    have hd : (bv st.2.2.1 : ℚ) / bv st.2.2.2 + 1 = ((bv st.2.2.1 + bv st.2.2.2 : ℕ) : ℚ) /
        bv st.2.2.2 := by
      have : (bv st.2.2.2 : ℚ) ≠ 0 := by exact_mod_cast hN
      push_cast; field_simp
    rw [sub_sub, hd]
    exact cross _ _ _ _ hP' hN'

/-- A table: rows of (query, expected sign). -/
abbrev Row := List (Query × Bool)

/-- **The table decoder.** -/
def tabDec (p : List Row × List QEnt) : List Bool :=
  p.1.map (fun row => row.all (fun qe => decide (signQ p.2 qe.1 = qe.2)))

theorem tabDec_eq (T : List Row) (xs : List QEnt) :
    tabDec (T, xs) = T.map (fun row => decide (∀ qe ∈ row, (0 < qeval xs qe.1 ↔ qe.2 = true))) := by
  unfold tabDec
  refine List.map_congr_left fun row _ => ?_
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
  refine forall_congr' fun qe => imp_congr_right fun _ => ?_
  rw [signQ_eq]
  cases qe.2 <;> simp

/-! ### Sizes of the accumulators -/

/-- The longest of the four binary numbers in the state. -/
def mx (st : SSt) : ℕ := max (max st.2.1.1.length st.2.1.2.length) (max st.2.2.1.length st.2.2.2.length)

lemma len_fracAdd (f g : Fr) :
    (fracAdd f g).1.length ≤ max f.1.length f.2.length + 2 * (g.1.length + g.2.length) + 1 ∧
      (fracAdd f g).2.length ≤ max f.1.length f.2.length + 2 * (g.1.length + g.2.length) + 1 := by
  unfold fracAdd
  dsimp only
  have h1 := length_mulB g.2 f.1
  have h2 := length_mulB g.1 f.2
  have h3 := length_mulB g.2 f.2
  rw [length_addB]
  constructor <;> omega

lemma entry_len (xs : List QEnt) (i : ℕ) :
    (entry xs i).1.2.length + (entry xs i).2.length ≤ bitSize xs := by
  unfold entry
  cases h : xs[i]? with
  | none => simp [dflt]
  | some r =>
    have hm : r ∈ xs := List.mem_of_getElem? h
    have hb := bitSize_mem hm
    simp only [Option.getD_some]
    rcases r with ⟨⟨a, p⟩, q⟩
    simp only [bitSize_prod, bitSize_bools] at hb
    have : bitSize a = 1 := rfl
    simp only at *
    omega

lemma mx_termStep (st : SSt) (t : Term) :
    (termStep st t).1 = st.1 ∧ mx (termStep st t) ≤ mx st + 2 * bitSize st.1 + 1 := by
  have he := entry_len st.1 t.2
  unfold termStep
  split_ifs
  · exact ⟨rfl, by omega⟩
  · refine ⟨rfl, ?_⟩
    have := len_fracAdd st.2.1 ((entry st.1 t.2).1.2, (entry st.1 t.2).2)
    unfold mx at *; simp only at *; omega
  · refine ⟨rfl, ?_⟩
    have := len_fracAdd st.2.2 ((entry st.1 t.2).1.2, (entry st.1 t.2).2)
    unfold mx at *; simp only at *; omega

lemma mx_foldl (Q : List Term) (st : SSt) :
    (Q.foldl termStep st).1 = st.1 ∧
      mx (Q.foldl termStep st) ≤ mx st + Q.length * (2 * bitSize st.1 + 1) := by
  induction Q generalizing st with
  | nil => simp
  | cons t Q ih =>
    obtain ⟨h1, h2⟩ := mx_termStep st t
    obtain ⟨g1, g2⟩ := ih (termStep st t)
    rw [h1] at g2
    refine ⟨g1.trans h1, ?_⟩
    rw [List.foldl_cons, List.length_cons]
    nlinarith

lemma bitSize_SSt (st : SSt) : bitSize st ≤ bitSize st.1 + 8 * mx st + 4 := by
  rcases st with ⟨xs, ⟨a, b⟩, ⟨c, d⟩⟩
  simp only [bitSize_prod, bitSize_bools, mx]
  omega

lemma mx_le_bitSize (st : SSt) : mx st ≤ bitSize st := by
  rcases st with ⟨xs, ⟨a, b⟩, ⟨c, d⟩⟩
  simp only [bitSize_prod, bitSize_bools, mx]
  omega

end Lemmata.PolyhedralPPAD.Complexity

namespace Lemmata.PolyhedralPPAD.Superstring.BitCode.Poly

open Lemmata.PolyhedralPPAD.Complexity

theorem polyEntry : Poly (fun p : List QEnt × ℕ => entry p.1 p.2) := by
  unfold entry; fun_prop

@[fun_prop] theorem entryFn {α : Type} [Coded α] {f : α → List QEnt} {g : α → ℕ} (hf : Poly f)
    (hg : Poly g) : Poly (fun a => entry (f a) (g a)) := polyEntry.comp (hf.pair hg)

theorem polyTermStep : Poly (fun p : SSt × Term => termStep p.1 p.2) := by
  unfold termStep fracAdd; fun_prop

theorem polyTermFold : Poly (fun p : List Term × SSt => p.1.foldl termStep p.2) := by
  refine foldl polyTermStep (16 * Polynomial.X ^ 2 + 17 * Polynomial.X + 4) ?_
  intro Q st j
  obtain ⟨h1, h2⟩ := mx_foldl (Q.take j) st
  have h3 := bitSize_SSt ((Q.take j).foldl termStep st)
  rw [h1] at h3
  have hl : (Q.take j).length ≤ bitSize Q := by
    have := List.length_take_le' j Q; have := length_le_bitSize Q; omega
  have hx : bitSize st.1 ≤ bitSize st := by
    rcases st with ⟨xs, P, N⟩; simp only [bitSize_prod]; omega
  have hm := mx_le_bitSize st
  simp only [bitSize_prod, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_ofNat, Polynomial.eval_X]
  set n := bitSize Q + bitSize st
  have hq : (Q.take j).length * (2 * bitSize st.1 + 1) ≤ n * (2 * n + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have he : 16 * n ^ 2 + 17 * n + 4 = n + 8 * (n + n * (2 * n + 1)) + 4 := by ring
  rw [he]
  omega

@[fun_prop] theorem termFoldFn {α : Type} [Coded α] {f : α → List Term} {g : α → SSt} (hf : Poly f)
    (hg : Poly g) : Poly (fun a => (f a).foldl termStep (g a)) := polyTermFold.comp (hf.pair hg)

theorem polySignFin : Poly (fun p : (Fr × Fr) × Bool => signFin p.1.1 p.1.2 p.2) := by
  unfold signFin
  have hN1 : Poly (fun p : (Fr × Fr) × Bool => p.1.2.1) := fst.comp (snd.comp fst)
  have hN2 : Poly (fun p : (Fr × Fr) × Bool => p.1.2.2) := snd.comp (snd.comp fst)
  have hP1 : Poly (fun p : (Fr × Fr) × Bool => p.1.1.1) := fst.comp (fst.comp fst)
  have hP2 : Poly (fun p : (Fr × Fr) × Bool => p.1.1.2) := snd.comp (fst.comp fst)
  have hi : Poly (fun p : (Fr × Fr) × Bool => if p.2 then addB p.1.2.1 p.1.2.2 else p.1.2.1) :=
    Poly.ite snd (addBFn hN1 hN2) hN1
  exact gtBFn (mulBFn hP1 hN2) (mulBFn hi hP2)

theorem polySignQ : Poly (fun p : List QEnt × Query => signQ p.1 p.2) := by
  have hf : Poly (fun p : List QEnt × Query => p.2.1.foldl termStep (p.1, (fr0, fr0))) :=
    polyTermFold.comp ((fst.comp snd).pair (fst.pair (const (fr0, fr0))))
  have h := polySignFin.comp ((snd.comp hf).pair (snd.comp snd))
  have he : (fun p : List QEnt × Query => signQ p.1 p.2) =
      (fun p : (Fr × Fr) × Bool => signFin p.1.1 p.1.2 p.2) ∘
        (fun a => ((Prod.snd ∘ fun p : List QEnt × Query => p.2.1.foldl termStep (p.1, (fr0, fr0))) a,
          (Prod.snd ∘ Prod.snd) a)) := by
    funext p; rfl
  rw [he]; exact h

theorem signQFn {α : Type} [Coded α] {f : α → List QEnt} {g : α → Query} (hf : Poly f)
    (hg : Poly g) : Poly (fun a => signQ (f a) (g a)) := by
  have h := polySignQ.comp (hf.pair hg)
  exact h

/-- **The table decoder is polynomial time** in the encoded length of (table, witness). -/
theorem polyTabDec : Poly tabDec := by
  unfold tabDec
  have hrow : Poly (fun c : (List Row × List QEnt) × Row =>
      c.2.all (fun qe => decide (signQ c.1.2 qe.1 = qe.2))) :=
    allFn (p := fun d : ((List Row × List QEnt) × Row) × (Query × Bool) =>
      decide (signQ d.1.1.2 d.2.1 = d.2.2))
      (eqFn (signQFn (snd.comp (fst.comp fst)) (fst.comp snd)) (snd.comp snd)) snd
  exact mapFn hrow fst

end Lemmata.PolyhedralPPAD.Superstring.BitCode.Poly
