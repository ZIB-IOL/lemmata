module

public import Lemmata.PolyhedralPPAD.Complexity.PDData
public import Lemmata.PolyhedralPPAD.Complexity.PDSignCirc
public import Lemmata.PolyhedralPPAD.Complexity.WeakCircPG
public import Lemmata.PolyhedralPPAD.Complexity.GF2Cost
public import Lemmata.PolyhedralPPAD.Complexity.SignTable
public import Lemmata.PolyhedralPPAD.Complexity.EnumLk

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Repair decoder, part 1: signed binary words and integer matrix arithmetic

Signed words `Word = (pos, neg)` over little-endian bits (`val`, exact `val_add`, `val_mul`,
`val_sum`; widths `width_add`, `width_mul`, `width_sum`; `Poly` closure lemmas), nonnegative
binary extraction (`lowBits`, `fracW`), list matrices `Mat` with `Rep A M` (represents an integer
`Matrix`) and width bounds `Fits`, the integer Faddeev–LeVerrier style recurrence `calcP`
(`rep_calcP`, `fits_calcP`, `size_calcP`, **`poly_calc`** by a capped iteration), last-index
selection `choose` (`choose_eq`, `poly_choose`), and the terminal coefficient/matrix
(`val_coeff`, **`rep_terminal`**).
-/

namespace Lemmata.PolyhedralPPAD.PDDec

open Superstring.BitCode Superstring.BitCode.Poly Complexity Circ

/-! A signed word represents the difference of two little-endian natural numbers.
Keep the fixed factor on the left in `wmul`. This gives additive growth in the
right factor even when the positive and negative parts nearly cancel. -/

abbrev Word := List Bool × List Bool
def val (x : Word) : ℤ := (bv x.1 : ℤ) - bv x.2
def width (x : Word) : ℕ := max x.1.length x.2.length
def zw : Word := ([], [])
def natW (n : ℕ) : Word := (bitsL n n, [])
def intW (z : ℤ) : Word :=
  let v := bitsL z.natAbs z.natAbs
  if decide (z < 0) then ([], v) else (v, [])
def wneg (x : Word) : Word := (x.2, x.1)
def wadd (x y : Word) : Word := (addB x.1 y.1, addB x.2 y.2)
def wmul (x y : Word) : Word :=
  (addB (mulB x.1 y.1) (mulB x.2 y.2), addB (mulB x.1 y.2) (mulB x.2 y.1))
def wpos (x : Word) : Bool := gtB x.1 x.2
def wnz (x : Word) : Bool := wpos x || wpos (wneg x)
def wsum (xs : List Word) : Word := xs.foldl wadd zw

@[simp] theorem val_zw : val zw = 0 := by simp [val, zw]
@[simp] theorem val_natW (n : ℕ) : val (natW n) = n := by
  simp [val, natW, bv_bitsL, Nat.mod_eq_of_lt Nat.lt_two_pow_self]
@[simp] theorem val_intW (z : ℤ) : val (intW z) = z := by
  by_cases h : z < 0
  · simp [intW, h, val, bv_bitsL, Nat.mod_eq_of_lt Nat.lt_two_pow_self, abs_of_neg h]
  · simp [intW, h, val, bv_bitsL, Nat.mod_eq_of_lt Nat.lt_two_pow_self, abs_of_nonneg (le_of_not_gt h)]
@[simp] theorem val_neg (x : Word) : val (wneg x) = -val x := by simp [wneg, val]
@[simp] theorem val_add (x y : Word) : val (wadd x y) = val x + val y := by
  simp only [wadd, val, bv_addB, Nat.cast_add]; ring
@[simp] theorem val_mul (x y : Word) : val (wmul x y) = val x * val y := by
  simp only [wmul, val, bv_addB, bv_mulB, Nat.cast_add, Nat.cast_mul]; ring
@[simp] theorem wpos_iff (x : Word) : wpos x = true ↔ 0 < val x := by
  simp [wpos, gtB_eq, val]
@[simp] theorem wnz_iff (x : Word) : wnz x = true ↔ val x ≠ 0 := by
  simp only [wnz, Bool.or_eq_true, wpos_iff, val_neg]; omega
lemma val_fold (xs : List Word) (x : Word) :
    val (xs.foldl wadd x) = val x + (xs.map val).sum := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih => rw [List.foldl_cons, ih, val_add]; simp [add_assoc]
@[simp] theorem val_sum (xs : List Word) : val (wsum xs) = (xs.map val).sum := by
  simp only [wsum, val_fold, val_zw, zero_add]
theorem val_range (p : ℕ) (f : ℕ → Word) :
    val (wsum ((List.range p).map f)) = ∑ i : Fin p, val (f i.val) := by
  rw [val_sum, List.map_map, Fin.sum_univ_eq_sum_range (fun i => val (f i)) p,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  rfl

theorem width_size (x : Word) : width x ≤ bitSize x ∧ bitSize x ≤ 4 * width x + 2 := by
  rcases x with ⟨a,b⟩
  simp only [width, bitSize_prod, bitSize_bools]; omega
@[simp] theorem width_zw : width zw = 0 := rfl
@[simp] theorem width_natW (k : ℕ) : width (natW k) = k := by simp [width, natW, bitsL]
@[simp] theorem width_neg (x : Word) : width (wneg x) = width x := by simp [wneg, width, max_comm]
theorem width_add (x y : Word) : width (wadd x y) ≤ max (width x) (width y) + 1 := by
  simp only [width, wadd, length_addB]; omega
theorem width_mul (x y : Word) : width (wmul x y) ≤ 2 * width x + width y + 1 := by
  have ha := length_mulB x.1 y.1
  have hb := length_mulB x.2 y.2
  have hc := length_mulB x.1 y.2
  have hd := length_mulB x.2 y.1
  simp only [width, wmul, length_addB]; omega
lemma width_fold (xs : List Word) (x : Word) {b : ℕ} (h : ∀ y ∈ xs, width y ≤ b) :
    width (xs.foldl wadd x) ≤ max b (width x) + xs.length := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons, List.length_cons]
    have := ih (wadd x y) (fun u hu => h u (List.mem_cons_of_mem _ hu))
    have := width_add x y
    have := h y List.mem_cons_self
    omega
theorem width_sum (xs : List Word) {b : ℕ} (h : ∀ y ∈ xs, width y ≤ b) :
    width (wsum xs) ≤ b + xs.length := by simpa [wsum] using width_fold xs zw h

variable {α : Type} [Coded α]
@[fun_prop] theorem poly_natW {f : α → ℕ} (hf : Poly f) : Poly (fun a => natW (f a)) := by
  unfold natW; fun_prop
@[fun_prop] theorem poly_intW {f : α → ℤ} (hf : Poly f) : Poly (fun a => intW (f a)) := by
  unfold intW; fun_prop
@[fun_prop] theorem poly_neg {f : α → Word} (hf : Poly f) : Poly (fun a => wneg (f a)) := by
  unfold wneg; fun_prop
@[fun_prop] theorem poly_add {f g : α → Word} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => wadd (f a) (g a)) := by unfold wadd; fun_prop
@[fun_prop] theorem poly_mul {f g : α → Word} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => wmul (f a) (g a)) := by unfold wmul; fun_prop
@[fun_prop] theorem poly_pos {f : α → Word} (hf : Poly f) : Poly (fun a => wpos (f a)) := by
  unfold wpos; fun_prop
@[fun_prop] theorem poly_nz {f : α → Word} (hf : Poly f) : Poly (fun a => wnz (f a)) := by
  unfold wnz; fun_prop
theorem poly_wsum : Poly wsum := by
  have hf := foldl_additive (f := wadd) (by fun_prop) (Polynomial.X + 2) (by
    rintro ⟨a,b⟩ ⟨c,d⟩
    simp only [bitSize_prod, bitSize_bools, wadd, length_addB,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]; omega)
  exact hf.comp (Poly.id.pair (const zw))
@[fun_prop] theorem poly_sum {f : α → List Word} (hf : Poly f) :
    Poly (fun a => wsum (f a)) := poly_wsum.comp hf

/-! Binary extraction is only needed for nonnegative integers. -/

def powBits (k : ℕ) : List Bool := padB [] k ++ [true]
theorem bv_powBits (k : ℕ) : bv (powBits k) = 2 ^ k := by
  simp only [powBits, padB_nil]
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih, pow_succ, Nat.mul_comm]
@[fun_prop] theorem poly_powBits {k : α → ℕ} (hk : Poly k) :
    Poly (fun a => powBits (k a)) :=
  Poly.append.comp ((EnumLk.poly_padB.comp ((const []).pair hk)).pair (const [true]))

lemma bv_flip (xs : List Bool) :
    bv xs + bv (xs.map Bool.not) + 1 = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [List.map_cons, bv_cons, List.length_cons, pow_succ, Bool.not_false,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Add the complement and one, discarding the carry. -/
def lowBits (x : Word) : List Bool :=
  let w := width x
  (addB (addB x.1 ((padB x.2 w).map Bool.not)) [true]).take w

theorem lowBits_ok (x : Word) (h : 0 ≤ val x) : (bv (lowBits x) : ℤ) = val x := by
  have ha : bv x.1 < 2 ^ width x :=
    lt_of_lt_of_le (bv_lt x.1) (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hb := bv_flip (padB x.2 (width x))
  rw [length_padB, bv_padB x.2 (width x) (le_max_right _ _)] at hb
  unfold val at h ⊢
  have hc : bv x.1 + bv ((padB x.2 (width x)).map Bool.not) + bv [true] =
      bv x.1 - bv x.2 + 2 ^ width x := by rw [show bv [true] = 1 from rfl]; omega
  unfold lowBits
  rw [GF2.bv_take, bv_addB, bv_addB, hc, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

theorem poly_lowBits : Poly lowBits := by
  have hw : Poly width := Poly.max.comp ((Poly.length.comp fst).pair (Poly.length.comp snd))
  have hb : Poly (fun x : Word => padB x.2 (width x)) := EnumLk.poly_padB.comp (snd.pair hw)
  have hc : Poly (fun x : Word => (padB x.2 (width x)).map Bool.not) :=
    (Superstring.BitCode.Poly.map Poly.not).comp hb
  exact Poly.take.comp (hw.pair (addBFn (addBFn fst hc) (const [true])))

def fracW (x y : Word) : QEnt := ((false, lowBits x), lowBits y)
theorem fracW_ok (x y : Word) (hx : 0 ≤ val x) (hy : 0 ≤ val y) :
    qval (fracW x y) = (val x : ℚ) / val y := by
  rw [← lowBits_ok _ hx, ← lowBits_ok _ hy]
  simp [qval, fracW]
@[fun_prop] theorem poly_fracW {x y : α → Word} (hx : Poly x) (hy : Poly y) :
    Poly (fun a => fracW (x a) (y a)) :=
  ((const false).pair (poly_lowBits.comp hx)).pair (poly_lowBits.comp hy)

/-! Rectangular matrices. Indexing outside a list returns zero. -/

abbrev Mat := List (List Word)
def entry (A : Mat) (i j : ℕ) : Word := ((A[i]?.getD [])[j]?).getD zw
def table (m n : ℕ) (f : ℕ → ℕ → Word) : Mat :=
  (List.range m).map fun i => (List.range n).map fun j => f i j
def Fits (A : Mat) (b : ℕ) : Prop := ∀ i j, width (entry A i j) ≤ b
def Rep {m n : ℕ} (A : Mat) (M : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∀ (i : Fin m) (j : Fin n), val (entry A i.val j.val) = M i j

variable {m n p : ℕ}

lemma entry_table (f : ℕ → ℕ → Word) {i j : ℕ} (hi : i < m) (hj : j < n) :
    entry (table m n f) i j = f i j := by
  simp [entry, table, List.getElem?_range hi, List.getElem?_range hj]

lemma fits_size (A : Mat) : Fits A (bitSize A) := by
  intro i j
  unfold entry
  by_cases hi : i < A.length
  · rw [List.getElem?_eq_getElem hi, Option.getD_some]
    by_cases hj : j < A[i].length
    · rw [List.getElem?_eq_getElem hj, Option.getD_some]
      exact (width_size _).1.trans ((bitSize_mem (List.getElem_mem hj)).trans
        (bitSize_mem (List.getElem_mem hi)))
    · simp [List.getElem?_eq_none (Nat.le_of_not_gt hj), width_zw]
  · simp [List.getElem?_eq_none (Nat.le_of_not_gt hi), width_zw]

lemma fits_table {b : ℕ} {f : ℕ → ℕ → Word}
    (h : ∀ i < m, ∀ j < n, width (f i j) ≤ b) : Fits (table m n f) b := by
  intro i j
  by_cases hi : i < m
  · by_cases hj : j < n
    · rw [entry_table _ hi hj]; exact h i hi j hj
    · simp [entry, table, List.getElem?_range hi, List.getElem?_eq_none (show
        (List.range n).length ≤ j by simpa using Nat.le_of_not_gt hj)]
  · simp [entry, table, List.getElem?_eq_none (show
      (List.range m).length ≤ i by simpa using Nat.le_of_not_gt hi)]

def budget (m n b : ℕ) : ℕ := 1 + m * (1 + n * (4 * b + 2 + 1) + 1)
theorem size_table {b : ℕ} {f : ℕ → ℕ → Word}
    (h : Fits (table m n f) b) : bitSize (table m n f) ≤ budget m n b := by
  unfold table budget
  have hm : (List.range m).length = m := List.length_range
  have hn : (List.range n).length = n := List.length_range
  conv_rhs => rw [← hm]
  apply Superstring.BitCode.bitSize_map_le
  intro i hi
  conv_rhs => rw [← hn]
  apply Superstring.BitCode.bitSize_map_le
  intro j hj
  have ht := h i j
  rw [entry_table _ (List.mem_range.mp hi) (List.mem_range.mp hj)] at ht
  exact (width_size _).2.trans (by omega)

@[fun_prop] theorem poly_entry {A : α → Mat} {i j : α → ℕ}
    (hA : Poly A) (hi : Poly i) (hj : Poly j) :
    Poly (fun q => entry (A q) (i q) (j q)) := getDFn zw (getDFn [] hA hi) hj

theorem poly_table {m n : α → ℕ} {f : α → ℕ → ℕ → Word}
    (hm : Poly m) (hn : Poly n) (hf : Poly (fun q : (α × ℕ) × ℕ => f q.1.1 q.1.2 q.2)) :
    Poly (fun a => table (m a) (n a) (f a)) := by
  exact mapFn (f := fun q : α × ℕ => (List.range (n q.1)).map (f q.1 q.2))
    (mapFn hf (Poly.range.comp (hn.comp fst))) (Poly.range.comp hm)

theorem poly_rangesum {n : α → ℕ} {f : α → ℕ → Word}
    (hn : Poly n) (hf : Poly (fun q : α × ℕ => f q.1 q.2)) :
    Poly (fun a => wsum ((List.range (n a)).map (f a))) :=
  poly_wsum.comp (mapFn hf (Poly.range.comp hn))

/-! Each recursive step computes the matrix product, trace and update over integers. -/

open Recurrence Matrix

def ident (p : ℕ) : Mat :=
  table p p (fun i j => if decide (i = j) then natW 1 else zw)
def prodM (m p n : ℕ) (A B : Mat) : Mat :=
  table m n fun i j => wsum ((List.range p).map (fun k => wmul (entry A i k) (entry B k j)))
def trW (p : ℕ) (A : Mat) : Word := wsum ((List.range p).map (fun i => entry A i i))
def stepP (p k : ℕ) (G P : Mat) : Mat :=
  let T := prodM p p p G P
  let a := trW p T
  table p p fun i j =>
    wadd (if decide (i = j) then a else zw) (wneg (wmul (natW (k+1)) (entry T i j)))

theorem rep_ident (p : ℕ) : Rep (ident p) (1 : Matrix (Fin p) (Fin p) ℤ) := by
  intro i j
  unfold ident
  rw [entry_table _ i.isLt j.isLt, Matrix.one_apply]
  by_cases h : i = j
  · subst j; simp
  · simp [h, show i.val ≠ j.val from fun he => h (Fin.ext he)]

theorem rep_prod {A B : Mat} {M : Matrix (Fin m) (Fin p) ℤ} {N : Matrix (Fin p) (Fin n) ℤ}
    (hA : Rep A M) (hB : Rep B N) : Rep (prodM m p n A B) (M * N) := by
  intro i j
  unfold prodM
  rw [entry_table _ i.isLt j.isLt, val_range, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [val_mul, hA i k, hB k j]

theorem val_trW {A : Mat} {M : Matrix (Fin p) (Fin p) ℤ} (hA : Rep A M) :
    val (trW p A) = trace M := by
  rw [trW, val_range]
  exact Finset.sum_congr rfl fun i _ => hA i i

theorem rep_step {A B : Mat} {M : Matrix (Fin p) (Fin p) ℤ} (k : ℕ)
    (hA : Rep A M) (hB : Rep B (PZ M k)) : Rep (stepP p k A B) (PZ M (k+1)) := by
  intro i j
  have ht := rep_prod hA hB
  simp only [stepP, entry_table _ i.isLt j.isLt, val_add, val_neg, val_mul, val_natW,
    ht i j, PZ, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : i = j
  · subst j; simp [val_trW ht, sub_eq_add_neg]
  · simp [h, show i.val ≠ j.val from fun he => h (Fin.ext he)]

lemma width_range (p b : ℕ) (f : ℕ → Word) (h : ∀ i < p, width (f i) ≤ b) :
    width (wsum ((List.range p).map f)) ≤ b + p := by
  have hb : ∀ x ∈ (List.range p).map f, width x ≤ b := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact h i (List.mem_range.mp hi)
  simpa only [List.length_map, List.length_range] using width_sum _ hb

theorem fits_prod {A B : Mat} {g b : ℕ} (hA : Fits A g) (hB : Fits B b) :
    Fits (prodM m p n A B) (2 * g + b + 1 + p) := by
  refine fits_table (fun i _ j _ => width_range p _ _ fun k _ => ?_)
  have ha := hA i k
  have hb := hB k j
  exact (width_mul _ _).trans (by omega)

def inc (p g k : ℕ) : ℕ := 2 * g + 2 * p + 2 * k + 5

theorem fits_step {A B : Mat} {g b k : ℕ} (hA : Fits A g) (hB : Fits B b) :
    Fits (stepP p k A B) (b + inc p g k) := by
  have ht : Fits (prodM p p p A B) (2 * g + b + 1 + p) := fits_prod hA hB
  have hw : width (trW p (prodM p p p A B)) ≤ 2 * g + b + 1 + p + p :=
    width_range _ _ _ (fun i _ => ht i i)
  apply fits_table
  intro i hi j hj
  apply (width_add _ _).trans
  rw [width_neg]
  have hm := width_mul (natW (k+1)) (entry (prodM p p p A B) i j)
  rw [width_natW] at hm
  have he := ht i j
  unfold inc
  split
  · omega
  · rw [width_zw]; omega

@[fun_prop] theorem poly_ident {p : α → ℕ} (hp : Poly p) : Poly fun a => ident (p a) := by
  apply poly_table (f := fun _ i j => if decide (i = j) then natW 1 else zw) hp hp
  fun_prop
@[fun_prop] theorem poly_prodM {m p n : α → ℕ} {A B : α → Mat}
    (hm : Poly m) (hp : Poly p) (hn : Poly n) (hA : Poly A) (hB : Poly B) :
    Poly fun a => prodM (m a) (p a) (n a) (A a) (B a) := by
  refine poly_table (f := fun a i j => wsum ((List.range (p a)).map
    (fun k => wmul (entry (A a) i k) (entry (B a) k j)))) hm hn ?_
  exact poly_rangesum (f := fun q : (α × ℕ) × ℕ => fun k =>
    wmul (entry (A q.1.1) q.1.2 k) (entry (B q.1.1) k q.2))
    (hp.comp (fst.comp fst)) (by fun_prop)
@[fun_prop] theorem poly_trW {p : α → ℕ} {A : α → Mat} (hp : Poly p) (hA : Poly A) :
    Poly fun a => trW (p a) (A a) :=
  poly_rangesum (f := fun a i => entry (A a) i i) hp (by fun_prop)
@[fun_prop] theorem poly_stepP {p k : α → ℕ} {G P : α → Mat}
    (hp : Poly p) (hk : Poly k) (hG : Poly G) (hP : Poly P) :
    Poly fun a => stepP (p a) (k a) (G a) (P a) := by
  let T := fun a => prodM (p a) (p a) (p a) (G a) (P a)
  have ht : Poly T := poly_prodM hp hp hp hG hP
  apply poly_table (f := fun a i j => wadd (if decide (i = j) then trW (p a) (T a) else zw)
    (wneg (wmul (natW (k a+1)) (entry (T a) i j)))) hp hp
  fun_prop

/-! The loop has one counter and one evolving matrix. The explicit cap
also makes the run time polynomial for malformed encodings. -/

def calcP (p : ℕ) (G : Mat) : ℕ → Mat
  | 0 => ident p
  | k+1 => stepP p k G (calcP p G k)

theorem rep_calcP {A : Mat} {M : Matrix (Fin p) (Fin p) ℤ} (h : Rep A M) (k : ℕ) :
    Rep (calcP p A k) (PZ M k) := by
  induction k with
  | zero => exact rep_ident _
  | succ k ih => exact rep_step k h ih

def maxWidth (p g k : ℕ) : ℕ := 1 + k * inc p g k
theorem fits_calcP (p : ℕ) (A : Mat) {k j : ℕ} (hj : j ≤ k) :
    Fits (calcP p A j) (maxWidth p (bitSize A) k) := by
  suffices hh : Fits (calcP p A j) (1 + j * inc p (bitSize A) k) from
    fun i l => (hh i l).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _)
  induction j with
  | zero =>
    simp only [calcP, zero_mul, add_zero, ident]
    apply fits_table
    intro i _ j _
    split <;> simp
  | succ j ih =>
    have h := fits_step (p := p) (k := j) (fits_size A) (ih (by omega))
    intro i l
    apply (h i l).trans
    rw [Nat.succ_mul]
    unfold inc
    omega

theorem size_calcP (p : ℕ) (A : Mat) {k j : ℕ} (hj : j ≤ k) :
    bitSize (calcP p A j) ≤ budget p p (maxWidth p (bitSize A) k) := by
  have h := fits_calcP p A hj
  cases j with
  | zero => exact size_table (f := fun i j => if decide (i = j) then natW 1 else zw) h
  | succ j =>
    simp only [calcP, stepP] at h ⊢
    exact size_table h

abbrev State := ℕ × Mat × ℕ × Mat
def advance (q : State) : State :=
  (q.1, q.2.1, q.2.2.1 + 1, stepP q.1 q.2.2.1 q.2.1 q.2.2.2)
theorem iterate_adv (p : ℕ) (A : Mat) (k : ℕ) :
    advance^[k] (p, A, 0, ident p) = (p, A, k, calcP p A k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

def cap (p : ℕ) (A : Mat) (k : ℕ) : ℕ :=
  p + 1 + (bitSize A + (k + 1 + budget p p (maxWidth p (bitSize A) k)))
theorem advance_size (p : ℕ) (A : Mat) (k j : ℕ) (hj : j ≤ k) :
    bitSize (advance^[j] (p, A, 0, ident p)) ≤ cap p A k := by
  have := size_calcP p A hj
  rw [iterate_adv]
  simp only [cap, bitSize_prod, bitSize_nat]; omega

theorem poly_advance : Poly advance := by unfold advance; fun_prop

theorem poly_calc : Poly (fun q : ℕ × Mat × ℕ => calcP q.1 q.2.1 q.2.2) := by
  have hsize : Poly (fun q : ℕ × Mat × ℕ => bitSize q.2.1) := Poly.size.comp (fst.comp snd)
  have hc : Poly (fun q : ℕ × Mat × ℕ => cap q.1 q.2.1 q.2.2) := by
    unfold cap budget maxWidth inc
    fun_prop
  have hi : Poly (fun q : ℕ × Mat × ℕ =>
      ((q.2.2, cap q.1 q.2.1 q.2.2, q.1, q.2.1, 0, ident q.1) : ℕ × ℕ × State)) := by
    fun_prop
  have hh := (Poly.cappedIterate poly_advance).comp hi
  convert snd.comp (snd.comp (snd.comp hh)) using 1
  funext q
  simp only [Function.comp_def, iterate_cappedStep_eq advance q.2.2 (cap q.1 q.2.1 q.2.2)
    (q.1, q.2.1, 0, ident q.1) (fun j _ hj => advance_size q.1 q.2.1 q.2.2 j hj), iterate_adv]

@[fun_prop] theorem poly_calcP {p k : α → ℕ} {G : α → Mat}
    (hp : Poly p) (hG : Poly G) (hk : Poly k) :
    Poly fun a => calcP (p a) (G a) (k a) := poly_calc.comp (hp.pair (hG.pair hk))

/-! Select the last successful index using a bounded scan. This works
both for the recurrence coefficient and for the empty residual window. -/

def keep (k : ℕ) (x : Bool × ℕ) : ℕ := if x.1 then x.2 else k
def choose (n : ℕ) (f : ℕ → Bool) : ℕ :=
  ((List.range (n+1)).map fun i => (f i, i)).foldl keep 0

theorem choose_eq {n : ℕ} (f : ℕ → Bool) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ i ≤ n, f i = true ↔ P i) : choose n f = Nat.findGreatest P n := by
  induction n with
  | zero => simp [choose, List.range_succ, keep]
  | succ n ih =>
    rw [Nat.findGreatest_succ]
    have w := ih (fun i hi => h i (by omega))
    unfold choose at w ⊢
    rw [List.range_succ, List.map_append, List.foldl_append, w]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, keep, h _ le_rfl]

theorem poly_choose {n : α → ℕ} {f : α → ℕ → Bool}
    (hn : Poly n) (hf : Poly (fun q : α × ℕ => f q.1 q.2)) :
    Poly (fun a => choose (n a) (f a)) := by
  have hk : Poly (fun q : ℕ × Bool × ℕ => keep q.1 q.2) := by unfold keep; fun_prop
  have hl := foldl_additive (f := keep) hk Polynomial.X (by
    rintro a ⟨b,i⟩
    simp only [keep, Polynomial.eval_X, bitSize_prod]
    split <;> omega)
  have ht := mapFn (f := fun q : α × ℕ => (f q.1 q.2, q.2))
    (hf.pair snd) (xs := fun a => List.range (n a+1)) (by fun_prop)
  exact hl.comp (ht.pair (const 0))

def coeff (p : ℕ) (G : Mat) (k : ℕ) : Word :=
  if decide (k = 0) then natW 1 else trW p (prodM p p p G (calcP p G (k-1)))
def terminal (p : ℕ) (G : Mat) : Mat :=
  calcP p G (choose p fun k => wnz (coeff p G k))

theorem val_coeff {A : Mat} {M : Matrix (Fin p) (Fin p) ℤ} (h : Rep A M) (k : ℕ) :
    val (coeff p A k) = aZ M k := by
  cases k with
  | zero => simp [coeff, aZ]
  | succ k =>
    simp only [coeff, Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte,
      Nat.succ_sub_one, aZ]
    exact val_trW (rep_prod h (rep_calcP h k))

theorem rep_terminal {A : Mat} {M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ} (h : Rep A M) :
    Rep (terminal (n+1) A) (PZ M (Repair.lastIdx M)) := by
  unfold terminal Repair.lastIdx
  rw [choose_eq _ (fun k => aZ M k ≠ 0) (by intro i _; rw [wnz_iff, val_coeff h])]
  exact rep_calcP h _

@[fun_prop] theorem poly_coeff {p k : α → ℕ} {G : α → Mat}
    (hp : Poly p) (hG : Poly G) (hk : Poly k) :
    Poly (fun a => coeff (p a) (G a) (k a)) := by unfold coeff; fun_prop
@[fun_prop] theorem poly_terminal {p : α → ℕ} {G : α → Mat}
    (hp : Poly p) (hG : Poly G) : Poly (fun a => terminal (p a) (G a)) := by
  exact poly_calcP hp hG (poly_choose (f := fun a k => wnz (coeff (p a) (G a) k)) hp (by fun_prop))

end Lemmata.PolyhedralPPAD.PDDec
