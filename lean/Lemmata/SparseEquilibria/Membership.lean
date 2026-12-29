module

public import Lemmata.PolyhedralPPAD.Complexity.Exact.OnCode

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Membership for sparse coarse and correlated equilibria, in all four answer formats

Use the paper's rational linear VI membership with the product of two simplices.
The two off-diagonal blocks of the field are A and Bᵀ. Each randomized
recommendation-dependent deviation from a product law changes just one marginal.
Thus the two unilateral gains are bounded by the unnormalized VI gap.
Use normalized tolerance 1 / (2 n N^c), where N is the bit-stack input size,
c is any fixed natural exponent and n is the number of actions on each side.

No appeal to exact Nash computation is needed. The output maps give one rational
weighted product, T copies for a uniform mixture, and a rational product table
of real nonnegative and ordinary rank at most T. This establishes the membership
directions of thm:cce and cor:sparsece. It makes no claim about the reductions
in the reverse direction or about recognizing arbitrary nonnegative-rank inputs.

The manuscript's membership argument computes an exact Nash equilibrium; here an approximate
product equilibrium from `PaperMembership.prop_membership` suffices, at every fixed exponent
`c`. Checking arbitrary answers (rank, nonnegative rank, CE inequalities) is not formalized.
-/

open Lemmata.PolyhedralPPAD Lemmata.PolyhedralPPAD.Exact
namespace Lemmata.SparseEquilibria.SparseVI

open Superstring.BitCode Superstring.BitCode.Poly Complexity Finset
open PaperMembership PDDec PDColour
variable {α : Type} [Coded α] {n t : ℕ}
abbrev Actions (n : ℕ) := Fin n → ℝ
abbrev Pay (n : ℕ) := Matrix (Fin n) (Fin n) ℚ
abbrev Law (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

open Coding (IsProb)
open scoped Matrix

def admissible (A B : Pay n) : Prop :=
  0 < n ∧ (∀ i j, A i j ∈ Set.Icc (0:ℚ) 1) ∧ (∀ i j, B i j ∈ Set.Icc (0:ℚ) 1)

def Joint (π : Law n) : Prop := (∀ i j, 0 ≤ π i j) ∧ ∑ i, ∑ j, π i j = 1

def product (p q : Actions n) : Law n := Matrix.vecMulVec p q
def pureAct (i : Fin n) : Actions n := fun j => if i = j then 1 else 0
noncomputable def rowMarg (π : Law n) (i : Fin n) : ℝ := ∑ j, π i j
noncomputable def colMarg (π : Law n) (j : Fin n) : ℝ := ∑ i, π i j

lemma product_apply (p q : Actions n) (i j : Fin n) : product p q i j = p i * q j := rfl
lemma product_ok {p q : Actions n} (hp : IsProb p) (hq : IsProb q) :
    Joint (product p q) := by
  refine ⟨fun i j => mul_nonneg (hp.1 i) (hq.1 j), ?_⟩
  simp only [product_apply, ← mul_sum, hq.2, mul_one, hp.2]
lemma pure_ok (i : Fin n) : IsProb (pureAct i) :=
  ⟨fun j => by simp [pureAct]; split <;> norm_num, by simp [pureAct]⟩

noncomputable def utility (A : Pay n) (π : Law n) : ℝ :=
  ∑ i, ∑ j, π i j * (A i j : ℝ)

/-- D i k is the conditional probability of changing recommendation i to action k. -/
def Rule (D : Law n) : Prop := ∀ i, IsProb (D i)
noncomputable def play (D : Law n) (π : Law n) : Law n := Dᵀ * π
noncomputable def mix (D : Law n) (p : Actions n) (k : Fin n) : ℝ := ∑ i, D i k * p i

theorem mix_ok {D : Law n} {p : Actions n} (hD : Rule D) (hp : IsProb p) :
    IsProb (mix D p) := by
  constructor
  · intro j; exact sum_nonneg fun i _ => mul_nonneg ((hD i).1 j) (hp.1 i)
  · unfold mix
    rw [sum_comm]
    simp only [← sum_mul, (hD _).2, one_mul, hp.2]

theorem play_product (D : Law n) (p q : Actions n) :
    play D (product p q) = product (mix D p) q := by
  ext i j
  simp only [play, Matrix.mul_apply, Matrix.transpose_apply, product_apply, mix, sum_mul, mul_assoc]

theorem transpose_product (p q : Actions n) : (product p q)ᵀ = product q p := by
  ext i j; simp [product_apply, mul_comm]

def CCE (A B : Pay n) (π : Law n) (ε : ℝ) : Prop :=
  Joint π ∧
  (∀ i, utility A (product (pureAct i) (colMarg π)) - utility A π ≤ ε) ∧
  (∀ j, utility B (product (rowMarg π) (pureAct j)) - utility B π ≤ ε)

def CE (A B : Pay n) (π : Law n) (ε : ℝ) : Prop :=
  Joint π ∧
  (∀ D, Rule D → utility A (play D π) - utility A π ≤ ε) ∧
  (∀ D, Rule D → utility B (play D πᵀ)ᵀ - utility B π ≤ ε)

theorem ce_cce {A B : Pay n} {π : Law n} {ε : ℝ} (h : CE A B π ε) : CCE A B π ε := by
  let d (i : Fin n) : Law n := Matrix.of fun _ => pureAct i
  have hd (i : Fin n) : Rule (d i) := fun _ => pure_ok i
  have he (σ : Law n) (i : Fin n) : play (d i) σ = product (pureAct i) (colMarg σ) := by
    ext j k
    simp only [play, Matrix.mul_apply, Matrix.transpose_apply, d, Matrix.of_apply, product_apply,
      colMarg, mul_sum]
  refine ⟨h.1, fun i => ?_, fun j => ?_⟩
  · simpa only [he] using h.2.1 (d i) (hd i)
  · have hh := h.2.2 (d j) (hd j)
    rw [he, transpose_product] at hh
    exact hh

/-! Encode a pair of probability vectors by 2n nonnegativity constraints and two sum equations. -/

def fstP (x : Actions (n+n)) : Actions n := fun i => x (Fin.castAdd n i)
def sndP (x : Actions (n+n)) : Actions n := fun i => x (Fin.natAdd n i)

def negRow (i j : ℕ) : ℚ := if i = j then -1 else 0
def eqRow (n i j : ℕ) : ℚ :=
  if j = n+n then -1 else if i = 0 then (if j < n then 1 else 0) else (if j < n then 0 else 1)

def leMat (n : ℕ) : Matrix (Fin (n+n)) (Fin (n+n+1)) ℚ :=
  Matrix.of fun i j => negRow i.val j.val
def eqMat (n : ℕ) : Matrix (Fin 2) (Fin (n+n+1)) ℚ :=
  Matrix.of fun i j => eqRow n i.val j.val
def pairSet (n : ℕ) := region (leMat n) (eqMat n)

lemma neg_eval (x : Actions (n+n)) (i : Fin (n+n)) :
    evalQ (leMat n i) x = -x i := by
  simp [evalQ, leMat, negRow, Nat.ne_of_lt i.isLt, Fin.val_inj, apply_ite Rat.cast, ite_mul]

lemma eq_eval (x : Actions (n+n)) (i : Fin 2) :
    evalQ (eqMat n i) x =
      (if i.val = 0 then ∑ j, fstP x j else ∑ j, sndP x j) - 1 := by
  by_cases hi : i = 0
  · simp [evalQ, eqMat, eqRow, Fin.sum_univ_add, hi, fstP,
      Nat.ne_of_lt, sub_eq_add_neg]
  · simp [evalQ, eqMat, eqRow, Fin.sum_univ_add, hi, sndP,
      Nat.ne_of_lt, sub_eq_add_neg]

theorem pair_iff {x : Actions (n+n)} : x ∈ pairSet n ↔ IsProb (fstP x) ∧ IsProb (sndP x) := by
  change ((∀ i, evalQ (leMat n i) x ≤ 0) ∧ (∀ i, evalQ (eqMat n i) x = 0)) ↔ _
  simp only [neg_eval, neg_nonpos, eq_eval, sub_eq_zero]
  constructor
  · rintro ⟨hn,h⟩
    exact ⟨⟨fun i => hn _,by simpa using h 0⟩, ⟨fun i => hn _,by simpa using h 1⟩⟩
  · rintro ⟨hp,hq⟩
    exact ⟨fun i => Fin.addCases (fun j => hp.1 j) (fun j => hq.1 j) i, fun _ => by simp [hp.2,hq.2]⟩

lemma pair_app {p q : Actions n} (hp : IsProb p) (hq : IsProb q) :
    Fin.append p q ∈ pairSet n := by
  rw [pair_iff]
  have hl : fstP (Fin.append p q) = p := funext fun i => Fin.append_left p q i
  have hr : sndP (Fin.append p q) = q := funext fun i => Fin.append_right p q i
  exact ⟨hl.symm ▸ hp, hr.symm ▸ hq⟩

lemma prob_le {p : Actions n} (hp : IsProb p) (i : Fin n) : p i ≤ 1 := by
  rw [← hp.2]
  exact single_le_sum (f := p) (fun j _ => hp.1 j) (mem_univ i)

theorem pair_box (n : ℕ) : pairSet n ⊆ cube (Fin (n+n)) := by
  intro x hx i
  obtain ⟨hp,hq⟩ := pair_iff.mp hx
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact ⟨hp.1 j, prob_le hp j⟩
  · exact ⟨hq.1 j, prob_le hq j⟩

theorem pair_nonempty (hn : 0 < n) : (pairSet n).Nonempty :=
  ⟨_, pair_app (pure_ok ⟨0,hn⟩) (pure_ok ⟨0,hn⟩)⟩

/-! The two off-diagonal blocks of the linear field are A and the transpose of B. -/

def bim (A B : Pay n) : Pay (n+n) :=
  Matrix.of <| Fin.append
    (fun i => Fin.append (fun _ : Fin n => 0) (fun j => A i j))
    (fun j => Fin.append (fun i => B i j) (fun _ : Fin n => 0))

noncomputable def cross (A : Pay n) (q : Actions n) (i : Fin n) : ℝ :=
  ∑ j, (A i j : ℝ) * q j

theorem field_left (A B : Pay n) (x : Actions (n+n)) (i : Fin n) :
    rows (fun k j => (bim A B k j : ℝ)) x (Fin.castAdd n i) = cross A (sndP x) i := by
  simp only [rows, dot, bim, cross, sndP, Fin.sum_univ_add, Matrix.of_apply,
    Fin.append_left, Fin.append_right, Rat.cast_zero, zero_mul, sum_const_zero, zero_add]

theorem field_right (A B : Pay n) (x : Actions (n+n)) (i : Fin n) :
    rows (fun k j => (bim A B k j : ℝ)) x (Fin.natAdd n i) = cross Bᵀ (fstP x) i := by
  simp only [rows, dot, bim, cross, fstP, Fin.sum_univ_add, Matrix.of_apply,
    Fin.append_left, Fin.append_right, Rat.cast_zero, zero_mul, sum_const_zero, add_zero,
    Matrix.transpose_apply]

lemma util_product (A : Pay n) (p q : Actions n) :
    utility A (product p q) = ∑ i, p i * cross A q i := by
  simp only [utility, product_apply, cross, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma util_transpose (B : Pay n) (p q : Actions n) :
    utility B (product p q) = utility Bᵀ (product q p) := by
  rw [utility, utility, sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    by simp only [Matrix.transpose_apply, product_apply]; ring

theorem gains (A B : Pay n) (x : Actions (n+n)) (p q : Actions n) :
    raw (bim A B) x (Fin.append p q) =
      (utility A (product p (sndP x)) - utility A (product (fstP x) (sndP x))) +
      (utility B (product (fstP x) q) - utility B (product (fstP x) (sndP x))) := by
  rw [raw, dot, Fin.sum_univ_add, util_transpose B _ q, util_transpose B _ (sndP x)]
  simp only [Pi.sub_apply, Fin.append_left, Fin.append_right, field_left, field_right,
    util_product, sub_mul, sum_sub_distrib, fstP, sndP]

theorem product_ce {A B : Pay n} {x : Actions (n+n)} {ρ ε : ℝ} (hn : 0 < n)
    (ht : ρ * (n+n : ℕ) ≤ ε) (hx : VI (pairSet n) (bim A B) ρ x) :
    CE A B (product (fstP x) (sndP x)) ε := by
  obtain ⟨hp,hq⟩ := pair_iff.mp hx.1
  have hh (p q : Actions n) (h1 : IsProb p) (h2 : IsProb q) :
      raw (bim A B) x (Fin.append p q) ≤ ε :=
    ((div_le_iff₀ (by positivity : 0 < ((n+n:ℕ) : ℝ))).mp
      (hx.2 _ (pair_app h1 h2))).trans ht
  refine ⟨product_ok hp hq, fun D hD => ?_, fun D hD => ?_⟩
  · have h := hh _ _ (mix_ok hD hp) hq
    rw [gains, sub_self, add_zero] at h
    rw [play_product]
    exact h
  · have h := hh _ _ hp (mix_ok hD hq)
    rw [gains, sub_self, zero_add] at h
    rw [transpose_product, play_product, transpose_product]
    exact h

/-! Encode a rational game as two dense row-major payoff tables with positive denominators. -/

abbrev Game := ℕ × List QEnt × List QEnt

def GameOK (g : Game) (A B : Pay n) : Prop :=
  g.1 = n ∧ QTable g.2.1 A ∧ QTable g.2.2 B ∧ admissible A B

lemma game_exists (A B : Pay n) (h : admissible A B) : ∃ g, GameOK g A B :=
  ⟨(n,tableQ A,tableQ B),rfl,tableQ_ok _,tableQ_ok _,h⟩

def bytes2 (m n : ℕ) (f : ℕ → ℕ → QEnt) : List QEnt :=
  ((List.range m).map fun i => (List.range n).map (f i)).flatten

theorem poly_bytes2 {m n : α → ℕ} {f : α → ℕ → ℕ → QEnt}
    (hm : Poly m) (hn : Poly n) (hf : Poly (fun q : (α × ℕ) × ℕ => f q.1.1 q.1.2 q.2)) :
    Poly (fun a => bytes2 (m a) (n a) (f a)) := by
  exact Poly.flatten.comp (mapFn (f := fun q : α × ℕ => (List.range (n q.1)).map (f q.1 q.2))
    (mapFn hf (Poly.range.comp (hn.comp fst))) (Poly.range.comp hm))

lemma bytes_length (m n : ℕ) (f : ℕ → ℕ → QEnt) :
    (bytes2 m n f).length = m*n := by
  simp [bytes2, List.length_flatten, Function.comp_def]

lemma bytes_lookup (m n : ℕ) (f : ℕ → ℕ → QEnt) (i j : ℕ) (hi : i < m) (hj : j < n) :
    (bytes2 m n f)[i*n+j]? = some (f i j) := by
  induction m with
  | zero => omega
  | succ m ih =>
    have he : bytes2 (m+1) n f = bytes2 m n f ++ (List.range n).map (f m) := by
      simp [bytes2, List.range_succ]
    rw [he]
    by_cases h : i < m
    · have hmul := Nat.mul_le_mul_right n (show i+1 ≤ m from h)
      rw [Nat.add_mul, one_mul] at hmul
      rw [List.getElem?_append_left (by rw [bytes_length]; omega)]
      exact ih h
    · have hm : i = m := by omega
      subst i
      rw [List.getElem?_append_right (by rw [bytes_length]; omega), bytes_length]
      simp [hj]

theorem table_of_bytes {m : ℕ} {M : Matrix (Fin m) (Fin n) ℚ} {f : ℕ → ℕ → QEnt}
    (hf : ∀ i : Fin m, ∀ j : Fin n,
      0 < bv (f i.val j.val).2 ∧ qval (f i.val j.val) = M i j) : QTable (bytes2 m n f) M := by
  refine ⟨bytes_length .., ?_, ?_⟩
  · intro q hq
    obtain ⟨r,hr,hq⟩ := List.mem_flatten.mp hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact (hf ⟨i,List.mem_range.mp hi⟩ ⟨j,List.mem_range.mp hj⟩).1
  · intro i j
    rw [bytes_lookup m n f i.val j.val i.isLt j.isLt, Option.getD_some]
    exact (hf i j).2

/-! Encode the explicit rational VI by row-major list operations. -/

def coeffNeg (i j : ℕ) : QEnt := if decide (i = j) then binaryRat (-1) else binaryRat 0

def coeffEq (n i j : ℕ) : QEnt :=
  if decide (j = n+n) then binaryRat (-1)
  else if decide (i = 0) then (if decide (j < n) then binaryRat 1 else binaryRat 0)
  else (if decide (j < n) then binaryRat 0 else binaryRat 1)

def leData (n : ℕ) := bytes2 (n+n) (n+n+1) coeffNeg
def eqData (n : ℕ) := bytes2 2 (n+n+1) (coeffEq n)

theorem leData_ok (n : ℕ) : QTable (leData n) (leMat n) := by
  apply table_of_bytes
  intro i j
  simp only [coeffNeg, decide_eq_true_eq, leMat, Matrix.of_apply, negRow]
  split <;> exact binaryRat_ok _

theorem eqData_ok (n : ℕ) : QTable (eqData n) (eqMat n) := by
  apply table_of_bytes
  intro i j
  simp only [coeffEq, decide_eq_true_eq, eqMat, Matrix.of_apply, eqRow]
  split_ifs <;> exact binaryRat_ok _

@[fun_prop] theorem poly_leData {n : α → ℕ} (hn : Poly n) : Poly (fun q => leData (n q)) := by
  exact poly_bytes2 (m := fun q => n q + n q) (n := fun q => n q + n q + 1)
    (f := fun _ => coeffNeg) (by fun_prop) (by fun_prop) (by unfold coeffNeg; fun_prop)

@[fun_prop] theorem poly_eqData {n : α → ℕ} (hn : Poly n) : Poly (fun q => eqData (n q)) := by
  exact poly_bytes2 (n := fun q => n q + n q + 1)
    (f := fun q => coeffEq (n q)) (const 2) (by fun_prop) (by unfold coeffEq; fun_prop)

def blockEntry (n : ℕ) (as bs : List QEnt) (i j : ℕ) : QEnt :=
  if decide (i < n) then
    if decide (j < n) then binaryRat 0 else as[i*n+(j-n)]?.getD defaultEntry
  else
    if decide (j < n) then bs[j*n+(i-n)]?.getD defaultEntry else binaryRat 0

def fieldData (n : ℕ) (as bs : List QEnt) := bytes2 (n+n) (n+n) (blockEntry n as bs)

lemma qtable_entry {as : List QEnt} {A : Pay n} (h : QTable as A) (i j : Fin n) :
    0 < bv (as[i.val*n+j.val]?.getD defaultEntry).2 ∧
    qval (as[i.val*n+j.val]?.getD defaultEntry) = A i j := by
  refine ⟨?_,h.2.2 i j⟩
  have hi : i.val*n + j.val < as.length := by
    rw [h.1]
    have hmul := Nat.mul_le_mul_right n (show i.val+1 ≤ n from i.isLt)
    rw [Nat.add_mul, one_mul] at hmul
    omega
  rw [List.getElem?_eq_getElem hi, Option.getD_some]
  exact h.2.1 _ (List.getElem_mem hi)

theorem fieldData_ok {as bs : List QEnt} {A B : Pay n} (ha : QTable as A) (hb : QTable bs B) :
    QTable (fieldData n as bs) (bim A B) := by
  apply table_of_bytes
  intro i j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simp only [blockEntry, Fin.val_castAdd, k.isLt, l.isLt, decide_true, ↓reduceIte,
        bim, Matrix.of_apply, Fin.append_left]
      exact binaryRat_ok _
    · simp only [blockEntry, Fin.val_castAdd, Fin.val_natAdd, k.isLt, decide_true,
        show ¬ n+l.val < n by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
        Nat.add_sub_cancel_left, bim, Matrix.of_apply, Fin.append_left, Fin.append_right]
      exact qtable_entry ha k l
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simp only [blockEntry, Fin.val_castAdd, Fin.val_natAdd, l.isLt, decide_true,
        show ¬ n+k.val < n by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
        Nat.add_sub_cancel_left, bim, Matrix.of_apply, Fin.append_left, Fin.append_right]
      exact qtable_entry hb l k
    · simp only [blockEntry, Fin.val_natAdd, show ¬ n+k.val < n by omega, show ¬ n+l.val < n by omega,
        decide_false, Bool.false_eq_true, ↓reduceIte, bim, Matrix.of_apply, Fin.append_right]
      exact binaryRat_ok _

@[fun_prop] theorem poly_fieldData {n : α → ℕ} {as bs : α → List QEnt}
    (hn : Poly n) (ha : Poly as) (hb : Poly bs) : Poly (fun q => fieldData (n q) (as q) (bs q)) := by
  exact poly_bytes2 (m := fun q => n q + n q) (n := fun q => n q + n q)
    (f := fun q => blockEntry (n q) (as q) (bs q)) (by fun_prop) (by fun_prop)
    (by unfold blockEntry; fun_prop)

/-! Accuracy N^{-c} for every fixed c, with N the actual encoded game length. -/

noncomputable def target (c : ℕ) (g : Game) : ℝ := 1 / (bitSize g : ℝ)^c

lemma game_size (g : Game) : 0 < bitSize g := by
  rcases g with ⟨n,as,bs⟩
  simp only [bitSize_prod, bitSize_nat]; omega

def precision (c : ℕ) (g : Game) : Tol :=
  ([true], binaryNat ((g.1 + g.1) * (bitSize g)^c))

theorem poly_pow_fixed (c : ℕ) : Poly (fun n : ℕ => n ^ c) := by
  induction c with
  | zero => simp only [pow_zero]; exact const 1
  | succ c ih => simp only [pow_succ]; exact Poly.mul.comp (ih.pair Poly.id)

theorem poly_precision (c : ℕ) : Poly (precision c) := by
  have he : Poly (fun g : Game => (bitSize g)^c) := (poly_pow_fixed c).comp Poly.size
  unfold precision binaryNat
  fun_prop

theorem precision_ok (g : Game) (c : ℕ) (hn : 0 < g.1) :
    ∃ ρ : ℝ, TolOK (precision c g) ρ ∧ ρ * (g.1 + g.1 : ℕ) ≤ target c g := by
  have hN := game_size g
  let d := (g.1 + g.1) * (bitSize g)^c
  have hd : 0 < d := by unfold d; positivity
  refine ⟨1 / (d : ℝ), ?_, ?_⟩
  · simp only [TolOK, precision, bv_binaryNat]
    exact ⟨by decide, hd, by rw [show bv [true] = 1 by decide, Nat.cast_one]⟩
  · unfold target d
    push_cast
    apply le_of_eq
    field_simp

def toInput (c : ℕ) (g : Game) : Input :=
  (g.1+g.1, g.1+g.1, 2, leData g.1, eqData g.1, fieldData g.1 g.2.1 g.2.2, precision c g)

theorem poly_toInput (c : ℕ) : Poly (toInput c) := by
  have hp := poly_precision c
  unfold toInput
  fun_prop

theorem agree_game {g : Game} {A B : Pay n} (hg : GameOK g A B) (c : ℕ) :
    ∃ ρ : ℝ, Agree (toInput c g) (leMat n) (eqMat n) (bim A B) ρ ∧
      ρ * (n+n : ℕ) ≤ target c g := by
  obtain ⟨h,ha,hb,hg'⟩ := hg
  obtain ⟨ρ,ht,hr⟩ := precision_ok g c (h.symm ▸ hg'.1)
  have he : fieldData g.1 g.2.1 g.2.2 = fieldData n g.2.1 g.2.2 := by rw [h]
  rw [h] at hr
  refine ⟨ρ, ⟨congrArg (fun z => z+z) h, congrArg (fun z => z+z) h, rfl, ?_, ?_, ?_, ht⟩, hr⟩
  · change QTable (leData g.1) _
    rw [h]; exact leData_ok n
  · change QTable (eqData g.1) _
    rw [h]; exact eqData_ok n
  · change QTable (fieldData g.1 _ _) _
    rw [he]; exact fieldData_ok ha hb

def instanceBytes (c : ℕ) (g : Game) := viBuild (toInput c g)
def answerVector (c : ℕ) (p : Game × BitString) := viRead (toInput c p.1,p.2)
theorem poly_instanceBytes (c : ℕ) : Poly (instanceBytes c) := poly_viBuild.comp (poly_toInput c)
theorem poly_answerVector (c : ℕ) : Poly (answerVector c) :=
  poly_viRead.comp (((poly_toInput c).comp fst).pair snd)

theorem game_reduction {g : Game} {A B : Pay n} (hg : GameOK g A B) (c : ℕ) :
    ∃ E : EndOfLine, E.encode = instanceBytes c g ∧ ∀ w, E.IsSolution w →
      let ys := answerVector c (g,List.ofFn w)
      let x := Asm.ptOf ys (n+n)
      ys.length = n+n ∧ (∀ q ∈ ys, 0 < bv q.2) ∧ IsProb (fstP x) ∧ IsProb (sndP x) ∧
      CE A B (product (fstP x) (sndP x)) (target c g) := by
  obtain ⟨ρ,ha,hr⟩ := agree_game hg c
  have hn := hg.2.2.2.1
  obtain ⟨E,hE,hs⟩ := reduction ha (pair_box n) (pair_nonempty hn)
  refine ⟨E,hE, fun w hw => ?_⟩
  obtain ⟨hl,hd,hx⟩ := hs w hw
  obtain ⟨hp,hq⟩ := pair_iff.mp hx.1
  exact ⟨hl,hd,hp,hq,product_ce hn hr hx⟩

/-! Encode both marginals and the product table, without sampling. -/

abbrev VectorOK (xs : List QEnt) (p : Actions n) : Prop := RationalVector xs p

def TableOK (xs : List QEnt) (π : Law n) : Prop :=
  ∃ Q : Pay n, QTable xs Q ∧ ∀ i j, (Q i j : ℝ) = π i j

theorem split_vector {ys : List QEnt} (hl : ys.length = n+n) (hd : ∀ q ∈ ys, 0 < bv q.2) :
    VectorOK (ys.take n) (fstP (Asm.ptOf ys (n+n))) ∧
    VectorOK (ys.drop n) (sndP (Asm.ptOf ys (n+n))) := by
  constructor
  · refine ⟨by simp [hl], fun q hq => hd q (List.mem_of_mem_take hq), ?_⟩
    funext i
    simp [Asm.ptOf, fstP, Complexity.entry, i.isLt]
  · refine ⟨by simp [hl], fun q hq => hd q (List.mem_of_mem_drop hq), ?_⟩
    funext i
    simp only [Asm.ptOf, sndP, Complexity.entry, List.getElem?_drop, Fin.val_natAdd]

def timesQ (p q : QEnt) : QEnt :=
  ((xor p.1.1 q.1.1, mulB p.1.2 q.1.2), mulB p.2 q.2)

lemma timesQ_val (p q : QEnt) : qval (timesQ p q) = qval p * qval q := by
  rcases p with ⟨⟨b,t⟩,s⟩
  rcases q with ⟨⟨c,u⟩,v⟩
  cases b <;> cases c <;> simp [timesQ, qval, bv_mulB, div_mul_div_comm]

lemma timesQ_pos {p q : QEnt} (hp : 0 < bv p.2) (hq : 0 < bv q.2) :
    0 < bv (timesQ p q).2 := by rw [timesQ, bv_mulB]; exact Nat.mul_pos hp hq

@[fun_prop] theorem poly_timesQ {p q : α → QEnt} (hp : Poly p) (hq : Poly q) :
    Poly (fun z => timesQ (p z) (q z)) := by unfold timesQ; fun_prop

def tableProd (n : ℕ) (ps qs : List QEnt) : List QEnt :=
  bytes2 n n fun i j => timesQ (Complexity.entry ps i) (Complexity.entry qs j)

theorem ent_pos {ps : List QEnt} {p : Actions n} (hp : VectorOK ps p) (i : Fin n) :
    0 < bv (Complexity.entry ps i.val).2 := by
  have hi : i.val < ps.length := hp.1.symm ▸ i.isLt
  rw [Complexity.entry, List.getElem?_eq_getElem hi, Option.getD_some]
  exact hp.2.1 _ (List.getElem_mem hi)

theorem tableProd_ok {ps qs : List QEnt} {p q : Actions n} (hp : VectorOK ps p)
    (hq : VectorOK qs q) : TableOK (tableProd n ps qs) (product p q) := by
  refine ⟨Matrix.of fun i j => qval (Complexity.entry ps i.val) * qval (Complexity.entry qs j.val),
    table_of_bytes (fun i j => ⟨timesQ_pos (ent_pos hp i) (ent_pos hq j), timesQ_val ..⟩), ?_⟩
  intro i j
  rw [Matrix.of_apply, Rat.cast_mul, product_apply, ← hp.2.2, ← hq.2.2]
  rfl

@[fun_prop] theorem poly_tableProd {n : α → ℕ} {ps qs : α → List QEnt} (hn : Poly n)
    (hp : Poly ps) (hq : Poly qs) : Poly (fun q => tableProd (n q) (ps q) (qs q)) := by
  exact poly_bytes2 (f := fun z i j =>
    timesQ (Complexity.entry (ps z) i) (Complexity.entry (qs z) j)) hn hn (by fun_prop)

/-! Product laws give the two rank promises over the reals. -/

def NonnegRankLE (π : Law n) (t : ℕ) : Prop :=
  ∃ (r : ℕ) (_ : r ≤ t) (U : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin r) (Fin n) ℝ),
    (∀ i j, 0 ≤ U i j) ∧ (∀ i j, 0 ≤ V i j) ∧ U * V = π

theorem product_nonneg {p q : Actions n} (hp : IsProb p) (hq : IsProb q) (ht : 1 ≤ t) :
    NonnegRankLE (product p q) t := by
  refine ⟨1,ht, Matrix.of (fun i _ => p i),Matrix.of (fun _ j => q j),
    fun i _ => hp.1 i, fun _ j => hq.1 j, ?_⟩
  ext i j
  simp [Matrix.mul_apply, product_apply]

theorem rank_of_nonneg {π : Law n} (h : NonnegRankLE π t) : π.rank ≤ t := by
  obtain ⟨r, hr, U, V, _, _, rfl⟩ := h
  exact (Matrix.rank_mul_le_left U V).trans ((Matrix.rank_le_card_width U).trans (by simpa using hr))

abbrev PairCode := List QEnt × List QEnt
abbrev Weighted := List (QEnt × PairCode)
abbrev Uniform := List PairCode

def PairOK (z : PairCode) (n : ℕ) : Prop :=
  VectorOK z.1 (Asm.ptOf z.1 n) ∧ VectorOK z.2 (Asm.ptOf z.2 n) ∧
  IsProb (Asm.ptOf z.1 n) ∧ IsProb (Asm.ptOf z.2 n)

def pairLaw (z : PairCode) (n : ℕ) := product (Asm.ptOf z.1 n) (Asm.ptOf z.2 n)

def WeightedOK (ws : Weighted) (π : Law n) (t : ℕ) : Prop :=
  ws.length ≤ t ∧
  (∀ w ∈ ws, 0 < bv w.1.2 ∧ 0 ≤ qval w.1 ∧ PairOK w.2 n) ∧
  (ws.map fun w => qval w.1).sum = 1 ∧
  ∀ i j, (ws.map fun w => (qval w.1 : ℝ) * pairLaw w.2 n i j).sum = π i j

def UniformOK (us : Uniform) (π : Law n) (t : ℕ) : Prop :=
  us.length = t ∧ (∀ u ∈ us, PairOK u n) ∧
  ∀ i j, (us.map fun u => pairLaw u n i j).sum / (t:ℝ) = π i j

def splitPair (n : ℕ) (ys : List QEnt) : PairCode := (ys.take n, ys.drop n)
def weightedBytes (n : ℕ) (ys : List QEnt) : Weighted := [(binaryRat 1,splitPair n ys)]
def uniformBytes (t n : ℕ) (ys : List QEnt) : Uniform := List.replicate t (splitPair n ys)
def tableBytes (n : ℕ) (ys : List QEnt) := tableProd n (ys.take n) (ys.drop n)

theorem weighted_ok {z : PairCode} (hz : PairOK z n) (ht : 1 ≤ t) :
    WeightedOK [(binaryRat 1,z)] (pairLaw z n) t := by
  have hh := binaryRat_ok 1
  simp [WeightedOK, hh.1, hh.2, ht, hz]

theorem uniform_ok {z : PairCode} (hz : PairOK z n) (ht : 1 ≤ t) :
    UniformOK (List.replicate t z) (pairLaw z n) t := by
  refine ⟨List.length_replicate, ?_, ?_⟩
  · intro u hu
    have hu' := List.eq_of_mem_replicate hu
    exact hu'.symm ▸ hz
  · intro i j
    have ht' : (t:ℝ) ≠ 0 := by positivity
    simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    field_simp

theorem poly_reps (t : ℕ) : Poly (fun z : PairCode => List.replicate t z) := by
  induction t with
  | zero => exact const []
  | succ t ih =>
    simp only [List.replicate_succ]
    exact Poly.cons.comp (Poly.id.pair ih)

@[fun_prop] theorem poly_splitPair {n : α → ℕ} {ys : α → List QEnt}
    (hn : Poly n) (hy : Poly ys) : Poly (fun q => splitPair (n q) (ys q)) :=
  (Poly.take.comp (hn.pair hy)).pair (Poly.drop.comp (hn.pair hy))

def readW (c : ℕ) (u : Game × BitString) := weightedBytes u.1.1 (answerVector c u)
def readU (t c : ℕ) (u : Game × BitString) := uniformBytes t u.1.1 (answerVector c u)
def readT (c : ℕ) (u : Game × BitString) := tableBytes u.1.1 (answerVector c u)

theorem poly_readW (c : ℕ) : Poly (readW c) := by
  have hn : Poly (fun u : Game × BitString => u.1.1) := fst.comp fst
  have hs := poly_splitPair hn (poly_answerVector c)
  exact Poly.cons.comp (((const (binaryRat 1)).pair hs).pair (const []))

theorem poly_readU (t c : ℕ) : Poly (readU t c) := by
  have hn : Poly (fun u : Game × BitString => u.1.1) := fst.comp fst
  exact (poly_reps t).comp (poly_splitPair hn (poly_answerVector c))

theorem poly_readT (c : ℕ) : Poly (readT c) := by
  have hn : Poly (fun u : Game × BitString => u.1.1) := fst.comp fst
  have hy := poly_answerVector c
  exact poly_tableProd hn (Poly.take.comp (hn.pair hy)) (Poly.drop.comp (hn.pair hy))

theorem formats {ys : List QEnt} (hl : ys.length = n+n) (hd : ∀ q ∈ ys, 0 < bv q.2)
    (hp : IsProb (fstP (Asm.ptOf ys (n+n)))) (hq : IsProb (sndP (Asm.ptOf ys (n+n)))) (ht : 1 ≤ t) :
    let π := product (fstP (Asm.ptOf ys (n+n))) (sndP (Asm.ptOf ys (n+n)))
    WeightedOK (weightedBytes n ys) π t ∧ UniformOK (uniformBytes t n ys) π t ∧
    TableOK (tableBytes n ys) π ∧ NonnegRankLE π t ∧ π.rank ≤ t := by
  obtain ⟨hlp,hlq⟩ := split_vector hl hd
  have hh : PairOK (splitPair n ys) n := by
    refine ⟨⟨hlp.1,hlp.2.1,rfl⟩,⟨hlq.1,hlq.2.1,rfl⟩,?_,?_⟩
    · exact hlp.2.2.symm ▸ hp
    · exact hlq.2.2.symm ▸ hq
  have he : pairLaw (splitPair n ys) n =
      product (fstP (Asm.ptOf ys (n+n))) (sndP (Asm.ptOf ys (n+n))) := by
    simp only [pairLaw, splitPair, hlp.2.2, hlq.2.2]
  have hw := weighted_ok hh ht
  have hu := uniform_ok hh ht
  rw [he] at hw hu
  have hr := product_nonneg hp hq ht
  exact ⟨hw,hu,tableProd_ok hlp hlq,hr,rank_of_nonneg hr⟩

def AllFormats (c t : ℕ) : Prop :=
  ∀ {n : ℕ} {g : Game} {A B : Pay n}, GameOK g A B →
    ∃ E : EndOfLine, E.encode = instanceBytes c g ∧ ∀ w, E.IsSolution w →
      let u := (g,List.ofFn w)
      ∃ π : Law n, CE A B π (target c g) ∧ CCE A B π (target c g) ∧
        WeightedOK (readW c u) π t ∧ UniformOK (readU t c u) π t ∧
        TableOK (readT c u) π ∧ NonnegRankLE π t ∧ π.rank ≤ t

theorem all_formats (c : ℕ) (ht : 1 ≤ t) : AllFormats c t := by
  intro n g A B hg
  obtain ⟨E,hE,h⟩ := game_reduction hg c
  refine ⟨E,hE,fun w hw => ?_⟩
  obtain ⟨hl,hd,hp,hq,hce⟩ := h w hw
  refine ⟨_,hce,ce_cce hce,?_⟩
  dsimp only [readW,readU,readT]
  rw [hg.1]
  exact formats hl hd hp hq ht

/-- Membership halves of thm:cce and cor:sparsece for any fixed accuracy exponent and T ≥ 1.
The same End-of-Line instance and product output suffice for all four formats. -/
theorem sparse_membership (c t : ℕ) (ht : 1 ≤ t) :
    Poly (instanceBytes c) ∧ Poly (readW c) ∧ Poly (readU t c) ∧ Poly (readT c) ∧
    AllFormats c t :=
  ⟨poly_instanceBytes c,poly_readW c,poly_readU t c,poly_readT c,all_formats c ht⟩

end Lemmata.SparseEquilibria.SparseVI
