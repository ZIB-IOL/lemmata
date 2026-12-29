module

public import Lemmata.PolyhedralPPAD.Complexity.BitCode.Arithmetic

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Binary naturals as bit-stack programs

The ported machine library (`Complexity/BitCode`) codes `ℕ` in unary;
the witnesses of the decoders carry rationals of polynomial *bit* length, so this file adds
little-endian binary naturals `List Bool` with value `bv`, and proves that addition,
multiplication, comparison and the zero test are `Poly`: computed by finite bit-stack programs
in time polynomial in the encoded length (`Superstring.BitCode.Poly`, which is
`RunsInPolyTime bits bits`, certified as a Mathlib `TM2ComputableInPolyTime`).

* `addB`, `bv_addB`, `length_addB` (`= max + 1`), `poly_addB`;
* `gtB`, `gtB_eq` (`= decide (bv xs > bv ys)`), `poly_gtB`;
* `mulB`, `bv_mulB`, `length_mulB` (`≤ 2·|xs| + |ys|`), `poly_mulB`;
* `zeroB`, `zeroB_eq`, `poly_zeroB`.
-/

namespace Lemmata.PolyhedralPPAD.Complexity

open Superstring.BitCode

/-- The value of a little-endian bit list. -/
def bv : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bv bs

@[simp] lemma bv_nil : bv [] = 0 := rfl
@[simp] lemma bv_cons (b : Bool) (bs : List Bool) : bv (b :: bs) = (if b then 1 else 0) + 2 * bv bs := rfl

lemma bv_replicate_false (n : ℕ) : bv (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-- Padding with zero digits. -/
def padB (xs : List Bool) (L : ℕ) : List Bool := (List.range L).map (fun k => xs[k]?.getD false)

lemma padB_succ (b : Bool) (bs : List Bool) (L : ℕ) : padB (b :: bs) (L + 1) = b :: padB bs L := by
  unfold padB
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

lemma padB_nil (L : ℕ) : padB [] L = List.replicate L false := by
  unfold padB; simp

lemma bv_padB (xs : List Bool) (L : ℕ) (h : xs.length ≤ L) : bv (padB xs L) = bv xs := by
  induction xs generalizing L with
  | nil => rw [padB_nil, bv_replicate_false]; rfl
  | cons b bs ih =>
    obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by simp at h; omega⟩
    rw [padB_succ, bv_cons, bv_cons, ih L (by simpa using h)]

@[simp] lemma length_padB (xs : List Bool) (L : ℕ) : (padB xs L).length = L := by simp [padB]

/-- The digit pairs of two numbers, padded to the longer length. -/
def pairsB (xs ys : List Bool) : List (Bool × Bool) :=
  (List.range (max xs.length ys.length)).map (fun k => (xs[k]?.getD false, ys[k]?.getD false))

lemma pairsB_fst (xs ys : List Bool) : (pairsB xs ys).map Prod.fst = padB xs (max xs.length ys.length) := by
  simp [pairsB, padB]

lemma pairsB_snd (xs ys : List Bool) : (pairsB xs ys).map Prod.snd = padB ys (max xs.length ys.length) := by
  simp [pairsB, padB]

lemma bv_pairsB_fst (xs ys : List Bool) : bv ((pairsB xs ys).map Prod.fst) = bv xs := by
  rw [pairsB_fst, bv_padB _ _ (le_max_left _ _)]

lemma bv_pairsB_snd (xs ys : List Bool) : bv ((pairsB xs ys).map Prod.snd) = bv ys := by
  rw [pairsB_snd, bv_padB _ _ (le_max_right _ _)]

@[simp] lemma length_pairsB (xs ys : List Bool) : (pairsB xs ys).length = max xs.length ys.length := by
  simp [pairsB]

/-! ### Addition -/

/-- One full-adder step on (carry, reversed output). -/
def addStep (s : Bool × List Bool) (p : Bool × Bool) : Bool × List Bool :=
  ((p.1 && p.2) || (p.1 && s.1) || (p.2 && s.1), (xor (xor p.1 p.2) s.1) :: s.2)

/-- Ripple-carry addition with explicit carry. -/
def addRec : Bool → List (Bool × Bool) → List Bool
  | c, [] => [c]
  | c, p :: P => (xor (xor p.1 p.2) c) :: addRec ((p.1 && p.2) || (p.1 && c) || (p.2 && c)) P

lemma foldl_addStep (P : List (Bool × Bool)) (c : Bool) (out : List Bool) :
    (let r := P.foldl addStep (c, out); (r.1 :: r.2).reverse) = out.reverse ++ addRec c P := by
  induction P generalizing c out with
  | nil => simp [addRec]
  | cons p P ih =>
    simp only [List.foldl_cons]
    rw [show addStep (c, out) p = (_, _) from rfl, ih]
    simp [addRec]

lemma bv_addRec (c : Bool) (P : List (Bool × Bool)) :
    bv (addRec c P) = (if c then 1 else 0) + bv (P.map Prod.fst) + bv (P.map Prod.snd) := by
  induction P generalizing c with
  | nil => cases c <;> simp [addRec]
  | cons p P ih =>
    obtain ⟨x, y⟩ := p
    simp only [addRec, bv_cons, ih, List.map_cons]
    cases x <;> cases y <;> cases c <;> simp <;> ring

lemma length_addRec (c : Bool) (P : List (Bool × Bool)) : (addRec c P).length = P.length + 1 := by
  induction P generalizing c with
  | nil => rfl
  | cons p P ih => simp [addRec, ih]

/-- **Binary addition.** -/
def addB (xs ys : List Bool) : List Bool :=
  let r := (pairsB xs ys).foldl addStep (false, []); (r.1 :: r.2).reverse

lemma addB_eq (xs ys : List Bool) : addB xs ys = addRec false (pairsB xs ys) := by
  have := foldl_addStep (pairsB xs ys) false []
  simp only [List.reverse_nil, List.nil_append] at this
  exact this

theorem bv_addB (xs ys : List Bool) : bv (addB xs ys) = bv xs + bv ys := by
  rw [addB_eq, bv_addRec, bv_pairsB_fst, bv_pairsB_snd]; simp

theorem length_addB (xs ys : List Bool) : (addB xs ys).length = max xs.length ys.length + 1 := by
  rw [addB_eq, length_addRec, length_pairsB]

/-! ### Comparison -/

/-- One comparison step, least significant digit first. -/
def gtStep (c : Bool) (p : Bool × Bool) : Bool := (p.1 && !p.2) || (!(xor p.1 p.2) && c)

lemma foldl_gtStep (P : List (Bool × Bool)) (c : Bool) :
    P.foldl gtStep c = true ↔ bv (P.map Prod.snd) < bv (P.map Prod.fst) ∨
      (bv (P.map Prod.fst) = bv (P.map Prod.snd) ∧ c = true) := by
  induction P generalizing c with
  | nil => simp
  | cons p P ih =>
    obtain ⟨x, y⟩ := p
    simp only [List.foldl_cons, ih, List.map_cons, bv_cons, gtStep]
    cases x <;> cases y <;> cases c <;> simp <;> omega

/-- **Binary comparison**: `bv ys < bv xs`. -/
def gtB (xs ys : List Bool) : Bool := (pairsB xs ys).foldl gtStep false

theorem gtB_eq (xs ys : List Bool) : gtB xs ys = decide (bv ys < bv xs) := by
  have h := foldl_gtStep (pairsB xs ys) false
  rw [bv_pairsB_fst, bv_pairsB_snd] at h
  unfold gtB
  cases hc : (pairsB xs ys).foldl gtStep false
  · rw [hc] at h; simp only [Bool.false_eq_true, false_iff, not_or] at h
    simp [h.1]
  · rw [hc] at h; simp only [true_iff] at h
    simp only [Bool.false_eq_true, and_false, or_false] at h
    simp [h]

/-! ### Multiplication -/

/-- One shift-and-add step, most significant digit of the first factor first. -/
def mulStep (ys acc : List Bool) (x : Bool) : List Bool := addB (false :: acc) (if x then ys else [])

/-- **Binary multiplication.** -/
def mulB (xs ys : List Bool) : List Bool := xs.reverse.foldl (mulStep ys) []

lemma mulB_cons (x : Bool) (xs ys : List Bool) : mulB (x :: xs) ys = mulStep ys (mulB xs ys) x := by
  unfold mulB
  rw [List.reverse_cons, List.foldl_append]
  rfl

@[simp] lemma mulB_nil (ys : List Bool) : mulB [] ys = [] := rfl

theorem bv_mulB (xs ys : List Bool) : bv (mulB xs ys) = bv xs * bv ys := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [mulB_cons, mulStep, bv_addB, bv_cons, ih]
    cases x <;> simp <;> ring

theorem length_mulStep_le (ys acc : List Bool) (x : Bool) :
    (mulStep ys acc x).length ≤ max acc.length ys.length + 2 := by
  unfold mulStep
  rw [length_addB]
  cases x <;> simp <;> omega

theorem length_mulB (xs ys : List Bool) : (mulB xs ys).length ≤ 2 * xs.length + ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [mulB_cons]
    have := length_mulStep_le ys (mulB xs ys) x
    simp only [List.length_cons]
    omega

/-! ### Zero test -/

/-- **Zero test.** -/
def zeroB (xs : List Bool) : Bool := !(xs.any _root_.id)

theorem zeroB_eq (xs : List Bool) : zeroB xs = decide (bv xs = 0) := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    unfold zeroB at *
    cases b
    · simpa using ih
    · simp


/-! ### Polynomial time -/

lemma bitSize_bools (l : List Bool) : bitSize l = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [bitSize_cons, ih]
    have : bitSize b = 1 := rfl
    simp only [this, List.length_cons]; omega

lemma length_foldl_addStep (Q : List (Bool × Bool)) (s : Bool × List Bool) :
    (Q.foldl addStep s).2.length = Q.length + s.2.length := by
  induction Q generalizing s with
  | nil => simp
  | cons q Q ih => rw [List.foldl_cons, ih]; simp [addStep]; omega

/-- The multiplication fold with the second factor carried in the state. -/
def mulStep' (s : List Bool × List Bool) (x : Bool) : List Bool × List Bool :=
  (s.1, mulStep s.1 s.2 x)

lemma foldl_mulStep' (Q : List Bool) (ys acc : List Bool) :
    Q.foldl mulStep' (ys, acc) = (ys, Q.foldl (mulStep ys) acc) := by
  induction Q generalizing acc with
  | nil => rfl
  | cons q Q ih => exact ih _

lemma length_foldl_mulStep (Q ys acc : List Bool) :
    (Q.foldl (mulStep ys) acc).length ≤ max acc.length ys.length + 2 * Q.length := by
  induction Q generalizing acc with
  | nil => simp
  | cons q Q ih =>
    rw [List.foldl_cons]
    have h1 := ih (mulStep ys acc q)
    have h2 := length_mulStep_le ys acc q
    simp only [List.length_cons]
    omega

end Lemmata.PolyhedralPPAD.Complexity

namespace Lemmata.PolyhedralPPAD.Superstring.BitCode.Poly

open Lemmata.PolyhedralPPAD.Complexity

@[fun_prop] theorem xorB : Poly (fun p : Bool × Bool => xor p.1 p.2) := by
  have h : Poly (fun p : Bool × Bool => !(decide (p.1 = p.2))) := by fun_prop
  convert h using 1
  funext p; rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl

@[fun_prop] theorem xorFn {α : Type} [Coded α] {f g : α → Bool} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => xor (f a) (g a)) := xorB.comp (hf.pair hg)

@[fun_prop] theorem getDFn {α γ : Type} [Coded α] [Coded γ] (d : α) {f : γ → List α} {g : γ → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun c => (f c)[g c]?.getD d) :=
  (getD d).comp (hf.pair hg)

theorem binPairs : Poly (fun p : List Bool × List Bool => pairsB p.1 p.2) := by
  unfold pairsB
  exact mapFn (f := fun q : (List Bool × List Bool) × ℕ => (q.1.1[q.2]?.getD false,
    q.1.2[q.2]?.getD false)) (by fun_prop) (by fun_prop)

@[fun_prop] theorem pairsBFn {α : Type} [Coded α] {f g : α → List Bool} (hf : Poly f)
    (hg : Poly g) : Poly (fun a => pairsB (f a) (g a)) := binPairs.comp (hf.pair hg)

theorem binAdd : Poly (fun p : List Bool × List Bool => addB p.1 p.2) := by
  have hf : Poly (fun p : (Bool × List Bool) × (Bool × Bool) => addStep p.1 p.2) := by
    unfold addStep; fun_prop
  have hfold := foldl hf (2 * Polynomial.X) (by
    intro P s j
    rcases s with ⟨c, out⟩
    have h1 := length_foldl_addStep (P.take j) (c, out)
    have h2 : (P.take j).length ≤ P.length := List.length_take_le' j P
    have h3 := length_le_bitSize P
    rw [← Prod.eta ((P.take j).foldl addStep (c, out)), bitSize_prod, bitSize_bools]
    have hb : ∀ b : Bool, bitSize b = 1 := fun _ => rfl
    simp only [bitSize_prod, bitSize_bools, hb, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X] at h1 ⊢
    omega)
  have h := hfold.comp (binPairs.pair (const ((false, []) : Bool × List Bool)))
  have h' := reverse.comp (cons.comp ((fst.comp h).pair (snd.comp h)))
  convert h' using 1
  funext p; rfl

@[fun_prop] theorem addBFn {α : Type} [Coded α] {f g : α → List Bool} (hf : Poly f)
    (hg : Poly g) : Poly (fun a => addB (f a) (g a)) := binAdd.comp (hf.pair hg)

theorem binGt : Poly (fun p : List Bool × List Bool => gtB p.1 p.2) := by
  have hf : Poly (fun p : Bool × (Bool × Bool) => gtStep p.1 p.2) := by
    unfold gtStep; fun_prop
  have hfold := foldl hf 1 (by
    intro P c j
    simp [bitSize])
  exact hfold.comp (binPairs.pair (const false))

@[fun_prop] theorem gtBFn {α : Type} [Coded α] {f g : α → List Bool} (hf : Poly f)
    (hg : Poly g) : Poly (fun a => gtB (f a) (g a)) := binGt.comp (hf.pair hg)

theorem binMul : Poly (fun p : List Bool × List Bool => mulB p.1 p.2) := by
  have hf : Poly (fun p : (List Bool × List Bool) × Bool => mulStep' p.1 p.2) := by
    unfold mulStep' mulStep; fun_prop
  have hfold := foldl hf (3 * Polynomial.X) (by
    intro Q s j
    rcases s with ⟨ys, acc⟩
    rw [foldl_mulStep']
    have h1 := length_foldl_mulStep (Q.take j) ys acc
    have h2 : (Q.take j).length ≤ Q.length := List.length_take_le' j Q
    simp only [bitSize_prod, bitSize_bools, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X]
    omega)
  have h := snd.comp (hfold.comp ((reverse.comp fst).pair (snd.pair (const ([] : List Bool)))))
  convert h using 1
  funext p
  simp only [Function.comp_apply, foldl_mulStep', mulB]

@[fun_prop] theorem mulBFn {α : Type} [Coded α] {f g : α → List Bool} (hf : Poly f)
    (hg : Poly g) : Poly (fun a => mulB (f a) (g a)) := binMul.comp (hf.pair hg)

theorem binZero : Poly zeroB := by
  unfold zeroB
  exact not.comp anyB

@[fun_prop] theorem zeroBFn {α : Type} [Coded α] {f : α → List Bool} (hf : Poly f) :
    Poly (fun a => zeroB (f a)) := binZero.comp hf

end Lemmata.PolyhedralPPAD.Superstring.BitCode.Poly
