module

public import Mathlib
public import Lemmata.PolyhedralPPAD.Complexity.Binary

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# An explicit field `F_{2^t}` on bit vectors

The field of the encoding must have
explicit elements and arithmetic. This file gives that field and a verified construction of it.

* Polynomials over `F₂` are little-endian coefficient lists `List Bool`, with meaning
  `toP : List Bool → (ZMod 2)[X]` (`coeff_toP`). `padd` is addition (`toP_padd`).
* A *modulus* `M : Mod2` is a degree `t` and a list `c` of length `t`. It stands for the monic
  polynomial `M.P = X^t + c(X)` (`Mod2.monic`).
* `GFE M = List.Vector Bool M.t`: residues of degree `< t`. `mulXmod` (multiply by `X` and reduce
  once) and the Horner product `fmul` are explicit list programs. `phi M v = mk M.P (toP v)`.
  Every operation is a function on bit lists; `phi` is a bijection onto `AdjoinRoot M.P`
  (`phi_injective`, `phi_surjective`) and respects every operation.
* `[Fact (Irreducible M.P)]` gives `Field (GFE M)` by pullback along `phi`
  (`Function.Injective.field`). The operations of this field are the explicit list programs
  definitionally (`mul_val`, `add_val`, …). `ringEquiv M : GFE M ≃+* AdjoinRoot M.P`, `card_GFE`.
* The modulus is found by brute force: `isIrrL t c` tests that no monic polynomial of degree in
  `[1, t − 1]` divides `X^t + c` (by `red`, Horner reduction). `isIrrL_iff`: the test decides
  irreducibility. `exists_irr`: an irreducible monic polynomial of each degree `t ≥ 1` exists
  (from `GaloisField 2 t` and a power basis). `firstIrr t`: the first irreducible `c` in the
  counting order `allL t` (`enumL`); `stdMod t` is its modulus, and it is irreducible (`stdMod_irr`).

Nothing here is classical data: `GFE M`, its `Fintype`, `DecidableEq`, the operations and
`firstIrr` are computable definitions. The field axioms and correctness are proved through
`AdjoinRoot`. Costs are not treated here; see `Complexity/GF2Cost.lean`.
-/

namespace Lemmata.PolyhedralPPAD.GF2

open Polynomial

/-! ### Polynomials as coefficient lists -/

/-- A bit as an element of `F₂`. -/
def bit (b : Bool) : ZMod 2 := if b then 1 else 0

@[simp] lemma bit_false : bit false = 0 := rfl
@[simp] lemma bit_true : bit true = 1 := rfl

lemma bit_xor (a b : Bool) : bit (xor a b) = bit a + bit b := by
  cases a <;> cases b <;> decide

lemma decide_bit (b : Bool) : decide (bit b = 1) = b := by cases b <;> rfl

lemma bit_decide (z : ZMod 2) : bit (decide (z = 1)) = z := by
  fin_cases z <;> rfl

/-- The polynomial of a little-endian coefficient list. -/
noncomputable def toP : List Bool → (ZMod 2)[X]
  | [] => 0
  | b :: l => C (bit b) + X * toP l

@[simp] lemma toP_nil : toP [] = 0 := rfl
lemma toP_cons (b : Bool) (l : List Bool) : toP (b :: l) = C (bit b) + X * toP l := rfl

lemma coeff_toP : ∀ (l : List Bool) (n : ℕ), (toP l).coeff n = bit (l.getD n false)
  | [], n => by simp
  | b :: l, 0 => by simp [toP_cons]
  | b :: l, n + 1 => by simp [toP_cons, coeff_toP l n, coeff_C_succ, coeff_X_mul]

lemma degree_toP_lt (l : List Bool) : (toP l).degree < l.length := by
  rw [degree_lt_iff_coeff_zero]
  intro n hn
  rw [coeff_toP, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

lemma toP_inj {l m : List Bool} (hl : l.length = m.length) (h : toP l = toP m) : l = m := by
  refine List.ext_getElem hl fun n h1 h2 => ?_
  have := congrArg (fun p => p.coeff n) h
  simp only [coeff_toP, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, Option.getD_some] at this
  revert this
  cases l[n] <;> cases m[n] <;> decide

/-- The list of the first `d` coefficients of `g`. -/
def coeffL (g : (ZMod 2)[X]) (d : ℕ) : List Bool := List.ofFn fun i : Fin d => decide (g.coeff i = 1)

lemma length_coeffL (g : (ZMod 2)[X]) (d : ℕ) : (coeffL g d).length = d := List.length_ofFn

lemma toP_coeffL {g : (ZMod 2)[X]} {d : ℕ} (hg : g.degree < d) : toP (coeffL g d) = g := by
  ext n
  rw [coeff_toP]
  by_cases hn : n < d
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_coeffL]; exact hn)]
    simp [coeffL, bit_decide]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_coeffL]; omega),
      coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hg (by exact_mod_cast (not_lt.1 hn)))]
    rfl

lemma exists_toP {g : (ZMod 2)[X]} {d : ℕ} (hg : g.degree < d) :
    ∃ l : List Bool, l.length = d ∧ toP l = g := ⟨coeffL g d, length_coeffL g d, toP_coeffL hg⟩

lemma toP_replicate (n : ℕ) : toP (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, toP_cons, ih]

lemma toP_eq_zero_iff (l : List Bool) : toP l = 0 ↔ l = List.replicate l.length false := by
  constructor
  · intro h; exact toP_inj (by simp) (by rw [h, toP_replicate])
  · intro h; rw [h, toP_replicate]

lemma toP_append_single (l : List Bool) (z : Bool) :
    toP (l ++ [z]) = toP l + C (bit z) * X ^ l.length := by
  induction l with
  | nil => simp [toP_cons]
  | cons b l ih => rw [List.cons_append, toP_cons, toP_cons, ih]; simp only [List.length_cons]; ring

/-- Addition of coefficient lists. -/
def padd : List Bool → List Bool → List Bool
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => xor a b :: padd l m

@[simp] lemma padd_nil_right (l : List Bool) : padd l [] = l := by cases l <;> rfl

lemma toP_padd : ∀ l m : List Bool, toP (padd l m) = toP l + toP m
  | [], m => by simp [padd]
  | a :: l, [] => by simp [padd]
  | a :: l, b :: m => by
      simp only [padd, toP_cons, toP_padd l m, bit_xor, C_add]; ring

lemma length_padd : ∀ l m : List Bool, (padd l m).length = max l.length m.length
  | [], m => by simp [padd]
  | a :: l, [] => by simp [padd]
  | a :: l, b :: m => by simp [padd, length_padd l m, Nat.succ_max_succ]

lemma two_eq_zero : (2 : (ZMod 2)[X]) = 0 := by
  exact_mod_cast CharP.cast_eq_zero (ZMod 2)[X] 2

/-! ### Moduli and residues -/

/-- A modulus: the monic polynomial `X^t + c(X)` with `c` of length `t`. -/
structure Mod2 where
  t : ℕ
  c : List Bool
  hc : c.length = t

namespace Mod2

variable (M : Mod2)

/-- The polynomial `X^t + c(X)`. -/
noncomputable def P : (ZMod 2)[X] := X ^ M.t + toP M.c

lemma monic : M.P.Monic := monic_X_pow_add (by have := degree_toP_lt M.c; rwa [M.hc] at this)

lemma natDegree_P : M.P.natDegree = M.t := by
  unfold P
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]; have := degree_toP_lt M.c; rwa [M.hc] at this

lemma degree_P : M.P.degree = M.t := by rw [degree_eq_natDegree M.monic.ne_zero, natDegree_P]

lemma toP_c_append : toP (M.c ++ [true]) = M.P := by
  rw [toP_append_single, M.hc, P, bit_true, C_1, one_mul, add_comm]

end Mod2

/-- Multiply a residue by `X` and reduce once modulo `X^t + c`. -/
def mulXmod (c r : List Bool) : List Bool :=
  match r.getLast? with
  | none => []
  | some z => padd (false :: r.dropLast) (if z then c else [])

lemma length_mulXmod {c r : List Bool} {t : ℕ} (hc : c.length = t) (hr : r.length = t) :
    (mulXmod c r).length = t := by
  unfold mulXmod
  rcases List.eq_nil_or_concat r with h | ⟨r', z, rfl⟩
  · subst h; simp at hr; simp [hr]
  · simp only [List.concat_eq_append] at hr ⊢
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat]
    simp at hr
    rw [length_padd]; split_ifs <;> simp [hc] <;> omega

lemma mk_mulXmod (M : Mod2) {r : List Bool} (hr : r.length = M.t) :
    AdjoinRoot.mk M.P (toP (mulXmod M.c r)) = AdjoinRoot.mk M.P (X * toP r) := by
  unfold mulXmod
  rcases List.eq_nil_or_concat r with h | ⟨r', z, rfl⟩
  · subst h; simp
  · simp only [List.concat_eq_append] at hr ⊢
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat]
    simp only [List.length_append, List.length_singleton] at hr
    rw [toP_padd, toP_cons, toP_append_single]
    cases z
    · simp
    · simp only [ite_true, bit_true, bit_false, C_0, C_1, zero_add, one_mul]
      rw [AdjoinRoot.mk_eq_mk]
      refine ⟨1, ?_⟩
      rw [Mod2.P, ← hr]
      linear_combination (-(X : (ZMod 2)[X]) ^ (r'.length + 1)) * two_eq_zero

/-- The constant `1` as a list of length `t`. -/
def oneL : ℕ → List Bool
  | 0 => []
  | n + 1 => true :: List.replicate n false

lemma length_oneL (t : ℕ) : (oneL t).length = t := by cases t <;> simp [oneL]

lemma mk_oneL (M : Mod2) : AdjoinRoot.mk M.P (toP (oneL M.t)) = 1 := by
  rcases M with ⟨t, c, hc⟩
  cases t with
  | zero =>
      have : c = [] := List.eq_nil_of_length_eq_zero hc
      subst this
      rw [← map_one (AdjoinRoot.mk _), AdjoinRoot.mk_eq_mk]
      exact ⟨toP (oneL 0) - 1, by simp [Mod2.P]⟩
  | succ n => simp [oneL, toP_cons, toP_replicate]

/-- The Horner product modulo `X^t + c`: `fmul (x :: a) b = x·b + X·(a·b)`. -/
def fmul (c : List Bool) (t : ℕ) : List Bool → List Bool → List Bool
  | [], _ => List.replicate t false
  | x :: a, b => padd (if x then b else List.replicate t false) (mulXmod c (fmul c t a b))

lemma length_fmul {c b : List Bool} {t : ℕ} (hc : c.length = t) (hb : b.length = t) :
    ∀ a : List Bool, (fmul c t a b).length = t
  | [] => by simp [fmul]
  | x :: a => by
      rw [fmul, length_padd, length_mulXmod hc (length_fmul hc hb a)]
      split_ifs <;> simp [hb]

lemma mk_fmul (M : Mod2) {b : List Bool} (hb : b.length = M.t) :
    ∀ a : List Bool, AdjoinRoot.mk M.P (toP (fmul M.c M.t a b)) =
      AdjoinRoot.mk M.P (toP a) * AdjoinRoot.mk M.P (toP b)
  | [] => by simp [fmul, toP_replicate]
  | x :: a => by
      rw [fmul, toP_padd, map_add, mk_mulXmod M (length_fmul M.hc hb a), map_mul,
        mk_fmul M hb a, toP_cons, map_add, map_mul]
      cases x <;> simp [toP_replicate] <;> ring

/-- Horner reduction of an arbitrary coefficient list modulo `X^t + c`. -/
def red (c : List Bool) (t : ℕ) : List Bool → List Bool
  | [] => List.replicate t false
  | b :: l => padd (if b then oneL t else List.replicate t false) (mulXmod c (red c t l))

lemma length_red {c : List Bool} {t : ℕ} (hc : c.length = t) :
    ∀ l : List Bool, (red c t l).length = t
  | [] => by simp [red]
  | b :: l => by
      rw [red, length_padd, length_mulXmod hc (length_red hc l)]
      split_ifs <;> simp [length_oneL]

lemma mk_red (M : Mod2) : ∀ l : List Bool,
    AdjoinRoot.mk M.P (toP (red M.c M.t l)) = AdjoinRoot.mk M.P (toP l)
  | [] => by simp [red, toP_replicate]
  | b :: l => by
      rw [red, toP_padd, map_add, mk_mulXmod M (length_red M.hc l), map_mul, mk_red M l,
        toP_cons, map_add, map_mul]
      cases b <;> simp [toP_replicate, mk_oneL]

/-- `X^t + c` divides `toP l` iff the reduction of `l` is zero. -/
lemma dvd_iff_red (M : Mod2) (l : List Bool) :
    M.P ∣ toP l ↔ red M.c M.t l = List.replicate M.t false := by
  rw [← AdjoinRoot.mk_eq_zero, ← mk_red, AdjoinRoot.mk_eq_zero]
  constructor
  · intro h
    have h0 := eq_zero_of_dvd_of_degree_lt h (by
      rw [M.degree_P]; have := degree_toP_lt (red M.c M.t l); rwa [length_red M.hc] at this)
    rw [toP_eq_zero_iff, length_red M.hc] at h0; exact h0
  · intro h; rw [h, toP_replicate]; exact dvd_zero _

/-! ### The residue field -/

/-- Residues modulo `X^t + c`: bit vectors of length `t`. -/
def GFE (M : Mod2) : Type := List.Vector Bool M.t

namespace GFE

variable {M : Mod2}

instance : Fintype (GFE M) := inferInstanceAs (Fintype (List.Vector Bool M.t))
instance : DecidableEq (GFE M) := inferInstanceAs (DecidableEq (List.Vector Bool M.t))

/-- The underlying coefficient list. -/
def val (x : GFE M) : List Bool := List.Vector.toList (n := M.t) x
lemma length_val (x : GFE M) : x.val.length = M.t := List.Vector.toList_length (n := M.t) x
/-- A residue from a list of length `t`. -/
def mk (l : List Bool) (h : l.length = M.t) : GFE M := (⟨l, h⟩ : List.Vector Bool M.t)
@[simp] lemma val_mk (l : List Bool) (h : l.length = M.t) : (mk l h : GFE M).val = l := rfl
lemma ext {x y : GFE M} (h : x.val = y.val) : x = y := Subtype.ext h

lemma card : Fintype.card (GFE M) = 2 ^ M.t := by
  show Fintype.card (List.Vector Bool M.t) = _; simp

instance : Zero (GFE M) := ⟨mk (List.replicate M.t false) (by simp)⟩
instance : One (GFE M) := ⟨mk (oneL M.t) (length_oneL _)⟩
instance : Add (GFE M) :=
  ⟨fun x y => mk (padd x.val y.val) (by rw [length_padd, length_val, length_val, max_self])⟩
instance : Neg (GFE M) := ⟨fun x => x⟩
instance : Sub (GFE M) := ⟨fun x y => x + y⟩
instance : Mul (GFE M) :=
  ⟨fun x y => mk (fmul M.c M.t x.val y.val) (length_fmul M.hc (length_val y) _)⟩

lemma zero_val : (0 : GFE M).val = List.replicate M.t false := rfl
lemma one_val : (1 : GFE M).val = oneL M.t := rfl
lemma add_val (x y : GFE M) : (x + y).val = padd x.val y.val := rfl
lemma mul_val (x y : GFE M) : (x * y).val = fmul M.c M.t x.val y.val := rfl
lemma neg_def (x : GFE M) : -x = x := rfl
lemma sub_def (x y : GFE M) : x - y = x + y := rfl

/-- Powers by repeated multiplication. -/
instance : Pow (GFE M) ℕ := ⟨fun x n => npowRec n x⟩
/-- The inverse `x^(2^t − 2)`, and `0⁻¹ = 0`. -/
instance : Inv (GFE M) := ⟨fun x => if x = 0 then 0 else x ^ (2 ^ M.t - 2)⟩
instance : Div (GFE M) := ⟨fun x y => x * y⁻¹⟩
instance : NatCast (GFE M) := ⟨fun n => if n % 2 = 0 then 0 else 1⟩
instance : IntCast (GFE M) := ⟨fun n => if n % 2 = 0 then 0 else 1⟩
instance : SMul ℕ (GFE M) := ⟨fun n x => if n % 2 = 0 then 0 else x⟩
instance : SMul ℤ (GFE M) := ⟨fun n x => if n % 2 = 0 then 0 else x⟩
instance : Pow (GFE M) ℤ := ⟨fun x n => match n with
  | Int.ofNat k => x ^ k
  | Int.negSucc k => (x ^ (k + 1))⁻¹⟩
instance : NNRatCast (GFE M) := ⟨fun q => (q.num : GFE M) / (q.den : GFE M)⟩
instance : RatCast (GFE M) := ⟨fun q => (q.num : GFE M) / (q.den : GFE M)⟩
instance : SMul ℚ≥0 (GFE M) := ⟨fun q x => (q : GFE M) * x⟩
instance : SMul ℚ (GFE M) := ⟨fun q x => (q : GFE M) * x⟩

/-- The residue in `AdjoinRoot (X^t + c)`. -/
noncomputable def phi (x : GFE M) : AdjoinRoot M.P := AdjoinRoot.mk M.P (toP x.val)

lemma phi_injective : Function.Injective (phi (M := M)) := by
  intro x y h
  unfold phi at h
  rw [AdjoinRoot.mk_eq_mk] at h
  have h0 := eq_zero_of_dvd_of_degree_lt h (by
    rw [M.degree_P]
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
    · have := degree_toP_lt x.val; rwa [length_val] at this
    · have := degree_toP_lt y.val; rwa [length_val] at this)
  exact ext (toP_inj (by rw [length_val, length_val]) (sub_eq_zero.1 h0))

lemma phi_surjective : Function.Surjective (phi (M := M)) := by
  intro z
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
  have hd : (g %ₘ M.P).degree < M.t := by rw [← M.degree_P]; exact degree_modByMonic_lt _ M.monic
  refine ⟨mk (coeffL (g %ₘ M.P) M.t) (length_coeffL _ _), ?_⟩
  unfold phi
  rw [val_mk, toP_coeffL hd, AdjoinRoot.mk_eq_mk, modByMonic_eq_sub_mul_div g M.P]
  exact ⟨-(g /ₘ M.P), by ring⟩

lemma two_AR : (2 : AdjoinRoot M.P) = 0 := by
  rw [← map_ofNat (AdjoinRoot.mk M.P) 2, two_eq_zero, map_zero]

lemma phi_zero : phi (0 : GFE M) = 0 := by simp [phi, zero_val, toP_replicate]
lemma phi_one : phi (1 : GFE M) = 1 := mk_oneL M
lemma phi_add (x y : GFE M) : phi (x + y) = phi x + phi y := by
  simp only [phi, add_val, toP_padd, map_add]
lemma phi_mul (x y : GFE M) : phi (x * y) = phi x * phi y := mk_fmul M (length_val y) _
lemma phi_neg (x : GFE M) : phi (-x) = -phi x := by
  rw [neg_def]; linear_combination phi x * (two_AR (M := M))
lemma phi_sub (x y : GFE M) : phi (x - y) = phi x - phi y := by
  rw [sub_def, phi_add]; linear_combination phi y * (two_AR (M := M))
lemma phi_npow (x : GFE M) : ∀ n : ℕ, phi (x ^ n) = phi x ^ n
  | 0 => phi_one
  | n + 1 => by
      show phi (npowRec n x * x) = _
      rw [phi_mul, show npowRec n x = x ^ n from rfl, phi_npow x n, pow_succ]

lemma natCast_AR (n : ℕ) : (n : AdjoinRoot M.P) = if n % 2 = 0 then 0 else 1 := by
  have h : (n : AdjoinRoot M.P) = 2 * (n / 2 : ℕ) + (n % 2 : ℕ) := by
    exact_mod_cast congrArg (Nat.cast (R := AdjoinRoot M.P)) (Nat.div_add_mod n 2).symm
  rw [h, two_AR, zero_mul, zero_add]
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [h2]

lemma intCast_AR (n : ℤ) : (n : AdjoinRoot M.P) = if n % 2 = 0 then 0 else 1 := by
  have h : (n : AdjoinRoot M.P) = 2 * (n / 2 : ℤ) + (n % 2 : ℤ) := by
    exact_mod_cast congrArg (Int.cast (R := AdjoinRoot M.P)) (Int.mul_ediv_add_emod n 2).symm
  rw [h, two_AR, zero_mul, zero_add]
  rcases Int.emod_two_eq_zero_or_one n with h2 | h2 <;> simp [h2]

lemma phi_natCast (n : ℕ) : phi (n : GFE M) = n := by
  rw [natCast_AR]; show phi (if n % 2 = 0 then 0 else 1) = _
  split_ifs <;> simp [phi_zero, phi_one]
lemma phi_intCast (n : ℤ) : phi (n : GFE M) = n := by
  rw [intCast_AR]; show phi (if n % 2 = 0 then 0 else 1) = _
  split_ifs <;> simp [phi_zero, phi_one]
lemma phi_nsmul (n : ℕ) (x : GFE M) : phi (n • x) = n • phi x := by
  rw [nsmul_eq_mul, natCast_AR]; show phi (if n % 2 = 0 then 0 else x) = _
  split_ifs <;> simp [phi_zero]
lemma phi_zsmul (n : ℤ) (x : GFE M) : phi (n • x) = n • phi x := by
  rw [zsmul_eq_mul, intCast_AR]; show phi (if n % 2 = 0 then 0 else x) = _
  split_ifs <;> simp [phi_zero]

lemma phi_eq_zero {x : GFE M} : phi x = 0 ↔ x = 0 :=
  ⟨fun h => phi_injective (h.trans phi_zero.symm), fun h => h ▸ phi_zero⟩

/-- The coefficient vector: an explicit bijection `GFE M ≃ F₂ᵗ`. -/
def coeffEquiv : GFE M ≃ (Fin M.t → ZMod 2) where
  toFun x j := bit (x.val[j]'(by rw [length_val]; exact j.isLt))
  invFun f := mk (List.ofFn fun j => decide (f j = 1)) (by simp)
  left_inv x := ext (List.ext_getElem (by simp [length_val]) fun n h1 h2 => by
    simp only [val_mk, List.getElem_ofFn, decide_bit]; rfl)
  right_inv f := funext fun j => by simp [bit_decide]

/-- The residue whose coefficients are the binary digits of `n`. -/
def binVec (n : ℕ) : GFE M := mk (List.ofFn fun j : Fin M.t => n.testBit j) (by simp)

lemma binVec_inj {n n' : ℕ} (hn : n < 2 ^ M.t) (hn' : n' < 2 ^ M.t)
    (h : (binVec n : GFE M) = binVec n') : n = n' := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  by_cases hj : j < M.t
  · have := congrArg (fun x : GFE M => x.val[j]?) h
    simpa [binVec, List.getElem?_ofFn, hj] using this
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hn' (Nat.pow_le_pow_right (by norm_num) (by omega)))]


/-! The field structure, given irreducibility. -/

variable [hP : Fact (Irreducible M.P)]

/-- The residues are finite with `2^t` elements; as a local instance on `AdjoinRoot`. -/
@[instance_reducible] noncomputable def fintypeAR : Fintype (AdjoinRoot M.P) :=
  Fintype.ofBijective _ ⟨phi_injective (M := M), phi_surjective⟩

lemma t_pos : 1 ≤ M.t := by
  by_contra h
  have h0 : M.t = 0 := by omega
  have : M.P = 1 := by
    rw [Mod2.P, h0, List.eq_nil_of_length_eq_zero (M.hc.trans h0)]; simp
  exact hP.out.not_isUnit (this ▸ isUnit_one)

lemma phi_inv (x : GFE M) : phi x⁻¹ = (phi x)⁻¹ := by
  show phi (if x = 0 then 0 else x ^ (2 ^ M.t - 2)) = _
  split_ifs with h
  · rw [h, phi_zero, inv_zero]
  · let _ := fintypeAR (M := M)
    have hc : Fintype.card (AdjoinRoot M.P) = 2 ^ M.t := by
      rw [← card (M := M)]; exact Fintype.card_of_bijective ⟨phi_injective, phi_surjective⟩ |>.symm
    have hx : phi x ≠ 0 := fun h' => h (phi_eq_zero.1 h')
    have h1 := FiniteField.pow_card_sub_one_eq_one (phi x) hx
    rw [hc] at h1
    have h2 : 2 ≤ 2 ^ M.t := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ M.t := Nat.pow_le_pow_right (by norm_num) t_pos
    rw [phi_npow]; refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, show 2 ^ M.t - 2 + 1 = 2 ^ M.t - 1 by omega, h1]

lemma phi_div (x y : GFE M) : phi (x / y) = phi x / phi y := by
  show phi (x * y⁻¹) = _; rw [phi_mul, phi_inv, div_eq_mul_inv]
lemma phi_zpow (x : GFE M) : ∀ n : ℤ, phi (x ^ n) = phi x ^ n
  | Int.ofNat k => by show phi (x ^ k) = _; rw [phi_npow]; simp
  | Int.negSucc k => by show phi ((x ^ (k + 1))⁻¹) = _; rw [phi_inv, phi_npow, zpow_negSucc]
lemma phi_nnratCast (q : ℚ≥0) : phi (q : GFE M) = q := by
  show phi ((q.num : GFE M) / (q.den : GFE M)) = _
  rw [phi_div, phi_natCast, phi_natCast, NNRat.cast_def]
lemma phi_ratCast (q : ℚ) : phi (q : GFE M) = q := by
  show phi ((q.num : GFE M) / (q.den : GFE M)) = _
  rw [phi_div, phi_intCast, phi_natCast, Rat.cast_def]
lemma phi_nnqsmul (q : ℚ≥0) (x : GFE M) : phi (q • x) = q • phi x := by
  show phi ((q : GFE M) * x) = _; rw [phi_mul, phi_nnratCast, NNRat.smul_def]
lemma phi_qsmul (q : ℚ) (x : GFE M) : phi (q • x) = q • phi x := by
  show phi ((q : GFE M) * x) = _; rw [phi_mul, phi_ratCast, Rat.smul_def]

/-- **The field `F_{2^t}` on bit vectors**, for an irreducible modulus. All operations are the
explicit list programs above. -/
noncomputable abbrev fieldAux : Field (GFE M) :=
  phi_injective.field _ phi_zero phi_one phi_add phi_mul phi_neg phi_sub phi_inv phi_div
    phi_nsmul phi_zsmul phi_nnqsmul phi_qsmul phi_npow phi_zpow phi_natCast phi_intCast
    phi_nnratCast phi_ratCast

/-- **The field `F_{2^t}` on bit vectors.** Every data field is the explicit list program; the
axioms are those of `fieldAux` (the pullback along `phi`). -/
instance instField : Field (GFE M) :=
  { zero := 0, one := 1, add := (· + ·), mul := (· * ·), neg := Neg.neg, sub := (· - ·),
    inv := Inv.inv, div := (· / ·), nsmul := (· • ·), zsmul := (· • ·), npow := fun n x => x ^ n,
    zpow := fun n x => x ^ n, natCast := Nat.cast, intCast := Int.cast,
    nnratCast := NNRat.cast, ratCast := Rat.cast, nnqsmul := (· • ·), qsmul := (· • ·),
    add_assoc := fieldAux.add_assoc,
    zero_add := fieldAux.zero_add,
    add_zero := fieldAux.add_zero,
    add_comm := fieldAux.add_comm,
    mul_assoc := fieldAux.mul_assoc,
    one_mul := fieldAux.one_mul,
    mul_one := fieldAux.mul_one,
    zero_mul := fieldAux.zero_mul,
    mul_zero := fieldAux.mul_zero,
    left_distrib := fieldAux.left_distrib,
    right_distrib := fieldAux.right_distrib,
    neg_add_cancel := fieldAux.neg_add_cancel,
    mul_comm := fieldAux.mul_comm,
    exists_pair_ne := fieldAux.exists_pair_ne,
    mul_inv_cancel := fieldAux.mul_inv_cancel,
    inv_zero := fieldAux.inv_zero,
    nsmul_zero := fieldAux.nsmul_zero,
    nsmul_succ := fieldAux.nsmul_succ,
    natCast_zero := fieldAux.natCast_zero,
    natCast_succ := fieldAux.natCast_succ,
    sub_eq_add_neg := fieldAux.sub_eq_add_neg,
    zsmul_zero' := fieldAux.zsmul_zero',
    zsmul_succ' := fieldAux.zsmul_succ',
    zsmul_neg' := fieldAux.zsmul_neg',
    intCast_ofNat := fieldAux.intCast_ofNat,
    intCast_negSucc := fieldAux.intCast_negSucc,
    npow_zero := fieldAux.npow_zero,
    npow_succ := fieldAux.npow_succ,
    div_eq_mul_inv := fieldAux.div_eq_mul_inv,
    zpow_zero' := fieldAux.zpow_zero',
    zpow_succ' := fieldAux.zpow_succ',
    zpow_neg' := fieldAux.zpow_neg',
    nnratCast_def := fieldAux.nnratCast_def,
    ratCast_def := fieldAux.ratCast_def,
    nnqsmul_def := fieldAux.nnqsmul_def,
    qsmul_def := fieldAux.qsmul_def }

/-- `GFE M ≃+* AdjoinRoot (X^t + c)`. -/
noncomputable def ringEquiv : GFE M ≃+* AdjoinRoot M.P :=
  RingEquiv.ofBijective
    (RingHom.mk ⟨⟨phi, phi_one⟩, phi_mul⟩ phi_zero phi_add)
    ⟨phi_injective, phi_surjective⟩

lemma ringEquiv_apply (x : GFE M) : ringEquiv x = phi x := rfl

lemma char2 : (1 : GFE M) + 1 = 0 := phi_injective (by rw [phi_add, phi_one, phi_zero, one_add_one_eq_two, two_AR])

end GFE

/-! ### Finding an irreducible modulus -/

/-- Little-endian increment modulo `2^n` (`n` the length). -/
def incL : List Bool → List Bool
  | [] => []
  | b :: l => if b then false :: incL l else true :: l

lemma length_incL : ∀ l : List Bool, (incL l).length = l.length
  | [] => rfl
  | b :: l => by cases b <;> simp [incL, length_incL l]

open Complexity in
lemma bv_lt : ∀ l : List Bool, bv l < 2 ^ l.length
  | [] => by simp
  | b :: l => by have := bv_lt l; cases b <;> simp [pow_succ] <;> omega

open Complexity in
lemma bv_incL : ∀ l : List Bool, bv (incL l) = (bv l + 1) % 2 ^ l.length
  | [] => by simp [incL]
  | false :: l => by
      have := bv_lt l
      simp only [incL, Bool.false_eq_true, ↓reduceIte, bv_cons, List.length_cons]
      rw [Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]; omega
  | true :: l => by
      simp only [incL, ↓reduceIte, bv_cons, List.length_cons, bv_incL l, Bool.false_eq_true]
      rw [show 1 + 2 * bv l + 1 = 2 * (bv l + 1) by ring, pow_succ, mul_comm (2 ^ l.length) 2,
        Nat.mul_mod_mul_left]; simp

open Complexity in
lemma bv_inj : ∀ {l m : List Bool}, l.length = m.length → bv l = bv m → l = m
  | [], [], _, _ => rfl
  | a :: l, b :: m, h, h' => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [bv_cons] at h'
      have hab : a = b := by
        cases a <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h' <;>
          first | rfl | omega
      subst hab
      rw [bv_inj h (by cases a <;> simp only [Bool.false_eq_true, ↓reduceIte] at h' <;> omega)]

/-- The `k`-th list of length `n`: `k` increments of the zero list. -/
def enumL (n k : ℕ) : List Bool := incL^[k] (List.replicate n false)

lemma length_enumL (n k : ℕ) : (enumL n k).length = n := by
  induction k with
  | zero => simp [enumL]
  | succ k ih => rw [enumL, Function.iterate_succ_apply', length_incL]; exact ih

open Complexity in
lemma bv_enumL (n k : ℕ) : bv (enumL n k) = k % 2 ^ n := by
  induction k with
  | zero => simp [enumL, bv_replicate_false]
  | succ k ih =>
      rw [enumL, Function.iterate_succ_apply', bv_incL]
      change (bv (enumL n k) + 1) % 2 ^ (enumL n k).length = _
      rw [ih, length_enumL, Nat.mod_add_mod]

lemma enumL_surj {n : ℕ} {l : List Bool} (h : l.length = n) : enumL n (Complexity.bv l) = l :=
  bv_inj (by rw [length_enumL, h]) (by
    rw [bv_enumL, Nat.mod_eq_of_lt (by have := bv_lt l; rwa [h] at this)])

/-- All lists of length `n`, in counting order. -/
def allL (n : ℕ) : List (List Bool) := (List.range (2 ^ n)).map (enumL n)

lemma mem_allL {n : ℕ} {l : List Bool} : l ∈ allL n ↔ l.length = n := by
  constructor
  · rintro hl; obtain ⟨k, -, rfl⟩ := List.mem_map.1 hl; exact length_enumL n k
  · intro h
    exact List.mem_map.2 ⟨_, List.mem_range.2 (by have := bv_lt l; rwa [h] at this),
      enumL_surj h⟩

lemma length_allL (n : ℕ) : (allL n).length = 2 ^ n := by simp [allL]

/-- The irreducibility test: `t ≥ 1` and no monic polynomial of degree `d ∈ [1, t − 1]` divides
`X^t + c`; divisibility by `X^d + e` is tested by the reduction `red e d`. -/
def isIrrL (t : ℕ) (c : List Bool) : Bool :=
  decide (1 ≤ t) && (List.range t).all fun d =>
    decide (d = 0) || (allL d).all fun e => decide (red e d (c ++ [true]) ≠ List.replicate d false)

/-- The test decides irreducibility. -/
theorem isIrrL_iff (M : Mod2) : isIrrL M.t M.c = true ↔ Irreducible M.P := by
  have hdvd : ∀ (d : ℕ) (e : List Bool) (he : e.length = d),
      (⟨d, e, he⟩ : Mod2).P ∣ M.P ↔ red e d (M.c ++ [true]) = List.replicate d false := by
    intro d e he; rw [← M.toP_c_append]; exact dvd_iff_red ⟨d, e, he⟩ _
  simp only [isIrrL, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
  rw [M.monic.irreducible_iff_natDegree]
  constructor
  · rintro ⟨ht, h⟩
    refine ⟨fun h1 => ?_, fun f g hf hg hfg => ?_⟩
    · have := congrArg natDegree h1; rw [M.natDegree_P, natDegree_one] at this; omega
    · by_contra hne
      push Not at hne
      have hdeg : f.natDegree + g.natDegree = M.t := by
        rw [← hf.natDegree_mul hg, hfg, M.natDegree_P]
      have hlt : f.natDegree < M.t := by omega
      have hd : (f - X ^ f.natDegree).degree < (f.natDegree : WithBot ℕ) := by
        rw [degree_lt_iff_coeff_zero]; intro n hn
        rw [coeff_sub, coeff_X_pow]
        rcases (Nat.le_iff_lt_or_eq.1 hn) with hn | rfl
        · rw [ite_eq_right_iff.2 (fun h => absurd h hn.ne'), coeff_eq_zero_of_natDegree_lt hn, sub_zero]
        · rw [ite_eq_left_iff.2 (fun h => absurd rfl h), hf.coeff_natDegree, sub_self]
      obtain ⟨e, he, hte⟩ := exists_toP hd
      have hfe : (⟨f.natDegree, e, he⟩ : Mod2).P = f := by simp [Mod2.P, hte]
      rcases h f.natDegree hlt with h0 | h1
      · exact hne.1 h0
      · have hfd : (⟨f.natDegree, e, he⟩ : Mod2).P ∣ M.P := by rw [hfe]; exact ⟨g, hfg.symm⟩
        exact h1 e (mem_allL.2 he) ((hdvd _ e he).1 hfd)
  · rintro ⟨hne1, h⟩
    refine ⟨?_, fun d hd => ?_⟩
    · by_contra h0
      apply hne1
      have : M.t = 0 := by omega
      rw [Mod2.P, this, List.eq_nil_of_length_eq_zero (M.hc.trans this)]; simp
    · by_cases hd0 : d = 0
      · exact Or.inl hd0
      · refine Or.inr fun e he hred => ?_
        have he' := mem_allL.1 he
        obtain ⟨g, hg⟩ := (hdvd d e he').2 hred
        have hQ := (⟨d, e, he'⟩ : Mod2).monic
        have hgm : g.Monic := hQ.of_mul_monic_left (hg ▸ M.monic)
        rcases h _ g hQ hgm hg.symm with h1 | h1
        · rw [Mod2.natDegree_P] at h1; exact hd0 h1
        · have := hQ.natDegree_mul hgm
          rw [← hg, M.natDegree_P, Mod2.natDegree_P, h1] at this
          change M.t = d + 0 at this; omega

/-- An irreducible monic polynomial of each degree `t ≥ 1` over `F₂`. -/
theorem exists_irr {t : ℕ} (ht : 1 ≤ t) : ∃ c ∈ allL t, isIrrL t c = true := by
  let pb := Field.powerBasisOfFiniteOfSeparable (ZMod 2) (GaloisField 2 t)
  have hdeg : (minpoly (ZMod 2) pb.gen).natDegree = t := by
    rw [pb.natDegree_minpoly, ← pb.finrank, GaloisField.finrank 2 (by omega)]
  have hm := minpoly.monic pb.isIntegral_gen
  have hd : (minpoly (ZMod 2) pb.gen - X ^ t).degree < (t : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]; intro n hn
    rw [coeff_sub, coeff_X_pow]
    rcases (Nat.le_iff_lt_or_eq.1 hn) with hn | rfl
    · rw [ite_eq_right_iff.2 (fun h => absurd h hn.ne'), coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hn), sub_zero]
    · have := hm.coeff_natDegree; rw [hdeg] at this; rw [ite_eq_left_iff.2 (fun h => absurd rfl h), this, sub_self]
  obtain ⟨c, hc, hcp⟩ := exists_toP hd
  refine ⟨c, mem_allL.2 hc, ?_⟩
  have hP : (⟨t, c, hc⟩ : Mod2).P = minpoly (ZMod 2) pb.gen := by
    rw [Mod2.P, hcp]; ring
  exact (isIrrL_iff ⟨t, c, hc⟩).2 (hP ▸ minpoly.irreducible pb.isIntegral_gen)

/-- The first `c` in the order of `allL t` with `X^t + c` irreducible. -/
def firstIrr (t : ℕ) : List Bool := ((allL t).find? (isIrrL t)).getD (List.replicate t false)

lemma firstIrr_spec {t : ℕ} (ht : 1 ≤ t) : firstIrr t ∈ allL t ∧ isIrrL t (firstIrr t) = true := by
  obtain ⟨c, hc, hirr⟩ := exists_irr ht
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨c, hc, hirr⟩)
  rw [firstIrr, hc', Option.getD_some]
  exact ⟨List.mem_of_find?_eq_some hc', List.find?_some hc'⟩

lemma length_firstIrr (t : ℕ) : (firstIrr t).length = t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · unfold firstIrr
    cases h : (allL 0).find? (isIrrL 0) with
    | none => rfl
    | some c => exact mem_allL.1 (List.mem_of_find?_eq_some h)
  · exact mem_allL.1 (firstIrr_spec ht).1

/-- **The standard modulus** of degree `t`: `X^t + firstIrr t`. -/
def stdMod (t : ℕ) : Mod2 := ⟨t, firstIrr t, length_firstIrr t⟩

theorem stdMod_irr {t : ℕ} (ht : 1 ≤ t) : Irreducible (stdMod t).P :=
  (isIrrL_iff (stdMod t)).1 (firstIrr_spec ht).2

/-- A kernel-checked instance of the search: `X^4 + X + 1`. -/
example : firstIrr 4 = [true, true, false, false] := by decide

end Lemmata.PolyhedralPPAD.GF2
