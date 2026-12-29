module

public import Lemmata.PolyhedralPPAD.Complexity.PDDecMat

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Binary subtraction, floor division and integer square root

`Complexity/Binary.lean` gives little-endian binary naturals
with `+`, `·`, `<` and a zero test, and `PDDec.lowBits` gives `x − y` for `y ≤ x` (two's
complement). This file adds, as `Poly` bit-stack programs on all codes:

* `subB`: truncated subtraction, `bv_subB : bv (subB xs ys) = bv xs - bv ys`,
  `length_subB_le` (`≤ max`);
* `divB`: restoring long division, MSB first, `bv_divB : bv (divB xs ys) = bv xs / bv ys`
  (`0` when `bv ys = 0`), `length_divB_le` (`≤ |xs|`);
* `sqrtB`: the pairwise digit recurrence `√(4n + r) ∈ {2√n, 2√n + 1}` (`sqrt_four_mul_add`),
  `bv_sqrtB : bv (sqrtB xs) = Nat.sqrt (bv xs)`, `length_sqrtB_le` (`≤ |xs|`).
-/

namespace Lemmata.PolyhedralPPAD.Complexity

open Superstring.BitCode

/-! ### Truncated subtraction -/

/-- `bv xs - bv ys` (truncated). -/
def subB (xs ys : List Bool) : List Bool := if gtB ys xs then [] else PDDec.lowBits (xs, ys)

theorem bv_subB (xs ys : List Bool) : bv (subB xs ys) = bv xs - bv ys := by
  unfold subB
  by_cases h : gtB ys xs
  · simp only [h, ↓reduceIte, bv_nil]; rw [gtB_eq] at h; simp at h; omega
  · have h' : bv ys ≤ bv xs := by rw [gtB_eq] at h; simpa using h
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    have := PDDec.lowBits_ok (xs, ys) (by simp [PDDec.val]; exact_mod_cast h')
    simp only [PDDec.val] at this
    omega

theorem length_subB_le (xs ys : List Bool) :
    (subB xs ys).length ≤ max xs.length ys.length := by
  unfold subB PDDec.lowBits
  split
  · simp
  · exact (List.length_take_le _ _).trans (le_of_eq rfl)

/-! ### Long division -/

/-- One restoring step: shift in the next (lower) bit `x`, subtract `ys` if possible. -/
def divStepB (ys : List Bool) (s : List Bool × List Bool) (x : Bool) : List Bool × List Bool :=
  if gtB ys (x :: s.1) then (x :: s.1, false :: s.2) else (subB (x :: s.1) ys, true :: s.2)

/-- Remainder and quotient, the bits of `xs` read from the top. -/
def divRB (xs ys : List Bool) : List Bool × List Bool := xs.reverse.foldl (divStepB ys) ([], [])

/-- `bv xs / bv ys`, and `0` when `bv ys = 0`. -/
def divB (xs ys : List Bool) : List Bool := if zeroB ys then [] else (divRB xs ys).2

lemma divRB_cons (x : Bool) (xs ys : List Bool) :
    divRB (x :: xs) ys = divStepB ys (divRB xs ys) x := by
  simp [divRB, List.foldl_append]

lemma divmod_step {a Y e : ℕ} (hY : 0 < Y) (he : e ≤ 1) :
    (e + 2 * (a % Y) < Y → (e + 2 * a) % Y = e + 2 * (a % Y) ∧ (e + 2 * a) / Y = 2 * (a / Y)) ∧
    (Y ≤ e + 2 * (a % Y) →
      (e + 2 * a) % Y = e + 2 * (a % Y) - Y ∧ (e + 2 * a) / Y = 2 * (a / Y) + 1) := by
  have hr : a % Y < Y := Nat.mod_lt _ hY
  have hdm : a % Y + Y * (a / Y) = a := Nat.mod_add_div a Y
  constructor
  · intro h
    have := (Nat.div_mod_unique hY (a := e + 2 * a) (d := 2 * (a / Y))
      (c := e + 2 * (a % Y))).2 ⟨by nlinarith, h⟩
    exact ⟨this.2, this.1⟩
  · intro h
    have := (Nat.div_mod_unique hY (a := e + 2 * a) (d := 2 * (a / Y) + 1)
      (c := e + 2 * (a % Y) - Y)).2 ⟨by rw [mul_add, mul_one]; zify [h]; nlinarith,
        by omega⟩
    exact ⟨this.2, this.1⟩

theorem divRB_spec (ys : List Bool) (hy : 0 < bv ys) : ∀ xs : List Bool,
    bv (divRB xs ys).1 = bv xs % bv ys ∧ bv (divRB xs ys).2 = bv xs / bv ys
  | [] => by simp [divRB]
  | x :: xs => by
    obtain ⟨h1, h2⟩ := divRB_spec ys hy xs
    have hx : (if x then 1 else 0) ≤ 1 := by split <;> omega
    obtain ⟨hlt, hge⟩ := divmod_step (a := bv xs) hy hx
    rw [divRB_cons, divStepB]
    split
    · rename_i hg
      rw [gtB_eq, bv_cons, h1] at hg
      simp only [decide_eq_true_eq] at hg
      simp only [bv_cons, h1, h2]
      obtain ⟨h3, h4⟩ := hlt hg
      exact ⟨h3.symm, by rw [h4]; simp⟩
    · rename_i hg
      rw [gtB_eq, bv_cons, h1] at hg
      simp only [decide_eq_true_eq, not_lt] at hg
      simp only [bv_cons, bv_subB, h1, h2, ↓reduceIte]
      obtain ⟨h3, h4⟩ := hge hg
      exact ⟨h3.symm, by rw [h4]; ring⟩

theorem bv_divB (xs ys : List Bool) : bv (divB xs ys) = bv xs / bv ys := by
  unfold divB
  by_cases h : zeroB ys
  · simp only [h, ↓reduceIte, bv_nil]; rw [zeroB_eq] at h; simp only [decide_eq_true_eq] at h; simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; rw [zeroB_eq] at h
    simp only [decide_eq_true_eq] at h
    exact (divRB_spec ys (Nat.pos_of_ne_zero h) xs).2

lemma length_foldl_divStepB (ys : List Bool) : ∀ (Q : List Bool) (s : List Bool × List Bool),
    (Q.foldl (divStepB ys) s).1.length ≤ max s.1.length ys.length + Q.length ∧
    (Q.foldl (divStepB ys) s).2.length = s.2.length + Q.length
  | [], s => by simp
  | x :: Q, s => by
    obtain ⟨h1, h2⟩ := length_foldl_divStepB ys Q (divStepB ys s x)
    have h3 : (divStepB ys s x).1.length ≤ max s.1.length ys.length + 1 := by
      unfold divStepB
      split
      · simp
      · have := length_subB_le (x :: s.1) ys
        simp only [List.length_cons] at this; dsimp only; omega
    have h4 : (divStepB ys s x).2.length = s.2.length + 1 := by
      unfold divStepB; split <;> simp
    simp only [List.foldl_cons, List.length_cons]
    exact ⟨by omega, by omega⟩

theorem length_divB_le (xs ys : List Bool) : (divB xs ys).length ≤ xs.length := by
  unfold divB divRB
  split
  · simp
  · have := (length_foldl_divStepB ys xs.reverse ([], [])).2
    simp only [List.length_nil, List.length_reverse, zero_add] at this; omega

/-! ### Integer square root -/

theorem sqrt_four_mul_add (n r : ℕ) (hr : r < 4) :
    Nat.sqrt (4 * n + r) =
      if (2 * Nat.sqrt n + 1) * (2 * Nat.sqrt n + 1) ≤ 4 * n + r then 2 * Nat.sqrt n + 1
      else 2 * Nat.sqrt n := by
  set s := Nat.sqrt n
  have h1 : s * s ≤ n := Nat.sqrt_le n
  have h2 : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
  split
  · rename_i h
    symm; rw [Nat.eq_sqrt]; constructor
    · exact h
    · nlinarith
  · rename_i h
    symm; rw [Nat.eq_sqrt]; constructor
    · nlinarith
    · rw [not_le] at h; nlinarith

/-- State `(m, s, pending?, pending bit)`: `m` the bits read, `s` the root of `bv m`. -/
abbrev SqState := (List Bool × List Bool) × (Bool × Bool)

/-- Read the next lower bit; every second bit completes a pair and updates the root. -/
def sqrtStepB (st : SqState) (x : Bool) : SqState :=
  if st.2.1 then
    let m := x :: st.2.2 :: st.1.1
    let t := true :: st.1.2
    ((m, if gtB (mulB t t) m then false :: st.1.2 else true :: st.1.2), (false, false))
  else (st.1, (true, x))

/-- Pad to even length. -/
def evenB (xs : List Bool) : List Bool := if xs.length % 2 = 0 then xs else xs ++ [false]

/-- `Nat.sqrt (bv xs)`. -/
def sqrtB (xs : List Bool) : List Bool :=
  ((evenB xs).reverse.foldl sqrtStepB (([], []), (false, false))).1.2

lemma bv_append_false (xs : List Bool) : bv (xs ++ [false]) = bv xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

lemma bv_evenB (xs : List Bool) : bv (evenB xs) = bv xs := by
  unfold evenB; split
  · rfl
  · exact bv_append_false xs

lemma even_evenB (xs : List Bool) : (evenB xs).length % 2 = 0 := by
  unfold evenB; split
  · assumption
  · simp; omega

lemma length_evenB (xs : List Bool) : (evenB xs).length ≤ xs.length + 1 := by
  unfold evenB; split <;> simp

theorem sqrt_fold : ∀ xs : List Bool, xs.length % 2 = 0 →
    (xs.reverse.foldl sqrtStepB (([], []), (false, false))).1.1 = xs ∧
    bv (xs.reverse.foldl sqrtStepB (([], []), (false, false))).1.2 = Nat.sqrt (bv xs) ∧
    (xs.reverse.foldl sqrtStepB (([], []), (false, false))).2 = (false, false) ∧
    2 * (xs.reverse.foldl sqrtStepB (([], []), (false, false))).1.2.length = xs.length
  | [], _ => by simp
  | [_], h => by simp at h
  | a :: b :: t, h => by
    have ht : t.length % 2 = 0 := by simp at h; omega
    obtain ⟨h1, h2, h3, h4⟩ := sqrt_fold t ht
    set st := t.reverse.foldl sqrtStepB (([], []), (false, false)) with hst
    have he : (a :: b :: t).reverse.foldl sqrtStepB (([], []), (false, false)) =
        sqrtStepB (sqrtStepB st b) a := by simp [hst, List.foldl_append]
    rw [he]
    obtain ⟨⟨m, s⟩, ⟨p, q⟩⟩ := st
    simp only [Prod.mk.injEq] at h1 h3 h4
    obtain ⟨rfl, rfl⟩ := h3
    subst h1
    have hstep : sqrtStepB (sqrtStepB ((m, s), (false, false)) b) a =
        ((a :: b :: m, if gtB (mulB (true :: s) (true :: s)) (a :: b :: m) then false :: s
          else true :: s), (false, false)) := rfl
    rw [hstep]
    refine ⟨rfl, ?_, rfl, ?_⟩
    · have hv : bv (a :: b :: m) =
          4 * bv m + ((if a then 1 else 0) + 2 * (if b then 1 else 0)) := by
        simp only [bv_cons]; ring
      have hr : (if a then 1 else 0) + 2 * (if b then 1 else 0) < 4 := by
        split <;> split <;> omega
      have hs : bv s = Nat.sqrt (bv m) := h2
      have key := sqrt_four_mul_add (bv m) _ hr
      rw [← hv] at key
      have hb : bv (true :: s) = 2 * Nat.sqrt (bv m) + 1 := by
        simp only [bv_cons, ↓reduceIte, hs]; ring
      rw [key, gtB_eq, bv_mulB, hb]
      by_cases hc : (2 * Nat.sqrt (bv m) + 1) * (2 * Nat.sqrt (bv m) + 1) ≤ bv (a :: b :: m)
      · have : ¬ bv (a :: b :: m) < (2 * Nat.sqrt (bv m) + 1) * (2 * Nat.sqrt (bv m) + 1) :=
          not_lt.2 hc
        simp only [this, decide_false, Bool.false_eq_true, ↓reduceIte, hc]
        exact hb
      · have : bv (a :: b :: m) < (2 * Nat.sqrt (bv m) + 1) * (2 * Nat.sqrt (bv m) + 1) :=
          lt_of_not_ge hc
        simp only [this, decide_true, ↓reduceIte, hc]
        simp only [bv_cons, Bool.false_eq_true, ↓reduceIte, hs]; ring
    · split <;> simp only [List.length_cons] <;> omega

theorem bv_sqrtB (xs : List Bool) : bv (sqrtB xs) = Nat.sqrt (bv xs) := by
  rw [sqrtB, (sqrt_fold (evenB xs) (even_evenB xs)).2.1, bv_evenB]

theorem length_sqrtB_le (xs : List Bool) : (sqrtB xs).length ≤ xs.length := by
  have := (sqrt_fold (evenB xs) (even_evenB xs)).2.2.2
  have h2 := length_evenB xs
  unfold sqrtB; omega

/-! ### Sizes of the folds from any state -/

lemma length_foldl_sqrtStepB : ∀ (Q : List Bool) (st : SqState),
    (Q.foldl sqrtStepB st).1.1.length ≤ st.1.1.length + 2 * Q.length ∧
    (Q.foldl sqrtStepB st).1.2.length ≤ st.1.2.length + Q.length
  | [], st => by simp
  | x :: Q, st => by
    obtain ⟨h1, h2⟩ := length_foldl_sqrtStepB Q (sqrtStepB st x)
    have h3 : (sqrtStepB st x).1.1.length ≤ st.1.1.length + 2 ∧
        (sqrtStepB st x).1.2.length ≤ st.1.2.length + 1 := by
      unfold sqrtStepB; split
      · simp only [List.length_cons]; split <;> simp
      · simp
    simp only [List.foldl_cons, List.length_cons]
    omega

end Lemmata.PolyhedralPPAD.Complexity

namespace Lemmata.PolyhedralPPAD.Superstring.BitCode.Poly

open Lemmata.PolyhedralPPAD.Complexity

theorem binSub : Poly (fun p : List Bool × List Bool => subB p.1 p.2) := by
  unfold subB
  exact Poly.ite (gtBFn snd fst) (const []) PDDec.poly_lowBits

@[fun_prop] theorem subBFn {α : Type} [Coded α] {f g : α → List Bool} (hf : Poly f)
    (hg : Poly g) : Poly (fun a => subB (f a) (g a)) := binSub.comp (hf.pair hg)

/-- The division step with the divisor carried in the state. -/
def divStep' (s : List Bool × (List Bool × List Bool)) (x : Bool) :
    List Bool × (List Bool × List Bool) := (s.1, divStepB s.1 s.2 x)

lemma foldl_divStep' (Q ys : List Bool) (s : List Bool × List Bool) :
    Q.foldl divStep' (ys, s) = (ys, Q.foldl (divStepB ys) s) := by
  induction Q generalizing s with
  | nil => rfl
  | cons q Q ih => exact ih _

theorem binDiv : Poly (fun p : List Bool × List Bool => divB p.1 p.2) := by
  have hf : Poly (fun p : (List Bool × (List Bool × List Bool)) × Bool => divStep' p.1 p.2) := by
    unfold divStep' divStepB; fun_prop
  have hfold := foldl hf (3 * Polynomial.X) (by
    intro Q s j
    rcases s with ⟨ys, r, q⟩
    rw [foldl_divStep']
    obtain ⟨h1, h2⟩ := length_foldl_divStepB ys (Q.take j) (r, q)
    rw [← Prod.eta ((Q.take j).foldl (divStepB ys) (r, q))]
    have h3 : (Q.take j).length ≤ Q.length := List.length_take_le' j Q
    simp only [bitSize_prod, bitSize_bools, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X] at h1 h2 ⊢
    omega)
  have h := snd.comp (snd.comp (hfold.comp ((reverse.comp fst).pair
    (snd.pair (const (([], []) : List Bool × List Bool))))))
  have h' := Poly.ite (zeroBFn snd) (const []) h
  convert h' using 1
  funext p
  simp only [divB, divRB, Function.comp_apply, foldl_divStep']

@[fun_prop] theorem divBFn {α : Type} [Coded α] {f g : α → List Bool} (hf : Poly f)
    (hg : Poly g) : Poly (fun a => divB (f a) (g a)) := binDiv.comp (hf.pair hg)

theorem binEven : Poly evenB := by
  have h := Poly.ite (eqFn (mod.comp (length.pair (const 2))) (const 0)) id
    (append.comp (id.pair (const [false])))
  convert h using 1
  funext xs; simp [evenB]

theorem binSqrt : Poly sqrtB := by
  have hf : Poly (fun p : SqState × Bool => sqrtStepB p.1 p.2) := by
    unfold sqrtStepB; fun_prop
  have hfold := foldl hf (5 * Polynomial.X) (by
    intro Q st j
    obtain ⟨h1, h2⟩ := length_foldl_sqrtStepB (Q.take j) st
    have h3 : (Q.take j).length ≤ Q.length := List.length_take_le' j Q
    rcases st with ⟨⟨m, s⟩, ⟨p, q⟩⟩
    rw [← Prod.eta ((Q.take j).foldl sqrtStepB ((m, s), (p, q))),
      ← Prod.eta ((Q.take j).foldl sqrtStepB ((m, s), (p, q))).1]
    have hb : ∀ b : Bool, bitSize b = 1 := fun _ => rfl
    have hbb : ∀ u : Bool × Bool, bitSize u = 2 := fun u => by
      rcases u with ⟨u, v⟩; simp [bitSize_prod, hb]
    simp only [bitSize_prod, bitSize_bools, hbb, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X] at h1 h2 ⊢
    omega)
  have h := snd.comp (fst.comp (hfold.comp ((reverse.comp binEven).pair
    (const ((([], []), (false, false)) : SqState)))))
  convert h using 1
  funext xs; rfl

@[fun_prop] theorem sqrtBFn {α : Type} [Coded α] {f : α → List Bool} (hf : Poly f) :
    Poly (fun a => sqrtB (f a)) := binSqrt.comp hf

end Lemmata.PolyhedralPPAD.Superstring.BitCode.Poly
