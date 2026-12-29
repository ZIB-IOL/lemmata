module

public import Lemmata.PolyhedralPPAD.Complexity.GF2

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The arithmetic of `F_{2^t}` on the bit-stack machine

Level III, cost model for `Complexity/GF2.lean`. Every routine of the explicit field is shown to
be `Poly` (a finite bit-stack program, in time polynomial in the encoded input; see
`Complexity/BitCode`). The inputs are the modulus `(c, t)` and the operands as `List Bool`.

* `padd` (`poly_padd`), `mulXmod` (`poly_mulXmod`), the Horner product `fmul` (`poly_fmul`),
  the reduction `red` (`poly_red`), the inverse by square-and-multiply `finvL` (`poly_finvL`,
  `t − 1` squarings; `finvL_eq`: it is the inverse of the field).
* The search. Enumerating `2^t` candidates is not polynomial in `t`, so the search takes a unary
  budget `N`. `isIrrB t N` and `firstIrrB t N` range over `enumL d k`, `k < N`. If `2^t ≤ N`
  they agree with `isIrrL` and `firstIrr` (`isIrrB_eq`, `firstIrrB_eq`). Both are `Poly` in
  `(t, N, c)` (`poly_isIrrB`, `poly_firstIrrB`). For the encoding, `2^t ≤ 16κ²`, so a budget
  polynomial in the size of the instance suffices.
-/

namespace Lemmata.PolyhedralPPAD.GF2

open Complexity

/-! ### Fold and closed forms -/

lemma getD_padd : ∀ (l m : List Bool) (k : ℕ),
    (padd l m).getD k false = xor (l.getD k false) (m.getD k false)
  | [], m, k => by simp [padd]
  | a :: l, [], k => by simp [padd]
  | a :: l, b :: m, 0 => by simp [padd]
  | a :: l, b :: m, k + 1 => by simp only [padd, List.getD_cons_succ, getD_padd l m k]

/-- `padd` is the digitwise `xor` of the padded lists. -/
lemma padd_eq (l m : List Bool) : padd l m =
    (List.range (max l.length m.length)).map fun k => xor (l[k]?.getD false) (m[k]?.getD false) := by
  refine List.ext_getElem (by simp [length_padd]) fun k h1 h2 => ?_
  have := getD_padd l m k
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at this
  simp only [List.getElem_map, List.getElem_range, this, List.getD_eq_getElem?_getD]

/-- `mulXmod` without pattern matching on the last digit. -/
lemma mulXmod_eq (c r : List Bool) : mulXmod c r =
    if r.length = 0 then [] else
      padd (false :: r.take (r.length - 1)) (if r[r.length - 1]?.getD false then c else []) := by
  unfold mulXmod
  rcases List.eq_nil_or_concat r with h | ⟨r', z, rfl⟩
  · subst h; simp
  · simp only [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton,
      Option.some_or, List.dropLast_concat, List.length_append, List.length_singleton]
    simp

lemma length_mulXmod_le (c r : List Bool) : (mulXmod c r).length ≤ max r.length c.length := by
  rw [mulXmod_eq]
  split_ifs with h0 h1
  · simp
  · rw [length_padd]; simp; omega
  · rw [length_padd]; simp; omega

/-- One Horner step, with the parameters `(c, b, z)` carried in the state. -/
def hstep (s : (List Bool × List Bool × List Bool) × List Bool) (x : Bool) :
    (List Bool × List Bool × List Bool) × List Bool :=
  (s.1, padd (if x then s.1.2.1 else s.1.2.2) (mulXmod s.1.1 s.2))

lemma foldl_hstep_fst (a : List Bool) (s : (List Bool × List Bool × List Bool) × List Bool) :
    (a.foldl hstep s).1 = s.1 := by
  induction a generalizing s with
  | nil => rfl
  | cons x a ih => rw [List.foldl_cons, ih]; rfl

lemma fmul_eq (c : List Bool) (t : ℕ) (a b : List Bool) :
    fmul c t a b = (a.reverse.foldl hstep ((c, b, List.replicate t false), List.replicate t false)).2 := by
  induction a with
  | nil => rfl
  | cons x a ih =>
      rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, fmul, ih]
      simp only [hstep, foldl_hstep_fst]

lemma red_eq (c : List Bool) (t : ℕ) (l : List Bool) :
    red c t l = (l.reverse.foldl hstep ((c, oneL t, List.replicate t false), List.replicate t false)).2 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, red, ih]
      simp only [hstep, foldl_hstep_fst]

lemma length_foldl_hstep (a : List Bool) (s : (List Bool × List Bool × List Bool) × List Bool) :
    (a.foldl hstep s).2.length ≤ max s.2.length (max s.1.1.length (max s.1.2.1.length s.1.2.2.length)) := by
  induction a generalizing s with
  | nil => simp
  | cons x a ih =>
      rw [List.foldl_cons]
      refine (ih _).trans ?_
      simp only [hstep, length_padd]
      have := length_mulXmod_le s.1.1 s.2
      split_ifs <;> omega

lemma length_fmul_le (c : List Bool) (t : ℕ) (a b : List Bool) :
    (fmul c t a b).length ≤ max t (max c.length b.length) := by
  rw [fmul_eq]; refine (length_foldl_hstep _ _).trans ?_; simp; omega

lemma oneL_eq (t : ℕ) : oneL t = (List.range t).map fun k => decide (k = 0) := by
  cases t with
  | zero => rfl
  | succ n =>
      rw [List.range_succ_eq_map, List.map_cons, oneL]
      simp only [decide_true, List.map_map, List.cons.injEq, true_and]
      refine List.ext_getElem (by simp) fun k h1 h2 => ?_
      simp

lemma replicate_eq (t : ℕ) : List.replicate t false = (List.range t).map fun _ => false := by
  simp

/-! ### The inverse by square-and-multiply -/

/-- One squaring step: `(s, r) ↦ (s², r·s²)`. -/
def sqStep (c : List Bool) (t : ℕ) (p : List Bool × List Bool) : List Bool × List Bool :=
  (fmul c t p.1 p.1, fmul c t p.2 (fmul c t p.1 p.1))

/-- The inverse: `0 ↦ 0`, otherwise `x^(2^t − 2)` by `t − 1` squarings. -/
def finvL (c : List Bool) (t : ℕ) (x : List Bool) : List Bool :=
  if x = List.replicate t false then List.replicate t false
  else ((sqStep c t)^[t - 1] (x, oneL t)).2

section Inverse

variable {M : Mod2} [Fact (Irreducible M.P)]

lemma npowRec_add (x : GFE M) (a b : ℕ) :
    (npowRec (a + b) x : GFE M) = npowRec a x * npowRec b x := by
  apply GFE.phi_injective
  rw [GFE.phi_mul]
  have h : ∀ n, GFE.phi (npowRec n x : GFE M) = GFE.phi x ^ n := GFE.phi_npow x
  rw [h, h, h, pow_add]

lemma iterate_sqStep (x : GFE M) (k : ℕ) :
    (sqStep M.c M.t)^[k] (x.val, (1 : GFE M).val) =
      ((npowRec (2 ^ k) x : GFE M).val, (npowRec (2 ^ (k + 1) - 2) x : GFE M).val) := by
  induction k with
  | zero => simp [npowRec]
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [sqStep]
      rw [← GFE.mul_val, ← GFE.mul_val, ← npowRec_add, ← npowRec_add]
      have h2 : 2 ≤ 2 ^ (k + 1) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
      have e1 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; omega
      have e2 : 2 ^ (k + 1) - 2 + 2 ^ (k + 1) = 2 ^ (k + 1 + 1) - 2 := by
        rw [pow_succ 2 (k + 1)]; omega
      rw [e1, e2]

/-- **`finvL` is the inverse of the field.** -/
theorem finvL_eq (x : GFE M) : finvL M.c M.t x.val = (x⁻¹).val := by
  unfold finvL
  show _ = (if x = 0 then 0 else (npowRec (2 ^ M.t - 2) x : GFE M)).val
  by_cases h : x = 0
  · subst h; simp [GFE.zero_val]
  · have hv : x.val ≠ List.replicate M.t false := fun h' => h (GFE.ext h')
    simp only [hv, h, ↓reduceIte]
    rw [← GFE.one_val, iterate_sqStep]
    have := GFE.t_pos (M := M)
    rw [show M.t - 1 + 1 = M.t by omega]

lemma length_iterate_sqStep (c : List Bool) (t k : ℕ) (p : List Bool × List Bool) :
    ((sqStep c t)^[k] p).1.length ≤ max t (max c.length (max p.1.length p.2.length)) ∧
    ((sqStep c t)^[k] p).2.length ≤ max t (max c.length (max p.1.length p.2.length)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h1 := length_fmul_le c t ((sqStep c t)^[k] p).1 ((sqStep c t)^[k] p).1
      have h2 := length_fmul_le c t ((sqStep c t)^[k] p).2
        (fmul c t ((sqStep c t)^[k] p).1 ((sqStep c t)^[k] p).1)
      simp only [sqStep]
      omega

lemma mod_two_mul (e y m : ℕ) (he : e ≤ 1) (hm : 0 < m) :
    (e + 2 * y) % (m * 2) = e + 2 * (y % m) := by
  have h1 := Nat.div_add_mod y m
  have h2 := Nat.mod_lt y hm
  rw [show e + 2 * y = (e + 2 * (y % m)) + m * 2 * (y / m) by
    rw [mul_assoc, mul_comm 2 (y / m), ← mul_assoc]; omega, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega)]

lemma bv_take : ∀ (n : ℕ) (xs : List Bool), bv (xs.take n) = bv xs % 2 ^ n
  | 0, xs => by simp [Nat.mod_one]
  | n + 1, [] => by simp
  | n + 1, b :: xs => by
      rw [List.take_succ_cons, bv_cons, bv_cons, bv_take n xs, pow_succ,
        mod_two_mul _ _ _ (by split_ifs <;> omega) (Nat.two_pow_pos n)]

end Inverse

/-! ### The budgeted search -/

/-- The irreducibility test with candidates `enumL d k`, `k < N`. -/
def isIrrB (t N : ℕ) (c : List Bool) : Bool :=
  decide (1 ≤ t) && (List.range t).all fun d =>
    decide (d = 0) || ((List.range N).map (enumL d)).all fun e =>
      decide (red e d (c ++ [true]) ≠ List.replicate d false)

lemma mem_enumB {d N : ℕ} (h : 2 ^ d ≤ N) {e : List Bool} :
    e ∈ (List.range N).map (enumL d) ↔ e ∈ allL d := by
  rw [mem_allL]
  constructor
  · rintro he; obtain ⟨k, -, rfl⟩ := List.mem_map.1 he; exact length_enumL d k
  · intro he
    exact List.mem_map.2 ⟨_, List.mem_range.2 (lt_of_lt_of_le (by have := bv_lt e; rwa [he] at this) h),
      enumL_surj he⟩

lemma isIrrB_eq {t N : ℕ} (h : 2 ^ t ≤ N) (c : List Bool) : isIrrB t N c = isIrrL t c := by
  unfold isIrrB isIrrL
  congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  refine forall₂_congr fun d hd => ?_
  suffices H : ((List.range N).map (enumL d)).all (fun e =>
      decide (red e d (c ++ [true]) ≠ List.replicate d false)) =
      (allL d).all fun e => decide (red e d (c ++ [true]) ≠ List.replicate d false) by rw [H]
  have hd' : 2 ^ d ≤ N := le_trans (Nat.pow_le_pow_right (by norm_num)
    (le_of_lt (List.mem_range.1 hd))) h
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact ⟨fun H e he => H e ((mem_enumB hd').2 he), fun H e he => H e ((mem_enumB hd').1 he)⟩

/-- The first irreducible candidate among `enumL t k`, `k < N`. -/
def firstIrrB (t N : ℕ) : List Bool :=
  (((List.range N).map (enumL t)).filter (isIrrB t N)).headD (List.replicate t false)

/-- **With budget `N ≥ 2^t` the search returns `firstIrr t`.** -/
theorem firstIrrB_eq {t N : ℕ} (h : 2 ^ t ≤ N) (ht : 1 ≤ t) : firstIrrB t N = firstIrr t := by
  have hf : isIrrB t N = isIrrL t := funext (isIrrB_eq h)
  obtain ⟨c, hc, hirr⟩ := exists_irr ht
  unfold firstIrrB firstIrr
  rw [hf, List.headD_eq_head?_getD, List.head?_filter]
  obtain ⟨k, rfl⟩ : ∃ k, N = 2 ^ t + k := ⟨N - 2 ^ t, by omega⟩
  rw [List.range_add, List.map_append, List.find?_append]
  have hs : ((allL t).find? (isIrrL t)).isSome := List.find?_isSome.2 ⟨c, hc, hirr⟩
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 hs
  simp only [allL] at hc' ⊢
  rw [hc']
  rfl

end Lemmata.PolyhedralPPAD.GF2

namespace Lemmata.PolyhedralPPAD.Superstring.BitCode.Poly

open Lemmata.PolyhedralPPAD.Complexity Lemmata.PolyhedralPPAD.GF2

theorem poly_padd : Poly (fun p : List Bool × List Bool => padd p.1 p.2) := by
  have h : Poly (fun p : List Bool × List Bool =>
      (List.range (Max.max p.1.length p.2.length)).map fun k =>
        xor (p.1[k]?.getD false) (p.2[k]?.getD false)) := by
    exact mapFn (f := fun q : (List Bool × List Bool) × ℕ =>
      xor (q.1.1[q.2]?.getD false) (q.1.2[q.2]?.getD false)) (by fun_prop)
      (range.comp (max.comp ((length.comp fst).pair (length.comp snd))))
  convert h using 1
  funext p; exact padd_eq p.1 p.2

@[fun_prop] theorem paddFn {α : Type} [Coded α] {f g : α → List Bool} (hf : Poly f)
    (hg : Poly g) : Poly (fun a => padd (f a) (g a)) := poly_padd.comp (hf.pair hg)

theorem poly_mulXmod : Poly (fun p : List Bool × List Bool => mulXmod p.1 p.2) := by
  have h : Poly (fun p : List Bool × List Bool =>
      if decide (p.2.length = 0) then [] else
        padd (false :: p.2.take (p.2.length - 1))
          (if p.2[p.2.length - 1]?.getD false then p.1 else [])) := by
    refine ite (isZero.comp (length.comp snd)) (const _) (paddFn ?_ ?_)
    · exact cons.comp ((const false).pair (take.comp ((sub.comp ((length.comp snd).pair
        (const 1))).pair snd)))
    · exact ite (getDFn false snd (sub.comp ((length.comp snd).pair (const 1)))) fst (const [])
  convert h using 1
  funext p; rw [mulXmod_eq]; simp

@[fun_prop] theorem mulXmodFn {α : Type} [Coded α] {f g : α → List Bool} (hf : Poly f)
    (hg : Poly g) : Poly (fun a => mulXmod (f a) (g a)) := poly_mulXmod.comp (hf.pair hg)

theorem poly_hstep : Poly (fun p : ((List Bool × List Bool × List Bool) × List Bool) × Bool =>
    hstep p.1 p.2) := by
  unfold hstep
  refine fst.comp fst |>.pair (paddFn (ite snd ?_ ?_) (mulXmodFn ?_ ?_))
  · exact fst.comp (snd.comp (fst.comp fst))
  · exact snd.comp (snd.comp (fst.comp fst))
  · exact fst.comp (fst.comp fst)
  · exact snd.comp fst

/-- The Horner fold is `Poly`: its accumulator never outgrows the parameters. -/
theorem poly_hfold : Poly (fun p : List Bool × ((List Bool × List Bool × List Bool) × List Bool) =>
    p.1.foldl hstep p.2) := by
  refine foldl poly_hstep (2 * Polynomial.X) ?_
  intro xs s j
  have h1 := length_foldl_hstep (xs.take j) s
  rw [← Prod.eta ((xs.take j).foldl hstep s), foldl_hstep_fst]
  rcases s with ⟨⟨c, b, z⟩, acc⟩
  simp only [bitSize_prod, Complexity.bitSize_bools, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X] at h1 ⊢
  have := length_le_bitSize xs
  omega

theorem poly_replicate : Poly (fun t : ℕ => List.replicate t false) := by
  have h : Poly (fun t : ℕ => (List.range t).map fun _ => false) :=
    mapFn (f := fun _ : ℕ × ℕ => false) (const false) range
  convert h using 1; funext t; exact replicate_eq t

theorem poly_oneL : Poly oneL := by
  have h : Poly (fun t : ℕ => (List.range t).map fun k => decide (k = 0)) :=
    mapFn (f := fun q : ℕ × ℕ => decide (q.2 = 0)) (isZero.comp snd) range
  convert h using 1; funext t; exact oneL_eq t

/-- **The product of `F_{2^t}`** on `((c, t), (a, b))`. -/
theorem poly_fmul : Poly (fun p : (List Bool × ℕ) × (List Bool × List Bool) =>
    fmul p.1.1 p.1.2 p.2.1 p.2.2) := by
  have h := snd.comp (poly_hfold.comp ((reverse.comp (fst.comp snd)).pair
    (((fst.comp fst).pair ((snd.comp snd).pair (poly_replicate.comp (snd.comp fst)))).pair
      (poly_replicate.comp (snd.comp fst)))))
  convert h using 1
  funext p; rw [fmul_eq]; rfl

@[fun_prop] theorem fmulFn {α : Type} [Coded α] {c a b : α → List Bool} {t : α → ℕ}
    (hc : Poly c) (ht : Poly t) (ha : Poly a) (hb : Poly b) :
    Poly (fun x => fmul (c x) (t x) (a x) (b x)) := poly_fmul.comp ((hc.pair ht).pair (ha.pair hb))

/-- **The reduction** `red c t l` on `((c, t), l)`. -/
theorem poly_red : Poly (fun p : (List Bool × ℕ) × List Bool => red p.1.1 p.1.2 p.2) := by
  have h := snd.comp (poly_hfold.comp ((reverse.comp snd).pair
    (((fst.comp fst).pair ((poly_oneL.comp (snd.comp fst)).pair
      (poly_replicate.comp (snd.comp fst)))).pair (poly_replicate.comp (snd.comp fst)))))
  convert h using 1
  funext p; rw [red_eq]; rfl

@[fun_prop] theorem redFn {α : Type} [Coded α] {c l : α → List Bool} {t : α → ℕ}
    (hc : Poly c) (ht : Poly t) (hl : Poly l) :
    Poly (fun x => red (c x) (t x) (l x)) := poly_red.comp ((hc.pair ht).pair hl)

/-- **The inverse of `F_{2^t}`** on `((c, t), x)`: `t − 1` squarings. -/
theorem poly_finvL : Poly (fun p : (List Bool × ℕ) × List Bool => finvL p.1.1 p.1.2 p.2) := by
  have hs : Poly (fun q : (List Bool × ℕ) × (List Bool × List Bool) => (q.1, sqStep q.1.1 q.1.2 q.2)) := by
    unfold sqStep
    exact fst.pair ((fmulFn (fst.comp fst) (snd.comp fst) (fst.comp snd) (fst.comp snd)).pair
      (fmulFn (fst.comp fst) (snd.comp fst) (snd.comp snd)
        (fmulFn (fst.comp fst) (snd.comp fst) (fst.comp snd) (fst.comp snd))))
  have hit : ∀ (k : ℕ) (q : (List Bool × ℕ) × (List Bool × List Bool)),
      (fun q : (List Bool × ℕ) × (List Bool × List Bool) => (q.1, sqStep q.1.1 q.1.2 q.2))^[k] q =
        (q.1, (sqStep q.1.1 q.1.2)^[k] q.2) := by
    intro k; induction k with
    | zero => intro q; rfl
    | succ k ih => intro q; rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
  have hi := hs.iterate (8 * Polynomial.X) (by
    intro n q j _
    rw [hit]
    rcases q with ⟨⟨c, t⟩, a, b⟩
    have h := length_iterate_sqStep c t j (a, b)
    rw [← Prod.eta ((sqStep c t)^[j] (a, b))]
    simp only [bitSize_prod, Complexity.bitSize_bools, bitSize_nat, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X] at h ⊢
    omega)
  have h := ite (eqFn snd (poly_replicate.comp (snd.comp fst))) (poly_replicate.comp (snd.comp fst))
    (snd.comp (snd.comp (hi.comp ((sub.comp ((snd.comp fst).pair (const 1))).pair
      (fst.pair (snd.pair (poly_oneL.comp (snd.comp fst))))))))
  convert h using 1
  funext p
  simp only [finvL, Function.comp_apply, hit, decide_eq_true_eq]

theorem poly_incL : Poly incL := by
  have h : Poly (fun l : List Bool => (addB l [true]).take l.length) :=
    take.comp (length.pair (addBFn id (const [true])))
  convert h using 1
  funext l
  refine bv_inj ?_ ?_
  · rw [length_incL, List.length_take, length_addB]
    exact (min_eq_left (le_trans (le_max_left _ _) (Nat.le_succ _))).symm
  · rw [bv_incL]
    rw [bv_take, bv_addB]; simp

theorem poly_enumL : Poly (fun p : ℕ × ℕ => enumL p.1 p.2) := by
  have hi := poly_incL.iterate Polynomial.X (by
    intro n a j _
    have : ∀ j, (incL^[j] a).length = a.length := by
      intro j; induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', length_incL, ih]
    simp only [bitSize_prod, Complexity.bitSize_bools, bitSize_nat, this j, Polynomial.eval_X]; omega)
  exact hi.comp (snd.pair (poly_replicate.comp fst))

/-- **The budgeted irreducibility test** on `((t, N), c)`. -/
theorem poly_isIrrB : Poly (fun p : (ℕ × ℕ) × List Bool => isIrrB p.1.1 p.1.2 p.2) := by
  unfold isIrrB
  refine and.comp ((le.comp ((const 1).pair (fst.comp fst))).pair ?_)
  refine allFn (p := fun q : ((ℕ × ℕ) × List Bool) × ℕ => decide (q.2 = 0) ||
    ((List.range q.1.1.2).map (enumL q.2)).all fun e =>
      decide (red e q.2 (q.1.2 ++ [true]) ≠ List.replicate q.2 false)) ?_ (range.comp (fst.comp fst))
  refine or.comp ((isZero.comp snd).pair ?_)
  refine allFn (p := fun r : (((ℕ × ℕ) × List Bool) × ℕ) × List Bool =>
    decide (red r.2 r.1.2 (r.1.1.2 ++ [true]) ≠ List.replicate r.1.2 false)) ?_
    (mapFn (f := fun r : (((ℕ × ℕ) × List Bool) × ℕ) × ℕ => enumL r.1.2 r.2)
      (poly_enumL.comp ((snd.comp fst).pair snd)) (range.comp (snd.comp (fst.comp fst))))
  have he : Poly (fun r : (((ℕ × ℕ) × List Bool) × ℕ) × List Bool =>
      decide (red r.2 r.1.2 (r.1.1.2 ++ [true]) = List.replicate r.1.2 false)) :=
    eqFn (redFn snd (snd.comp fst) (append.comp ((snd.comp (fst.comp fst)).pair
      (const [true])))) (poly_replicate.comp (snd.comp fst))
  convert not.comp he using 1
  funext r; simp

/-- **The budgeted search** on `(t, N)`. -/
theorem poly_firstIrrB : Poly (fun p : ℕ × ℕ => firstIrrB p.1 p.2) := by
  unfold firstIrrB
  refine headDWith.comp ((filterFn (p := fun q : (ℕ × ℕ) × List Bool => isIrrB q.1.1 q.1.2 q.2)
    poly_isIrrB (mapFn (f := fun q : (ℕ × ℕ) × ℕ => enumL q.1.1 q.2)
      (poly_enumL.comp ((fst.comp fst).pair snd)) (range.comp snd))).pair
    (poly_replicate.comp fst))

end Lemmata.PolyhedralPPAD.Superstring.BitCode.Poly

namespace Lemmata.PolyhedralPPAD.GF2

open Superstring.BitCode

/-- **The arithmetic of the field is polynomial time.** On the coefficient lists of `GFE M`,
`+`, `*` and `⁻¹` are computed by `padd`, `fmul` and `finvL`, which are `Poly` in
`((c, t), operands)`. -/
theorem field_ops_poly (M : Mod2) [Fact (Irreducible M.P)] :
    (∀ x y : GFE M, (x + y).val = padd x.val y.val) ∧
    (∀ x y : GFE M, (x * y).val = fmul M.c M.t x.val y.val) ∧
    (∀ x : GFE M, (x⁻¹).val = finvL M.c M.t x.val) ∧
    Poly (fun p : List Bool × List Bool => padd p.1 p.2) ∧
    Poly (fun p : (List Bool × ℕ) × (List Bool × List Bool) => fmul p.1.1 p.1.2 p.2.1 p.2.2) ∧
    Poly (fun p : (List Bool × ℕ) × List Bool => finvL p.1.1 p.1.2 p.2) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun x => (finvL_eq x).symm, Poly.poly_padd, Poly.poly_fmul,
    Poly.poly_finvL⟩

/-- **The modulus is found in polynomial time in `(t, N)`** for any budget `N ≥ 2^t`. -/
theorem modulus_poly : Poly (fun p : ℕ × ℕ => firstIrrB p.1 p.2) ∧
    ∀ t N : ℕ, 1 ≤ t → 2 ^ t ≤ N → firstIrrB t N = (stdMod t).c ∧ Irreducible (stdMod t).P :=
  ⟨Poly.poly_firstIrrB, fun _ _ ht h => ⟨firstIrrB_eq h ht, stdMod_irr ht⟩⟩

end Lemmata.PolyhedralPPAD.GF2
