module

public import Lemmata.PolyhedralPPAD.Lookup.Inst
public import Lemmata.PolyhedralPPAD.Complexity.GF2Cost

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The parameters of the encoding from the number of label bits

The parameters of `stdEnc Γ` depend on `Γ` only through the number of
label bits `B = |Bits Γ|`. These are `κ = kap Γ`, `t = tdeg Γ` and the modulus
`(modF Γ).c = firstIrr t`. This file computes all three from unary `B` alone, in polynomial time.

* `capPow B k e = min (k^e) B` (`capPow_eq`) by saturated multiplication. Intermediates stay
  `≤ B`, so `k^k` is never written in unary.
* `kapS B`: the least `k ≤ max 2 B` with `2 ≤ k` and `B ≤ capPow B k k`; `kapS_eq`: it is `kap Γ`.
* `tdegS k`: the least `j ≤ 8k²` with `8k² ≤ capPow (8k²) 2 j` (capped doubling); `tdegS_eq`:
  it is `tdeg Γ = ⌈log₂ 8κ²⌉`.
* `params B = (κ, t, firstIrrB t (16κ²))`. The search budget `N = 16κ²` is derived internally,
  and `2^t ≤ 16κ²` (`two_pow_tdeg_le`), so the budgeted search is exact (`params_eq`).
* `poly_params`: `params` is `Poly` on unary `B`.

Not covered here: computing unary `B = (L − 1) + |Γ.Pos|` from `E.encode` for `Γ = graph E`.
-/

namespace Lemmata.PolyhedralPPAD.Params

open GF2 Lookup

/-! ### Bounded least search and saturated powers -/

/-- The least `j < n` with `p j` (`n` if there is none). -/
def leastB (n : ℕ) (p : ℕ → Bool) : ℕ := ((List.range n).filter p).headD n

lemma leastB_spec {n : ℕ} {p : ℕ → Bool} {k : ℕ} (hk : k < n) (hp : p k = true) :
    p (leastB n p) = true ∧ ∀ j < leastB n p, p j = false := by
  have hs : ((List.range n).find? p).isSome := List.find?_isSome.2 ⟨k, List.mem_range.2 hk, hp⟩
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hs
  have hl : leastB n p = i := by
    unfold leastB; rw [List.headD_eq_head?_getD, List.head?_filter, hi]; rfl
  obtain ⟨h1, -, h3⟩ := List.find?_range_eq_some.1 hi
  rw [hl]; exact ⟨h1, fun j hj => by simpa using h3 j hj⟩

/-- One saturated multiplication `p ↦ min (p·k) B`. -/
def capStep (q : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (q.1, q.2.1, min (q.2.2 * q.2.1) q.1)

/-- `min (k^e) B`, computed without exceeding `B·k`. -/
def capPow (B k e : ℕ) : ℕ := (capStep^[e] (B, k, min 1 B)).2.2

lemma min_cap_mul (a B k : ℕ) : min (min a B * k) B = min (a * k) B := by
  rcases le_total a B with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [min_eq_right (Nat.le_mul_of_pos_right B hk),
        min_eq_right (le_trans h (Nat.le_mul_of_pos_right a hk))]

lemma capStep_iter (B k e : ℕ) : capStep^[e] (B, k, min 1 B) = (B, k, min (k ^ e) B) := by
  induction e with
  | zero => simp
  | succ e ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [capStep, min_cap_mul, pow_succ]

lemma capPow_eq (B k e : ℕ) : capPow B k e = min (k ^ e) B := by
  unfold capPow; rw [capStep_iter]

lemma le_capPow_iff (B k e : ℕ) : B ≤ capPow B k e ↔ B ≤ k ^ e := by
  rw [capPow_eq, le_min_iff]; simp

lemma capStep_iter_le (j : ℕ) (q : ℕ × ℕ × ℕ) :
    (capStep^[j] q).1 = q.1 ∧ (capStep^[j] q).2.1 = q.2.1 ∧ (capStep^[j] q).2.2 ≤ max q.2.2 q.1 := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨ih.1, ih.2.1, ?_⟩
      simp only [capStep]
      rw [ih.1]; exact le_trans (min_le_right _ _) (le_max_right _ _)

/-! ### `κ` and `t` -/

/-- `κ` from unary `B`: the least `k ≤ max 2 B` with `2 ≤ k` and `B ≤ k^k`. -/
def kapS (B : ℕ) : ℕ := leastB (max 2 B + 1) fun k => decide (2 ≤ k) && decide (B ≤ capPow B k k)

/-- `t` from `κ`: the least `j ≤ 8κ²` with `8κ² ≤ 2^j`. -/
def tdegS (k : ℕ) : ℕ := leastB (8 * (k * k) + 1) fun j => decide (8 * (k * k) ≤ capPow (8 * (k * k)) 2 j)

lemma kap_witness (B : ℕ) : B ≤ max 2 B ^ max 2 B := by
  have h1 : 1 ≤ max 2 B := by omega
  calc B ≤ max 2 B := le_max_right _ _
    _ = max 2 B ^ 1 := (pow_one _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) h1

lemma kapS_spec (B : ℕ) : (2 ≤ kapS B ∧ B ≤ kapS B ^ kapS B) ∧
    ∀ n < kapS B, ¬ (2 ≤ n ∧ B ≤ n ^ n) := by
  obtain ⟨h1, h2⟩ := leastB_spec (n := max 2 B + 1)
    (p := fun k => decide (2 ≤ k) && decide (B ≤ capPow B k k))
    (k := max 2 B) (by omega) (by simp [le_capPow_iff, kap_witness])
  refine ⟨?_, fun n hn => ?_⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨h1.1, (le_capPow_iff _ _ _).1 h1.2⟩
  · have := h2 n hn
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, le_capPow_iff] at this
    tauto

theorem kapS_eq (Γ : LG.LocalGraph) : kapS (Fintype.card (Bits Γ)) = kap Γ :=
  ((Nat.find_eq_iff (exists_kappa Γ)).2 (kapS_spec _)).symm

theorem tdegS_eq (Γ : LG.LocalGraph) : tdegS (kap Γ) = tdeg Γ := by
  set V := 8 * (kap Γ * kap Γ)
  have hV : V = 8 * kap Γ ^ 2 := by simp [V, sq]
  have hc : Nat.clog 2 V < V + 1 :=
    Nat.lt_succ_of_le (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le)
  obtain ⟨h1, h2⟩ := leastB_spec (p := fun j => decide (V ≤ capPow V 2 j)) hc
    (by simp [le_capPow_iff, Nat.le_pow_clog (by norm_num : 1 < 2)])
  unfold tdegS tdeg
  rw [← hV]
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    have := h2 _ hlt
    simp [le_capPow_iff, Nat.le_pow_clog (by norm_num : 1 < 2)] at this
  · exact Nat.clog_le_of_le_pow ((le_capPow_iff _ _ _).1 (by simpa using h1))

theorem two_pow_tdeg_le (Γ : LG.LocalGraph) : 2 ^ tdeg Γ ≤ 16 * (kap Γ * kap Γ) := by
  have hk := (kap_spec Γ).1
  have h1 : 1 < 8 * kap Γ ^ 2 := by nlinarith
  have h := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) h1
  have ht := tdeg_pos Γ
  unfold tdeg at ht ⊢
  rw [← Nat.succ_pred_eq_of_pos ht, pow_succ, ← sq]
  omega

/-! ### All parameters -/

/-- `(κ, t, c)` from unary `B`, with the internal budget `16κ²`. -/
def params (B : ℕ) : ℕ × ℕ × List Bool :=
  (kapS B, tdegS (kapS B), firstIrrB (tdegS (kapS B)) (16 * (kapS B * kapS B)))

/-- **The parameters of `stdEnc Γ` are `params |Bits Γ|`.** -/
theorem params_eq (Γ : LG.LocalGraph) :
    params (Fintype.card (Bits Γ)) = ((stdEnc Γ).κ, tdeg Γ, (modF Γ).c) := by
  unfold params
  rw [kapS_eq, tdegS_eq, firstIrrB_eq (two_pow_tdeg_le Γ) (tdeg_pos Γ)]
  rfl

end Lemmata.PolyhedralPPAD.Params

namespace Lemmata.PolyhedralPPAD.Superstring.BitCode.Poly

open Lemmata.PolyhedralPPAD.Params Lemmata.PolyhedralPPAD.GF2

theorem poly_leastB {γ : Type} [Coded γ] {n : γ → ℕ} {p : γ → ℕ → Bool}
    (hn : Poly n) (hp : Poly (fun q : γ × ℕ => p q.1 q.2)) :
    Poly (fun c => leastB (n c) (p c)) := by
  unfold leastB
  exact headDWith.comp ((filterFn (p := fun q : γ × ℕ => p q.1 q.2) hp (range.comp hn)).pair hn)

theorem poly_capPow : Poly (fun q : ℕ × ℕ × ℕ => capPow q.1 q.2.1 q.2.2) := by
  have hs : Poly capStep := by
    unfold capStep
    exact fst.pair ((fst.comp snd).pair (min.comp ((mul.comp ((snd.comp snd).pair
      (fst.comp snd))).pair fst)))
  have hi := hs.iterate (3 * Polynomial.X) (by
    intro n q j _
    obtain ⟨e1, e2, e3⟩ := capStep_iter_le j q
    rw [← Prod.eta (capStep^[j] q), ← Prod.eta (capStep^[j] q).2]
    rcases q with ⟨B, k, p⟩
    simp only at e1 e2 e3
    simp only [bitSize_prod, bitSize_nat, e1, e2, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X]
    omega)
  have h := snd.comp (snd.comp (hi.comp ((snd.comp snd).pair (fst.pair ((fst.comp snd).pair
    (min.comp ((const 1).pair fst)))))))
  convert h using 1
  funext q; rfl

@[fun_prop] theorem capPowFn {α : Type} [Coded α] {B k e : α → ℕ} (hB : Poly B) (hk : Poly k)
    (he : Poly e) : Poly (fun a => capPow (B a) (k a) (e a)) :=
  poly_capPow.comp (hB.pair (hk.pair he))

theorem poly_kapS : Poly kapS := by
  have hn : Poly (fun B : ℕ => Max.max 2 B + 1) := succ.comp (max.comp ((const 2).pair id))
  have hp : Poly (fun q : ℕ × ℕ => decide (2 ≤ q.2) && decide (q.1 ≤ capPow q.1 q.2 q.2)) :=
    and.comp ((le.comp ((const 2).pair snd)).pair (le.comp (fst.pair (capPowFn fst snd snd))))
  exact poly_leastB (p := fun B k => decide (2 ≤ k) && decide (B ≤ capPow B k k)) hn hp

theorem poly_tdegS : Poly tdegS := by
  have hV : Poly (fun k : ℕ => 8 * (k * k)) := mul.comp ((const 8).pair (mul.comp (id.pair id)))
  have hn : Poly (fun k : ℕ => 8 * (k * k) + 1) := succ.comp hV
  have hp : Poly (fun q : ℕ × ℕ => decide (8 * (q.1 * q.1) ≤ capPow (8 * (q.1 * q.1)) 2 q.2)) :=
    le.comp ((hV.comp fst).pair (capPowFn (hV.comp fst) (const 2) snd))
  exact poly_leastB (p := fun k j => decide (8 * (k * k) ≤ capPow (8 * (k * k)) 2 j)) hn hp

theorem poly_tdegS_kapS : Poly (fun B => tdegS (kapS B)) := poly_tdegS.comp poly_kapS

theorem poly_budget : Poly (fun B => 16 * (kapS B * kapS B)) :=
  mul.comp ((const 16).pair (mul.comp (poly_kapS.pair poly_kapS)))

theorem poly_modulusB : Poly (fun B => firstIrrB (tdegS (kapS B)) (16 * (kapS B * kapS B))) := by
  have hp : Poly (fun B => (tdegS (kapS B), 16 * (kapS B * kapS B))) :=
    poly_tdegS_kapS.pair poly_budget
  have h := Poly.comp (g := fun p : ℕ × ℕ => firstIrrB p.1 p.2) poly_firstIrrB hp
  exact h

/-- **`(κ, t, modulus)` of the encoding in polynomial time from unary `B`.** -/
theorem poly_params : Poly params :=
  poly_kapS.pair (poly_tdegS_kapS.pair poly_modulusB)

end Lemmata.PolyhedralPPAD.Superstring.BitCode.Poly
