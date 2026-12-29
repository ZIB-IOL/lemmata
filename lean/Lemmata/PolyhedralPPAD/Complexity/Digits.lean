module

public import Lemmata.PolyhedralPPAD.Lookup.Inst
public import Lemmata.PolyhedralPPAD.Complexity.BitCode.Arithmetic

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The placement of the label bits on the bit-stack machine

`stdEncN Γ ν` puts the bit numbered `i = ν b` at the base-`κ`
digits `digitsS κ κ i` (`Lookup/Inst.lean`), and for the transcript graph `ν = numE E` is
explicit (`Assembly/Main.lean`). This file computes the digits on the machine.

* `poly_div`: unary division `q.1 / q.2`, by counting with a quotient register (`divStep`).
* `digitsL κ n x`: the digits as a list, most significant first. `siteL (digitsS κ n x) =
  digitsL κ n x` (`siteL_digitsS`), where `siteL` lists the coordinates of a site.
* `poly_digitsL`: `digitsL` is `Poly` in `((κ, n), x)`.
-/

namespace Lemmata.PolyhedralPPAD.Lookup

open Coding

/-- The coordinates of a site of `Λ^n`, `Λ = Fin κ`, as numbers. -/
def siteL {κ : ℕ} : (n : ℕ) → Sites (Fin κ) n → List ℕ
  | 0, _ => []
  | n + 1, s => siteL n (s : Sites (Fin κ) n × Fin κ).1 ++ [(s : Sites (Fin κ) n × Fin κ).2.val]

lemma length_siteL {κ : ℕ} : ∀ (n : ℕ) (s : Sites (Fin κ) n), (siteL n s).length = n
  | 0, _ => rfl
  | n + 1, s => by
      show (siteL n (s : Sites (Fin κ) n × Fin κ).1 ++ _).length = n + 1
      rw [List.length_append, length_siteL n]; rfl

lemma siteL_inj {κ : ℕ} : ∀ (n : ℕ), Function.Injective (siteL (κ := κ) n)
  | 0, _, _, _ => rfl
  | n + 1, s, s', h => by
      change siteL n (s : Sites (Fin κ) n × Fin κ).1 ++ [(s : Sites (Fin κ) n × Fin κ).2.val] =
        siteL n (s' : Sites (Fin κ) n × Fin κ).1 ++ [(s' : Sites (Fin κ) n × Fin κ).2.val] at h
      obtain ⟨h1, h2⟩ := List.append_inj h (by rw [length_siteL, length_siteL])
      have e1 := siteL_inj n h1
      have e2 : (s : Sites (Fin κ) n × Fin κ).2 = (s' : Sites (Fin κ) n × Fin κ).2 :=
        Fin.ext (List.singleton_inj.1 h2)
      exact Prod.ext e1 e2

/-- The base-`κ` digits of `x` in `n` places, most significant first. -/
def digitsL (κ : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, x => digitsL κ n (x / κ) ++ [x % κ]

theorem siteL_digitsS (κ : ℕ) (hκ : 0 < κ) : ∀ (n x : ℕ),
    siteL n (digitsS κ hκ n x) = digitsL κ n x
  | 0, _ => rfl
  | n + 1, x => by
      show siteL n (digitsS κ hκ n (x / κ)) ++ [x % κ] = _
      rw [siteL_digitsS κ hκ n]; rfl

/-- The placement of `stdEncN` as digit lists. -/
theorem siteL_info (Γ : LG.LocalGraph) (ν : Bits Γ ↪ Fin (Fintype.card (Bits Γ))) (b : Bits Γ) :
    siteL (kap Γ) ((stdEncN Γ ν).info b) = digitsL (kap Γ) (kap Γ) (ν b).val := by
  rw [stdEncN_info]
  exact siteL_digitsS (kap Γ) (kap_pos Γ) (kap Γ) _

/-! ### Digits by iterated division -/

/-- `(κ, x, acc) ↦ (κ, x / κ, (x % κ) :: acc)`. -/
def digStep (q : ℕ × ℕ × List ℕ) : ℕ × ℕ × List ℕ := (q.1, q.2.1 / q.1, (q.2.1 % q.1) :: q.2.2)

lemma iterate_digStep (κ : ℕ) : ∀ (n x : ℕ) (acc : List ℕ),
    digStep^[n] (κ, x, acc) = (κ, x / κ ^ n, digitsL κ n x ++ acc)
  | 0, x, acc => by simp [digitsL]
  | n + 1, x, acc => by
      rw [Function.iterate_succ_apply, show digStep (κ, x, acc) = (κ, x / κ, (x % κ) :: acc) from rfl,
        iterate_digStep κ n (x / κ), Nat.div_div_eq_div_mul, pow_succ', digitsL]
      simp

end Lemmata.PolyhedralPPAD.Lookup

namespace Lemmata.PolyhedralPPAD.Superstring.BitCode

/-- Counting modulo `p` with a quotient register. -/
def divStep (q : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if q.2.1 + 1 = q.1 then (q.1, 0, q.2.2 + 1) else (q.1, q.2.1 + 1, q.2.2)

theorem iterate_divStep_bound (p r d n : ℕ) :
    (divStep^[n] (p, r, d)).1 = p ∧ (divStep^[n] (p, r, d)).2.1 ≤ r + n ∧
      (divStep^[n] (p, r, d)).2.2 ≤ d + n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h1, h2, h3⟩ := ih
      generalize divStep^[n] (p, r, d) = q at *
      rcases q with ⟨a, b, c⟩
      simp only at h1 h2 h3
      unfold divStep
      split_ifs <;> simp only <;> omega

theorem iterate_divStep (p n : ℕ) (hp : 0 < p) : divStep^[n] (p, 0, 0) = (p, n % p, n / p) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [divStep]
      have hr := Nat.mod_lt n hp
      have hdm := Nat.div_add_mod n p
      split_ifs with he
      · have e : n + 1 = p * (n / p + 1) := by rw [mul_add]; omega
        rw [e, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp]
      · have hl : n % p + 1 < p := by omega
        have e : n + 1 = (n % p + 1) + p * (n / p) := by omega
        rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl, Nat.add_mul_div_left _ _ hp,
          Nat.div_eq_of_lt hl, zero_add]

namespace Poly

open Lemmata.PolyhedralPPAD.Lookup

/-- **Unary division** `q.1 / q.2` (`0` if `q.2 = 0`). -/
@[fun_prop] theorem div : Poly (fun q : ℕ × ℕ => q.1 / q.2) := by
  have hs : Poly divStep := by
    have h := ite (eqFn (succ.comp (fst.comp snd)) (fst : Poly (Prod.fst : ℕ × ℕ × ℕ → ℕ)))
      (fst.pair ((const 0).pair (succ.comp (snd.comp snd))))
      (fst.pair ((succ.comp (fst.comp snd)).pair (snd.comp snd)))
    convert h using 1
    funext q; simp [divStep]
  have hi := hs.iterate (3 * Polynomial.X) (by
    intro n q j hj
    rcases q with ⟨p, r, d⟩
    have hh := iterate_divStep_bound p r d j
    rw [← Prod.eta (divStep^[j] (p, r, d)), ← Prod.eta (divStep^[j] (p, r, d)).2]
    simp only [bitSize_prod, bitSize_nat, hh.1, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X]
    omega)
  have h := snd.comp (snd.comp (hi.comp (fst.pair (snd.pair ((const 0).pair (const 0))))))
  have h' := ite (isZero.comp snd) (const 0) h
  convert h' using 1
  funext q
  rcases q with ⟨x, p⟩
  by_cases hp : p = 0
  · subst hp; simp
  · simp only [Function.comp_apply, decide_eq_true_eq, hp, ↓reduceIte]
    rw [iterate_divStep p x (Nat.pos_of_ne_zero hp)]

theorem poly_digStep : Poly digStep := by
  unfold digStep
  exact fst.pair ((div.comp ((fst.comp snd).pair fst)).pair
    (cons.comp ((mod.comp ((fst.comp snd).pair fst)).pair (snd.comp snd))))

lemma digitsL_le (κ : ℕ) : ∀ (n x : ℕ), ∀ d ∈ digitsL κ n x, d ≤ Max.max κ x
  | 0, _ => by simp [digitsL]
  | n + 1, x => by
      intro d hd
      simp only [digitsL, List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl
      · have := digitsL_le κ n _ d hd
        have := Nat.div_le_self x κ
        omega
      · have := Nat.mod_le x κ; omega

lemma length_digitsL (κ : ℕ) : ∀ (n x : ℕ), (digitsL κ n x).length = n
  | 0, _ => rfl
  | n + 1, x => by simp [digitsL, length_digitsL κ n]

/-- **The placement digits** `digitsL κ n x` on `((κ, n), x)` are `Poly`. -/
theorem poly_digitsL : Poly (fun p : (ℕ × ℕ) × ℕ => digitsL p.1.1 p.1.2 p.2) := by
  have hi := poly_digStep.iterate (Polynomial.X * Polynomial.X + 4 * Polynomial.X + 4) (by
    intro n q j hj
    rcases q with ⟨κ, x, acc⟩
    rw [iterate_digStep]
    have hd : x / κ ^ j ≤ x := Nat.div_le_self _ _
    have hb := bitSize_append (digitsL κ j x) acc
    have hm := bitSize_map_le (digitsL κ j x) _root_.id (Max.max κ x + 1)
      (fun d hd => by simp only [_root_.id, bitSize_nat]; have := digitsL_le κ j x d hd; omega)
    rw [List.map_id, length_digitsL] at hm
    have hacc := length_le_bitSize acc
    have hN : j * (Max.max κ x + 1 + 1) ≤ (n + 1 + (κ + 1 + (x + 1 + bitSize acc))) *
        (n + 1 + (κ + 1 + (x + 1 + bitSize acc))) := Nat.mul_le_mul (by omega) (by omega)
    simp only [bitSize_prod, bitSize_nat, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    omega)
  have h := snd.comp (snd.comp (hi.comp ((snd.comp fst).pair ((fst.comp fst).pair
    (snd.pair (const ([] : List ℕ)))))))
  convert h using 1
  funext p
  simp only [Function.comp_apply, iterate_digStep, List.append_nil]

end Poly

end Lemmata.PolyhedralPPAD.Superstring.BitCode
