module

public import Lemmata.PolyhedralPPAD.Complexity.GadgetNum

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Comparisons with constants, selection and parity

* `eqCG w a v`, `ltCG w a v`, `gtCG w a v`: `ofBits a = v`, `ofBits a < v`, `v < ofBits a` for a
  constant `v` (decided statically when `v ≥ 2^w`).
* `selW`: the word `Q i` selected by the index word `A` (`selW_spec`: `= Q (ofBits A)`).
* `parF`, `parityG`: the parity of a family of bits, `parF_eq : parF b = decide (Odd #{b})`;
  `prod_sign_eq`: a product of signs `∏ (if b z then -1 else 1)` in `ℤˣ` is `-1` iff the parity
  of `b` is odd.
-/

namespace Lemmata.PolyhedralPPAD
namespace Circ

open WeakBits

variable {ι : Type}

lemma ofBits_lt_of_le {w v : ℕ} (f : Fin w → Bool) (h : 2 ^ w ≤ v) : ofBits f < v :=
  lt_of_lt_of_le (ofBits_lt f) h

/-- `ofBits a = v`. -/
def eqCG (w : ℕ) (a : Fin w → ι) (v : ℕ) :
    Gad ι Unit (fun x _ => decide (ofBits (fun i => x (a i)) = v)) :=
  if h : v < 2 ^ w then
    (((wire id).par (constW w v)).seq (eqG w (fun i => .inl (a i)) (fun i => .inr i))).cast (by
      funext x _
      simp [ofBits_toBits h])
  else (constG false).cast (by
    funext x _
    simp [(ofBits_lt_of_le (fun i => x (a i)) (not_lt.1 h)).ne])

lemma size_eqCG_le (w : ℕ) (a : Fin w → ι) (v : ℕ) : (eqCG w a v).size ≤ 15 * w + 8 := by
  unfold eqCG
  split
  · have h1 := size_constW_le (ι := ι) w v
    have h2 := size_eqG_le w (fun i => (.inl (a i) : ι ⊕ Fin w)) (fun i => .inr i)
    simp only [Gad.size_cast, Gad.size_seq, Gad.size_par, size_wire]
    omega
  · have := size_constG_le (ι := ι) false
    simp only [Gad.size_cast]; omega

/-- `ofBits a < v`. -/
def ltCG (w : ℕ) (a : Fin w → ι) (v : ℕ) :
    Gad ι Unit (fun x _ => decide (ofBits (fun i => x (a i)) < v)) :=
  if h : v < 2 ^ w then
    (((wire id).par (constW w v)).seq (ltG w (fun i => .inl (a i)) (fun i => .inr i))).cast (by
      funext x _
      simp [ofBits_toBits h])
  else (constG true).cast (by
    funext x _
    simp [ofBits_lt_of_le (fun i => x (a i)) (not_lt.1 h)])

lemma size_ltCG_le (w : ℕ) (a : Fin w → ι) (v : ℕ) : (ltCG w a v).size ≤ 9 * w + 3 := by
  unfold ltCG
  split
  · have h1 := size_constW_le (ι := ι) w v
    have h2 := size_ltG_le w (fun i => (.inl (a i) : ι ⊕ Fin w)) (fun i => .inr i)
    simp only [Gad.size_cast, Gad.size_seq, Gad.size_par, size_wire]
    omega
  · have := size_constG_le (ι := ι) true
    simp only [Gad.size_cast]; omega

/-- `v < ofBits a`. -/
def gtCG (w : ℕ) (a : Fin w → ι) (v : ℕ) :
    Gad ι Unit (fun x _ => decide (v < ofBits (fun i => x (a i)))) :=
  if h : v < 2 ^ w then
    (((wire id).par (constW w v)).seq (ltG w (fun i => .inr i) (fun i => .inl (a i)))).cast (by
      funext x _
      simp [ofBits_toBits h])
  else (constG false).cast (by
    funext x _
    simp [lt_asymm (ofBits_lt_of_le (fun i => x (a i)) (not_lt.1 h))])

lemma size_gtCG_le (w : ℕ) (a : Fin w → ι) (v : ℕ) : (gtCG w a v).size ≤ 9 * w + 3 := by
  unfold gtCG
  split
  · have h1 := size_constW_le (ι := ι) w v
    have h2 := size_ltG_le w (fun i => (.inr i : ι ⊕ Fin w)) (fun i => .inl (a i))
    simp only [Gad.size_cast, Gad.size_seq, Gad.size_par, size_wire]
    omega
  · have := size_constG_le (ι := ι) false
    simp only [Gad.size_cast]; omega

/-! ### Selection -/

/-- The word `Q i` with `i = ofBits A` (all-false if `ofBits A ≥ n`). -/
def selW (n w wa : ℕ) (A : Fin wa → ι) (Q : Fin n → Fin w → ι) :
    Gad ι (Fin w) (fun x t => decide (∃ i : Fin n, ofBits (fun s => x (A s)) = i.val ∧
      x (Q i t) = true)) :=
  (((wire id).par (vec n (fun i => eqCG wa A i.val))).seq
    ((vec w (fun t => ((vec n (fun i => andG (.inr (i, ())) (.inl (Q i t)))).map
      (fun i => (i, ()))).seq (anyG n))).map (fun t => (t, ())))).cast (by
    funext x t
    simp)

lemma selW_spec {n w wa : ℕ} {x : ι → Bool} {A : Fin wa → ι} {Q : Fin n → Fin w → ι}
    {i₀ : Fin n} (h : ofBits (fun s => x (A s)) = i₀.val) (t : Fin w) :
    decide (∃ i : Fin n, ofBits (fun s => x (A s)) = i.val ∧ x (Q i t) = true) = x (Q i₀ t) := by
  rw [h]
  cases hx : x (Q i₀ t)
  · simp only [decide_eq_false_iff_not, not_exists, not_and]
    intro i hi
    rw [Fin.ext hi.symm, hx]; simp
  · simp only [decide_eq_true_eq]; exact ⟨i₀, rfl, hx⟩

/-! ### Parity -/

/-- Parity of a family of bits. -/
def parF : {K : ℕ} → (Fin K → Bool) → Bool
  | 0, _ => false
  | _ + 1, b => xor (b 0) (parF (fun i => b i.succ))

theorem parF_eq : {K : ℕ} → (b : Fin K → Bool) →
    parF b = decide (Odd (Finset.univ.filter (fun z => b z = true)).card)
  | 0, b => by simp [parF]
  | K + 1, b => by
    rw [parF, parF_eq, Fin.card_filter_univ_succ]
    cases b 0 <;> simp [Nat.odd_add_one]
    simp only [← Nat.not_even_iff_odd, decide_not]

/-- Parity gadget. -/
def parityG : (K : ℕ) → Gad (Fin K) Unit (fun x _ => parF x)
  | 0 => (constG false).cast rfl
  | K + 1 => (((wire (fun _ : Unit => (0 : Fin (K + 1)))).par ((parityG K).pre Fin.succ)).seq
      (xorG (.inl ()) (.inr ()))).cast (by funext x _; rfl)

lemma size_parityG_le : (K : ℕ) → (parityG K).size ≤ 4 * K + 3
  | 0 => size_constG_le _
  | K + 1 => by
    have := size_parityG_le K
    simp only [parityG, Gad.size_cast, Gad.size_seq, Gad.size_par, size_wire, Gad.size_pre,
      size_xorG]
    omega

/-- A product of signs is `-1` iff the parity is odd. -/
lemma prod_sign_eq {α : Type*} [Fintype α] (b : α → Bool) :
    (∏ z, (if b z then (-1 : ℤˣ) else 1)) =
      if Odd (Finset.univ.filter (fun z => b z = true)).card then -1 else 1 := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  split_ifs with h
  · exact h.neg_one_pow
  · exact (Nat.not_odd_iff_even.1 h).neg_one_pow

/-- Parity is invariant under reindexing. -/
lemma card_filter_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (b : β → Bool) :
    (Finset.univ.filter (fun z => b (e z) = true)).card =
      (Finset.univ.filter (fun z => b z = true)).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

end Circ
end Lemmata.PolyhedralPPAD
