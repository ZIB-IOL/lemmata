module

public import Lemmata.PolyhedralPPAD.Complexity.WeakCircB

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The door-graph circuit, part C: links and signs at the value level

The arithmetic facts the candidate circuit relies on, for a valid node `x` and a candidate
`k < e + 2` with `d = dOf x k`:

* `labV c x k j`: the label value with colours `c j` in place of `col (vert x j)`;
  `lab_val`: it is the value of `lab col x d k j` when `1 ≤ d ≤ n` and `c` is correct below `e`.
* `link_iff`: `Link col x d k ↔ 1 ≤ d ∧ d ≤ n ∧ ∀ j < j', labV j ≠ labV j'`.
* `sgnC_par`: for injective `f`, `sgnC f = -1` iff the number of inverted pairs is odd;
  `isignC_eq_iff`: the sign test as a parity test, `(-1)^d · sgn π · sgn lab = s` iff
  `Odd d ⊕ par π ⊕ par lab = [s = −1]`.
-/

namespace Lemmata.PolyhedralPPAD
namespace WeakCirc

open WeakEOL WeakBits Circ Function Finset

variable {n N : ℕ} {col : (Fin n → ℕ) → ℕ}

/-! ### Parity of inversions -/

/-- Inverted pairs `(j, i)`, `i < j`, `¬ f i < f j`. -/
def invB {m : ℕ} (f : Fin m → Fin m) (p : Fin m × Fin m) : Bool :=
  decide (p.2 < p.1 ∧ ¬ f p.2 < f p.1)

lemma sgnC_par {m : ℕ} {f : Fin m → Fin m} (hf : Injective f) :
    sgnC f = if Odd (univ.filter (fun p => invB f p = true)).card then -1 else 1 := by
  rw [← prod_sign_eq]
  simp only [sgnC, hf, ↓reduceIte]
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Finset.filter_gt_eq_Iio, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h1 : i < j <;> by_cases h2 : f i < f j <;> simp [invB, h1, h2]

/-! ### Labels -/

/-- The candidate dimension (`dOf`). -/
lemma dOf_eq (x : Node n) (k : ℕ) : dOf x k = if k ≤ x.e then x.e else k := rfl

/-- The label value with colours `c`. -/
def labV (c : ℕ → ℕ) (x : Node n) (k j : ℕ) : ℕ :=
  if j = k then dOf x k else if j ≤ dOf x k then c j else j

variable {x : Node n} {c : ℕ → ℕ} {k : ℕ}

lemma labN_le (hc : Colouring n N col) (hx : Valid N x) (hk : k < x.e + 2)
    (hd : dOf x k ≤ n) {j : ℕ} (hj : j ≤ n) : labN col x (dOf x k) k j ≤ n := by
  unfold labN
  split_ifs with h1 h2
  · exact hd
  · have : j ≤ x.e := by
      rw [dOf_eq] at h2; split_ifs at h2 with h3 <;> omega
    exact (hc.le_e hx this).trans hx.e_le
  · exact hj

lemma lab_val (hc : Colouring n N col) (hx : Valid N x) (hk : k < x.e + 2) (hd : dOf x k ≤ n)
    (hcol : ∀ j ≤ x.e, c j = col (vert x j)) (j : Fin (n + 1)) :
    (lab col x (dOf x k) k j).val = labV c x k j.val := by
  have hle := labN_le hc hx hk hd (Nat.lt_succ_iff.1 j.isLt)
  have e1 : (lab col x (dOf x k) k j).val = labN col x (dOf x k) k j := min_eq_left hle
  rw [e1]
  simp only [labN, labV]
  split_ifs with h1 h2
  · rfl
  · have : j.val ≤ x.e := by rw [dOf_eq] at h2; split_ifs at h2 with h3 <;> omega
    rw [hcol _ this]
  · rfl

/-- **Links as a range test and pairwise distinct labels.** -/
theorem link_iff (hc : Colouring n N col) (hx : Valid N x) (hk : k < x.e + 2)
    (hcol : ∀ j ≤ x.e, c j = col (vert x j)) :
    Link col x (dOf x k) k ↔ 1 ≤ dOf x k ∧ dOf x k ≤ n ∧
      ∀ j j' : Fin (n + 1), j < j' → labV c x k j.val ≠ labV c x k j'.val := by
  have hkd : k ≤ dOf x k ∧ (dOf x k = x.e ∨ (dOf x k = x.e + 1 ∧ k = dOf x k)) := by
    rw [dOf_eq]; split_ifs with h <;> omega
  constructor
  · rintro ⟨h1, h2, -, -, hi⟩
    refine ⟨h1, h2, fun j j' hjj' he => hjj'.ne (hi (Fin.ext ?_))⟩
    rw [lab_val hc hx hk h2 hcol, lab_val hc hx hk h2 hcol, he]
  · rintro ⟨h1, h2, hi⟩
    refine ⟨h1, h2, hkd.1, hkd.2, fun j j' he => ?_⟩
    have he' : labV c x k j.val = labV c x k j'.val := by
      rw [← lab_val hc hx hk h2 hcol, ← lab_val hc hx hk h2 hcol, he]
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hi j j' h he'
    · exact hi j' j h he'.symm

lemma neg_one_pow_ite (d : ℕ) : ((-1 : ℤˣ) ^ d) = if Odd d then -1 else 1 := by
  split_ifs with h
  · exact h.neg_one_pow
  · exact (Nat.not_odd_iff_even.1 h).neg_one_pow

lemma ite_mul_ite (a b : Prop) [Decidable a] [Decidable b] :
    ((if a then (-1 : ℤˣ) else 1) * if b then -1 else 1) = if xor (decide a) (decide b) then -1 else 1 := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]

lemma ite_eq_iff (a : Bool) (s : ℤˣ) : ((if a then (-1 : ℤˣ) else 1) = s) ↔ a = decide (s = -1) := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> cases a <;> simp [units_ne_neg_self]

/-- **The sign test as a parity test.** -/
theorem isignC_eq_iff (hc : Colouring n N col) (hx : Valid N x) (hk : k < x.e + 2)
    (hcol : ∀ j ≤ x.e, c j = col (vert x j)) (hl : Link col x (dOf x k) k) (s : ℤˣ) :
    isignC col x (dOf x k) k = s ↔
      xor (xor (decide (Odd (dOf x k))) (decide (Odd (univ.filter
        (fun p => invB x.π p = true)).card))) (decide (Odd (univ.filter (fun p : Fin (n + 1) × Fin (n + 1) =>
          decide (p.2 < p.1 ∧ ¬ labV c x k p.2.val < labV c x k p.1.val) = true)).card)) =
        decide (s = -1) := by
  have hinj := hl.inj
  have hlab : (univ.filter (fun p => invB (lab col x (dOf x k) k) p = true)) =
      univ.filter (fun p : Fin (n + 1) × Fin (n + 1) =>
        decide (p.2 < p.1 ∧ ¬ labV c x k p.2.val < labV c x k p.1.val) = true) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, invB, decide_eq_true_eq, Fin.lt_def,
      lab_val hc hx hk hl.2.1 hcol]
  rw [isignC, sgnC_par x.π.injective, sgnC_par hinj, hlab, neg_one_pow_ite, ite_mul_ite,
    ite_mul_ite]
  exact ite_eq_iff _ s

end WeakCirc
end Lemmata.PolyhedralPPAD
