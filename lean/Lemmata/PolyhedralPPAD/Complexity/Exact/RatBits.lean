module

public import Lemmata.PolyhedralPPAD.Complexity.Exact.Projection
public import Mathlib.Data.Int.NatAbs
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Binary height of rational reals and determinants

`RatBits b x` allows a signed numerator and a nonzero signed denominator of absolute
value at most `2^b`. Bounds compose under arithmetic, including total division in ℝ.
For determinants we clear denominators once for the whole matrix. This keeps the
exponent polynomial even though the determinant has factorially many summands.
-/

open Finset
open scoped Classical
noncomputable section
namespace Lemmata.PolyhedralPPAD.Exact

def RatBits (b : ℕ) (x : ℝ) : Prop :=
  ∃ a d : ℤ, d ≠ 0 ∧ a.natAbs ≤ 2 ^ b ∧ d.natAbs ≤ 2 ^ b ∧ x = (a : ℝ) / d

namespace RatBits
variable {b c n : ℕ} {x y : ℝ}

lemma mono (hx : RatBits b x) (h : b ≤ c) : RatBits c x := by
  obtain ⟨a, d, hd, ha, hd', rfl⟩ := hx
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) h
  exact ⟨a, d, hd, ha.trans hp, hd'.trans hp, rfl⟩

lemma zero (b : ℕ) : RatBits b 0 :=
  ⟨0, 1, by decide, by simp, Nat.one_le_pow _ _ (by decide), by simp⟩

lemma one (b : ℕ) : RatBits b 1 :=
  ⟨1, 1, by decide, Nat.one_le_pow _ _ (by decide), Nat.one_le_pow _ _ (by decide), by simp⟩

lemma nat (n : ℕ) : RatBits n (n : ℝ) :=
  ⟨n, 1, by decide, by simpa using (Nat.lt_two_pow_self (n := n)).le,
    Nat.one_le_pow _ _ (by decide), by simp⟩

lemma of_rat (q : ℚ) (ha : q.num.natAbs ≤ b) (hd : q.den ≤ b) : RatBits b (q : ℝ) := by
  have hp := (Nat.lt_two_pow_self (n := b)).le
  refine ⟨q.num, q.den, by exact_mod_cast q.den_ne_zero, ha.trans hp, ?_, ?_⟩
  · simpa using hd.trans hp
  · exact_mod_cast (Rat.num_div_den q).symm

lemma exists_of_mem (hx : x ∈ ratS) : ∃ b, RatBits b x := by
  obtain ⟨q, rfl⟩ := mem_ratS.mp hx
  exact ⟨q.num.natAbs + q.den, of_rat q (by omega) (by omega)⟩

/-- Reduction to lowest terms never increases either magnitude. -/
lemma reduced {q : ℚ} (h : RatBits b (q : ℝ)) : q.num.natAbs ≤ 2 ^ b ∧ q.den ≤ 2 ^ b := by
  obtain ⟨a, d, hd, ha, hd', he⟩ := h
  rw [← Rat.cast_divInt] at he
  obtain ⟨r, hr, hr'⟩ := Rat.num_den_mk hd (Rat.cast_injective (α := ℝ) he)
  have hpos : 0 < r.natAbs := Int.natAbs_pos.mpr (by rintro rfl; simp [hr'] at hd)
  rw [hr, Int.natAbs_mul] at ha
  rw [hr', Int.natAbs_mul, Int.natAbs_natCast] at hd'
  exact ⟨(Nat.le_mul_of_pos_left _ hpos).trans ha, (Nat.le_mul_of_pos_left _ hpos).trans hd'⟩

lemma neg (hx : RatBits b x) : RatBits b (-x) := by
  obtain ⟨a, d, hd, ha, hd', rfl⟩ := hx
  exact ⟨-a, d, hd, by simpa using ha, hd', by simp [neg_div]⟩

lemma abs (hx : RatBits b x) : RatBits b |x| := by
  rcases le_total 0 x with h | h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_nonpos h]; exact hx.neg

lemma min (hx : RatBits b x) (hy : RatBits b y) : RatBits b (min x y) := by
  rcases le_total x y with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

lemma mul_bound {a d : ℤ} (ha : a.natAbs ≤ 2 ^ b) (hd : d.natAbs ≤ 2 ^ c) :
    (a * d).natAbs ≤ 2 ^ (b + c) := by
  rw [Int.natAbs_mul, pow_add]; exact Nat.mul_le_mul ha hd

lemma mul (hx : RatBits b x) (hy : RatBits c y) : RatBits (b + c) (x * y) := by
  obtain ⟨a, d, hd, ha, hd', rfl⟩ := hx
  obtain ⟨p, q, hq, hp, hq', rfl⟩ := hy
  exact ⟨a*p, d*q, mul_ne_zero hd hq, mul_bound ha hp, mul_bound hd' hq',
    by push_cast; rw [div_mul_div_comm]⟩

lemma inv (hx : RatBits b x) : RatBits b x⁻¹ := by
  obtain ⟨a, d, hd, ha, hd', rfl⟩ := hx
  by_cases h : a = 0
  · simp only [h, Int.cast_zero, zero_div, inv_zero]; exact zero _
  · exact ⟨d, a, h, hd', ha, inv_div _ _⟩

lemma div (hx : RatBits b x) (hy : RatBits c y) : RatBits (b + c) (x / y) := by
  rw [div_eq_mul_inv]; exact hx.mul hy.inv

lemma add (hx : RatBits b x) (hy : RatBits c y) : RatBits (b + c + 1) (x + y) := by
  obtain ⟨a, d, hd, ha, hd', rfl⟩ := hx
  obtain ⟨p, q, hq, hp, hq', rfl⟩ := hy
  refine ⟨a*q + d*p, d*q, mul_ne_zero hd hq, ?_, ?_, ?_⟩
  · rw [pow_succ, Nat.mul_two]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (mul_bound ha hq') (mul_bound hd' hp))
  · exact (mul_bound hd' hq').trans (Nat.pow_le_pow_right (by decide) (by omega))
  · push_cast
    rw [div_add_div _ _ (by exact_mod_cast hd) (by exact_mod_cast hq)]

lemma sub (hx : RatBits b x) (hy : RatBits c y) : RatBits (b + c + 1) (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma pow (hx : RatBits b x) (k : ℕ) : RatBits (k * b) (x ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact one _
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hx

variable {ι : Type*}

lemma sum {s : Finset ι} {f : ι → ℝ} (hf : ∀ i ∈ s, RatBits b (f i)) :
    RatBits (s.card * (b + 1)) (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero _
  | @insert a s ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha, Nat.succ_mul]
    rw [add_comm (f a), ← Nat.add_assoc]
    exact (ih (fun i hi => hf i (mem_insert_of_mem hi))).add (hf a (mem_insert_self _ _))

lemma listSum {l : List ι} {f : ι → ℝ} (hf : ∀ i ∈ l, RatBits b (f i)) :
    RatBits (l.length * (b + 1)) (l.map f).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]; exact zero _
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, add_comm (f a),
      ← Nat.add_assoc]
    exact (ih (fun i hi => hf i (List.mem_cons_of_mem _ hi))).add (hf a (by simp))

lemma prod {s : Finset ι} {f : ι → ℝ} (hf : ∀ i ∈ s, RatBits b (f i)) :
    RatBits (s.card * b) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact one _
  | @insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha, Nat.succ_mul, mul_comm (f a)]
    exact (ih (fun i hi => hf i (mem_insert_of_mem hi))).mul (hf a (mem_insert_self _ _))

lemma univSum [Fintype ι] {f : ι → ℝ} (hf : ∀ i, RatBits b (f i)) :
    RatBits (Fintype.card ι * (b + 1)) (∑ i, f i) :=
  sum fun i _ => hf i

lemma single [DecidableEq ι] (j i : ι) :
    RatBits 0 (Pi.single (M := fun _ : ι => ℝ) j 1 i) := by
  rw [Pi.single_apply]; split <;> first | exact zero _ | exact one _

end RatBits

/-! ### Common denominators and determinants -/

variable {ι : Type*} {n b : ℕ}

lemma intProd_bound (s : Finset ι) (a : ι → ℤ) (h : ∀ i, (a i).natAbs ≤ 2 ^ b)
    (hs : s.card ≤ n) : (∏ i ∈ s, a i).natAbs ≤ 2 ^ (b * n) := by
  change Int.natAbsHom _ ≤ _
  rw [map_prod, pow_mul]
  calc _ ≤ ∏ _i ∈ s, (2 ^ b : ℕ) := Finset.prod_le_prod fun i _ => h i
    _ ≤ _ := by rw [prod_const]; exact Nat.pow_le_pow_right (by positivity) hs

/-- A common denominator and integer numerators for a finite family. -/
theorem clear_ratBits [Fintype ι] {x : ι → ℝ} (h : ∀ i, RatBits b (x i))
    (hn : Fintype.card ι ≤ n) :
    ∃ (d : ℤ) (a : ι → ℤ), d ≠ 0 ∧ d.natAbs ≤ 2 ^ (b * n) ∧
      (∀ i, (a i).natAbs ≤ 2 ^ (b + b * n)) ∧ ∀ i, (a i : ℝ) = d * x i := by
  choose p q hq hp hq' hx using h
  refine ⟨∏ i, q i, fun i => p i * ∏ j ∈ univ.erase i, q j,
    prod_ne_zero_iff.mpr (fun i _ => hq i), intProd_bound _ _ hq' hn, fun i =>
    RatBits.mul_bound (hp i) (intProd_bound _ _ hq' ((card_le_univ _).trans hn)), fun i => ?_⟩
  rw [← mul_prod_erase univ q (mem_univ i), hx, Int.cast_mul, Int.cast_mul]
  have hi : (q i : ℝ) ≠ 0 := by exact_mod_cast hq i
  field_simp

variable [Fintype ι] [DecidableEq ι]

/-- The Leibniz formula contributes at most `n²` bits for the number of terms. -/
lemma intDet_bound (M : Matrix ι ι ℤ) (hn : Fintype.card ι ≤ n)
    (h : ∀ i j, (M i j).natAbs ≤ 2 ^ b) : M.det.natAbs ≤ 2 ^ (n * n + b * n) := by
  rw [Matrix.det_apply', pow_add]
  refine (Int.natAbs_sum_le _ _).trans ?_
  have hcard : Fintype.card (Equiv.Perm ι) ≤ 2 ^ (n * n) := by
    rw [Fintype.card_perm, pow_mul]
    exact (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left (hn.trans Nat.lt_two_pow_self.le) _).trans
      (Nat.pow_le_pow_right (by positivity) hn))
  calc _ ≤ ∑ _σ : Equiv.Perm ι, 2 ^ (b * n) := by
        refine sum_le_sum fun σ _ => ?_
        simp only [Int.cast_id, Int.natAbs_mul, Int.units_natAbs, one_mul]
        exact intProd_bound _ _ (fun i => h (σ i) i) hn
    _ ≤ _ := by rw [sum_const, card_univ, smul_eq_mul]; exact Nat.mul_le_mul_right _ hcard

/-- Height budget for a square matrix of order at most `n` with entry budget `b`. -/
def detBits (n b : ℕ) : ℕ := n * n + (b + b * (n * n)) * n

theorem RatBits.det {M : Matrix ι ι ℝ} (hn : Fintype.card ι ≤ n)
    (h : ∀ i j, RatBits b (M i j)) : RatBits (detBits n b) M.det := by
  obtain ⟨d, a, hd, hd', ha, he⟩ := clear_ratBits (x := fun p : ι × ι => M p.1 p.2)
    (fun p => h p.1 p.2) (n := n * n) (by rw [Fintype.card_prod]; exact Nat.mul_le_mul hn hn)
  let A : Matrix ι ι ℤ := Matrix.of fun i j => a (i, j)
  have he' : A.map (fun x => (x : ℝ)) = (d : ℝ) • M := by
    ext i j; exact he (i, j)
  refine ⟨A.det, d ^ Fintype.card ι, pow_ne_zero _ hd,
    intDet_bound A hn (fun i j => ha (i, j)), ?_, ?_⟩
  · rw [Int.natAbs_pow]
    refine (Nat.pow_le_pow_left hd' _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul (Nat.le_add_left _ b) hn).trans (Nat.le_add_left _ _))
  · rw [Int.cast_det, he', Matrix.det_smul, Int.cast_pow, eq_div_iff (pow_ne_zero _ (by exact_mod_cast hd))]
    exact mul_comm _ _

/-- Cramer's rule with a uniform height bound. The right side is the given linear
combination of columns, so no inverse algorithm is needed. -/
theorem RatBits.cramer {M : Matrix ι ι ℝ} (hn : Fintype.card ι ≤ n)
    (hM : ∀ i j, RatBits b (M i j)) (hd : M.det ≠ 0) {c : ι → ℝ}
    (h : ∀ k, RatBits b (∑ i, c i • M k i)) (j : ι) :
    RatBits (detBits n b + detBits n b) (c j) := by
  have hh : ∀ i l, RatBits b ((M.updateCol j (fun k => ∑ i, c i • M k i)) i l) := by
    intro i l
    rw [Matrix.updateCol_apply]
    split
    · exact h i
    · exact hM i l
  have := (RatBits.det hn hh).div (RatBits.det hn hM)
  rwa [Matrix.det_updateCol_sum, smul_eq_mul, mul_div_cancel_right₀ _ hd] at this

end Lemmata.PolyhedralPPAD.Exact
