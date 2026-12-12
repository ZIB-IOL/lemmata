module

public import Lemmata.GrothendieckLowerBounds.Statement
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section

namespace Lemmata.GrothendieckLowerBounds

open Finset

/-- A positive total gives a cyclic start with strictly positive nonempty prefix sums.
The values of `x` outside the first `n` terms are irrelevant. -/
theorem cyclic_positive_prefix {n : ℕ} (hn : 0 < n) (x : ℕ → ℝ)
    (ht : 0 < ∑ j ∈ range n, x j) :
    ∃ s < n, ∀ k : ℕ, 0 < k → k ≤ n →
      0 < ∑ j ∈ range k, x ((s + j) % n) := by
  let f (i : ℕ) := ∑ j ∈ range i, x j
  have zero : 0 ∈ range n := mem_range.mpr hn
  obtain ⟨i, hi, hmin⟩ := exists_min_image (range n) f ⟨0, zero⟩
  let minima := (range n).filter (fun a => f a = f i)
  have ih : i ∈ minima := mem_filter.mpr ⟨hi, rfl⟩
  obtain ⟨s, hs, hlast⟩ := exists_max_image minima id ⟨i, ih⟩
  obtain ⟨hsn, heq⟩ := mem_filter.mp hs
  have sn := mem_range.mp hsn
  have low (a : ℕ) (ha : a < n) : f s ≤ f a := heq ▸ hmin a (mem_range.mpr ha)
  have nonpos : f s ≤ 0 := by simpa [f] using low 0 hn
  have total : 0 < f n := ht
  have first (k : ℕ) (hk : s + k ≤ n) :
      ∑ j ∈ range k, x ((s + j) % n) = f (s + k) - f s := by
    unfold f
    rw [sum_range_add, add_sub_cancel_left]
    exact sum_congr rfl fun j hj => by
      rw [Nat.mod_eq_of_lt (by have := mem_range.mp hj; omega)]
  refine ⟨s, sn, fun k hk kn => ?_⟩
  by_cases h : s + k ≤ n
  · rw [first k h, sub_pos]
    rcases h.eq_or_lt with h' | h'
    · rw [h']
      exact nonpos.trans_lt total
    refine lt_of_le_of_ne (low _ h') ?_
    intro tie
    have mem : s + k ∈ minima := mem_filter.mpr ⟨mem_range.mpr h', tie.symm.trans heq⟩
    have contra : s + k ≤ s := hlast _ mem
    omega
  · let r := k - (n - s)
    have kr : n - s + r = k := by unfold r; omega
    have rn : r < n := by omega
    have wrap : ∑ j ∈ range r, x ((s + (n - s + j)) % n) = f r := by
      refine sum_congr rfl fun j hj => ?_
      have jn := (mem_range.mp hj).trans rn
      rw [show s + (n - s + j) = n + j by omega, Nat.add_mod_left, Nat.mod_eq_of_lt jn]
    rw [← kr, sum_range_add, first _ (by omega), wrap, show s + (n - s) = n by omega]
    linarith only [low r rn, total]

private theorem cone_price {z x y q h u w : ℝ} (hz : 0.585 ≤ z)
    (hv : x ^ 2 + y ^ 2 ≤ (0.101 * z) ^ 2)
    (hq : 0 ≤ q) (hh : q ≤ h)
    (hc : 10201 * (u ^ 2 + w ^ 2) ≤ 1000000 * (h - q) ^ 2) :
    0.585 * q ≤ h * z + u * x + w * y := by
  have sq : (u * x + w * y) ^ 2 ≤ ((h - q) * z) ^ 2 := by
    nlinarith only [sq_nonneg (u * y - w * x),
      mul_le_mul_of_nonneg_left hv (add_nonneg (sq_nonneg u) (sq_nonneg w)),
      mul_le_mul_of_nonneg_right hc (sq_nonneg z)]
  have nonneg := mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ z by linarith)
  have l : -(u * x + w * y) ≤ (h - q) * z := by
    exact le_of_sq_le_sq (by simpa only [neg_sq] using sq) nonneg
  linarith only [l, mul_le_mul_of_nonneg_left hz hq]

/-- A necessary one-norm test for a surviving prefix. The three price rows
approximate the scaled axial and transverse moments on the same bounded vector. -/
theorem priced_prefix {n : ℕ} (F Z X Y g : Fin n → ℝ) (hg : ∀ i, |g i| ≤ 1)
    {z x y q h u w L E c : ℝ} (hz : 0.585 ≤ z)
    (hv : x ^ 2 + y ^ 2 ≤ (0.101 * z) ^ 2)
    (hq : 0 ≤ q) (hh : q ≤ h)
    (hc : 10201 * (u ^ 2 + w ^ 2) ≤ 1000000 * (h - q) ^ 2)
    (hL : 0 ≤ L)
    (az : |(∑ i, Z i * g i) - L * z| ≤ E)
    (ax : |(∑ i, X i * g i) - L * x| ≤ E)
    (ay : |(∑ i, Y i * g i) - L * y| ≤ E)
    (hf : c < ∑ i, F i * g i) :
    c + 0.585 * q * L - (h + |u| + |w|) * E <
      ∑ i, |F i + h * Z i + u * X i + w * Y i| := by
  have err (a r : ℝ) (ha : |r| ≤ E) : -(|a| * E) ≤ a * r := by
    apply neg_le.mp
    calc
      _ ≤ |a * r| := neg_le_abs _
      _ ≤ |a| * E := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  have ez := err h _ az
  rw [abs_of_nonneg (hq.trans hh)] at ez
  have p := mul_le_mul_of_nonneg_left (cone_price hz hv hq hh hc) hL
  let T (i : Fin n) := F i + h * Z i + u * X i + w * Y i
  apply lt_of_lt_of_le (b := ∑ i, T i * g i)
  · simp only [T, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
    linarith only [p, ez, err u _ ax, err w _ ay, hf]
  · refine sum_le_sum fun i _ => (le_abs_self (T i * g i)).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hg i)

/-- Eliminate the exceptional part of the spherical average. Here `P` is the
vector score, `M` the sign supremum, `p` the exceptional probability and `e` the
integrated residual bound. The numerical enclosures are supplied by `cone.py`. -/
theorem kernel_endpoint {P M p e : ℝ} (hP : 0.99991898290808 ≤ P)
    (hp : 0.00063115489637 ≤ p) (hp' : p ≤ 0.00063115489638)
    (he : e ≤ 0.00001261102281)
    (hM : M ≤ max (0.693 * P) ((1 - p) * 0.6930806801 + 0.982 * p * M + e)) :
    M < 0.693141576433 * P := by
  rcases le_max_iff.mp hM with small | large
  · linarith only [hP, small]
  by_contra! h
  have pos : 0 ≤ M := by linarith only [hP, h]
  linarith only [large, he, hp, hP, h, mul_le_mul_of_nonneg_right hp' pos]

/-- Comparison with the reciprocal of the natural logarithm, including the margin. -/
theorem log_two_margin : 1 / Real.log 2 + 0.00001166434 < 1.44270670523 := by
  have lower : (0.6931471805599 : ℝ) < Real.log 2 := by
    have t : |(2⁻¹ : ℝ)| = 2⁻¹ := abs_of_pos (by norm_num)
    have z := Real.abs_log_sub_add_sum_range_le (show |(2⁻¹ : ℝ)| < 1 by rw [t]; norm_num) 48
    rw [t] at z
    norm_num1 at z
    rw [one_div (2 : ℝ), Real.log_inv] at z
    linarith only [(abs_le.mp z).2]
  rw [← lt_sub_iff_add_lt, div_lt_iff₀ (by linarith only [lower] : 0 < Real.log 2)]
  linarith only [lower]

private theorem transfer_grid {n m : ℕ} (H : BellMatrix n m)
    (x : Fin n → Fin 3 → ℝ) (y : Fin m → Fin 3 → ℝ)
    {P M r b t : ℝ} (hP : 0 < P) (hM : M ≤ 0.693141576433 * P)
    (hc : ClassicalUpper H M) (hx : UnitVectors x) (hy : UnitVectors y)
    (hb : 0 ≤ b) (hr : b ≤ r) (ht : t * 0.693141576433 < b ^ 2)
    (hQ : P * r ^ 2 ≤ vectorObj H x y) :
    GrothendieckLowerBound 3 t := by
  refine ⟨n, m, H, 0.693141576433 * P, by positivity, fun a ha => (hc a ha).trans hM,
    x, y, hx, hy, ?_⟩
  have hsq := pow_le_pow_left₀ hb hr 2
  rw [← mul_assoc, mul_comm _ P]
  exact (mul_lt_mul_of_pos_left (ht.trans_le hsq) hP).trans_le hQ

/-- At quadrature order 900 the grid has 810000 directions on each side.
The hypotheses supply the classical bound and the grid identities. -/
theorem order_three_grid {n m : ℕ} (H : BellMatrix n m)
    (x : Fin n → Fin 3 → ℝ) (y : Fin m → Fin 3 → ℝ)
    {P M r : ℝ} (hP : 0 < P) (hM : M ≤ 0.693141576433 * P)
    (hc : ClassicalUpper H M) (hx : UnitVectors x) (hy : UnitVectors y)
    (hr : 0.9999964 ≤ r) (hQ : P * r ^ 2 ≤ vectorObj H x y) :
    GrothendieckLowerBound 3 1.44269631 ∧ 1 / Real.log 2 < 1.44269631 := by
  refine ⟨transfer_grid H x y hP hM hc hx hy (by norm_num) hr (by norm_num) hQ, ?_⟩
  linarith only [log_two_margin]

/-- A finite quadrature witness, the two moment ranges, and the rational
enclosures imply the improved lower bound and strict separation from `1 / log 2`.
The grid construction and the exhaustive prefix search are external inputs. -/
theorem order_three_log_threshold {n m : ℕ} (H : BellMatrix n m)
    (x : Fin n → Fin 3 → ℝ) (y : Fin m → Fin 3 → ℝ)
    {P M p e r : ℝ} (hP : 0.99991898290808 ≤ P)
    (hp : 0.00063115489637 ≤ p) (hp' : p ≤ 0.00063115489638)
    (he : e ≤ 0.00001261102281)
    (hM : M ≤ max (0.693 * P) ((1 - p) * 0.6930806801 + 0.982 * p * M + e))
    (hc : ClassicalUpper H M) (hx : UnitVectors x) (hy : UnitVectors y)
    (hr : 1 - 1 / (10 : ℝ) ^ 12 ≤ r) (hQ : P * r ^ 2 ≤ vectorObj H x y) :
    GrothendieckLowerBound 3 1.44270670523 ∧
      GrothendieckLowerBound 3 (1 / Real.log 2) := by
  have bound := kernel_endpoint hP hp hp' he hM
  have pos : 0 < P := by linarith only [hP]
  have result : GrothendieckLowerBound 3 1.44270670523 :=
    transfer_grid H x y pos bound.le hc hx hy (by norm_num) hr (by norm_num) hQ
  refine ⟨result, ?_⟩
  obtain ⟨a, b, W, B, hB, hW, u, v, hu, hv, h⟩ := result
  have gap : 1 / Real.log 2 < 1.44270670523 := by linarith only [log_two_margin]
  exact ⟨a, b, W, B, hB, hW, u, v, hu, hv, (mul_lt_mul_of_pos_right gap hB).trans h⟩

end Lemmata.GrothendieckLowerBounds
