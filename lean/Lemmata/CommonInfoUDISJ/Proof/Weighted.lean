module

public import Lemmata.CommonInfoUDISJ.Proof.Seed
public import Lemmata.CommonInfoUDISJ.Proof.CutPaste

@[expose] public section

/-!
# Seeds of weighted patterns of unique disjointness

The bound for the seeds of unique disjointness has a version for matrices in which the rows and
the columns carry nonnegative weights: the entry of a disjoint pair is the product of the two
weights, and the entry of a pair with exactly one common element is `1 - ε` times this product.
Submatrices are the case of weights zero and one. The coordinates are no longer independent given
the condition, so the direct sum property is replaced by the subadditivity of the entropy: the
information of a seed is at least the entropy of the row and the column given the condition,
minus the sum over the coordinates of the entropies of the two bits given the seed and the
condition. Each of these is at most `log 2 · (1 - ε / 8)`, whatever the weights are.
-/

namespace Lemmata.CommonInfoUDISJ

open Real Lemmata.ExtendedFormulations

/-- The estimate behind the cut and paste argument with weights, for real numbers. -/
theorem weighted_core {A G B Y X ε : ℝ} (hA : 0 ≤ A) (hG : 0 ≤ G) (hB : 0 ≤ B) (hε : ε ≤ 1)
    (h1 : Y ^ 2 ≤ (1 - ε) * (G * B)) (h2 : X ^ 2 ≤ A * (G + B + 2 * Y)) :
    X ≤ (1 - ε / 8) * (2 * A + G + B) / 2 := by
  -- the bound on `Y`
  obtain ⟨c, hc⟩ : ∃ c, c = (1 - ε / 2) * (G + B) / 2 := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact div_nonneg (mul_nonneg (by linarith) (add_nonneg hG hB)) (by norm_num)
  have hYc : Y ≤ c := by
    by_contra hcon
    have hlt : c < Y := not_le.mp hcon
    have h3 := mul_self_lt_mul_self hc0 hlt
    have h4 : G * B ≤ (G + B) ^ 2 / 4 := by nlinarith [sq_nonneg (G - B)]
    have h5 : (1 - ε) ≤ (1 - ε / 2) ^ 2 := by nlinarith [sq_nonneg ε]
    have h6 : (1 - ε) * (G * B) ≤ (1 - ε / 2) ^ 2 * ((G + B) ^ 2 / 4) :=
      (mul_le_mul_of_nonneg_left h4 (by linarith)).trans
        (mul_le_mul_of_nonneg_right h5 (by positivity))
    have h7 : c * c = (1 - ε / 2) ^ 2 * ((G + B) ^ 2 / 4) := by
      rw [hc]
      ring
    have h8 : Y ^ 2 = Y * Y := sq Y
    linarith
  -- the bound on `X`
  obtain ⟨d, hd⟩ : ∃ d, d = (1 - ε / 8) * (2 * A + G + B) / 2 := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := by
    rw [hd]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  rw [← hd]
  by_contra hcon
  have hlt : d < X := not_le.mp hcon
  have h3 := mul_self_lt_mul_self hd0 hlt
  have h4 : A * (G + B + 2 * Y) ≤ A * ((G + B) * (2 - ε / 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ hA
    have e : (G + B) * (2 - ε / 2) = G + B + 2 * c := by
      rw [hc]
      ring
    rw [e]
    linarith
  have h5 : 2 * A * (G + B) ≤ (2 * A + G + B) ^ 2 / 4 := by
    nlinarith [sq_nonneg (2 * A - (G + B))]
  have h6 : (1 - ε / 4) ≤ (1 - ε / 8) ^ 2 := by nlinarith [sq_nonneg ε]
  have h7 : A * ((G + B) * (2 - ε / 2)) ≤ (1 - ε / 8) ^ 2 * ((2 * A + G + B) ^ 2 / 4) :=
    calc A * ((G + B) * (2 - ε / 2)) = (1 - ε / 4) * (2 * A * (G + B)) := by ring
      _ ≤ (1 - ε / 4) * ((2 * A + G + B) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left h5 (by linarith)
      _ ≤ (1 - ε / 8) ^ 2 * ((2 * A + G + B) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_right h6 (by positivity)
  have h8 : d * d = (1 - ε / 8) ^ 2 * ((2 * A + G + B) ^ 2 / 4) := by
    rw [hd]
    ring
  have h9 : X ^ 2 = X * X := sq X
  linarith

/-- **Cut and paste for a `2 × 2` pattern with weights.** Let `τ₀, τ₁, υ₀, υ₁` be nonnegative
functions on a finite set such that the sums of `τ_s υ_t` are `R_s Q_t` for `(s, t) ≠ (1, 1)`
and `(1 - ε) R₁ Q₁` for `s = t = 1`. Then
`∑ √(τ₀ υ₀ · τ₀ υ₁) + ∑ √(τ₀ υ₀ · τ₁ υ₀) ≤ (1 - ε / 8) (2 R₀ Q₀ + R₀ Q₁ + R₁ Q₀) / 2`. -/
theorem hellinger_weighted {K : Type*} [Fintype K] (τ₀ τ₁ υ₀ υ₁ : K → ℝ) (hτ₀ : ∀ k, 0 ≤ τ₀ k)
    (hτ₁ : ∀ k, 0 ≤ τ₁ k) (hυ₀ : ∀ k, 0 ≤ υ₀ k) (hυ₁ : ∀ k, 0 ≤ υ₁ k) {R₀ R₁ Q₀ Q₁ ε : ℝ}
    (hR₀ : 0 ≤ R₀) (hR₁ : 0 ≤ R₁) (hQ₀ : 0 ≤ Q₀) (hQ₁ : 0 ≤ Q₁) (hε1 : ε ≤ 1)
    (h00 : ∑ k, τ₀ k * υ₀ k = R₀ * Q₀) (h01 : ∑ k, τ₀ k * υ₁ k = R₀ * Q₁)
    (h10 : ∑ k, τ₁ k * υ₀ k = R₁ * Q₀) (h11 : ∑ k, τ₁ k * υ₁ k = (1 - ε) * (R₁ * Q₁)) :
    ∑ k, √(τ₀ k * υ₀ k * (τ₀ k * υ₁ k)) + ∑ k, √(τ₀ k * υ₀ k * (τ₁ k * υ₀ k)) ≤
      (1 - ε / 8) * (2 * (R₀ * Q₀) + R₀ * Q₁ + R₁ * Q₀) / 2 := by
  obtain ⟨p, hp⟩ : ∃ p : K → ℝ, p = fun k => √(τ₀ k * υ₀ k) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : K → ℝ, q = fun k => √(τ₀ k * υ₁ k) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : K → ℝ, r = fun k => √(τ₁ k * υ₀ k) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : K → ℝ, t = fun k => √(τ₁ k * υ₁ k) := ⟨_, rfl⟩
  have hp0 : ∀ k, 0 ≤ p k := fun k => by rw [hp]; exact sqrt_nonneg _
  have hq0 : ∀ k, 0 ≤ q k := fun k => by rw [hq]; exact sqrt_nonneg _
  have hr0 : ∀ k, 0 ≤ r k := fun k => by rw [hr]; exact sqrt_nonneg _
  have ht0 : ∀ k, 0 ≤ t k := fun k => by rw [ht]; exact sqrt_nonneg _
  have hp2 : ∀ k, p k ^ 2 = τ₀ k * υ₀ k := fun k => by
    rw [hp]
    exact sq_sqrt (mul_nonneg (hτ₀ k) (hυ₀ k))
  have hq2 : ∀ k, q k ^ 2 = τ₀ k * υ₁ k := fun k => by
    rw [hq]
    exact sq_sqrt (mul_nonneg (hτ₀ k) (hυ₁ k))
  have hr2 : ∀ k, r k ^ 2 = τ₁ k * υ₀ k := fun k => by
    rw [hr]
    exact sq_sqrt (mul_nonneg (hτ₁ k) (hυ₀ k))
  have ht2 : ∀ k, t k ^ 2 = τ₁ k * υ₁ k := fun k => by
    rw [ht]
    exact sq_sqrt (mul_nonneg (hτ₁ k) (hυ₁ k))
  have hpq : ∀ k, √(τ₀ k * υ₀ k * (τ₀ k * υ₁ k)) = p k * q k := fun k => by
    rw [hp, hq]
    exact sqrt_mul (mul_nonneg (hτ₀ k) (hυ₀ k)) _
  have hpr : ∀ k, √(τ₀ k * υ₀ k * (τ₁ k * υ₀ k)) = p k * r k := fun k => by
    rw [hp, hr]
    exact sqrt_mul (mul_nonneg (hτ₀ k) (hυ₀ k)) _
  have hqr : ∀ k, q k * r k = p k * t k := fun k => by
    rw [hq, hr, hp, ht]
    simp only
    rw [← sqrt_mul (mul_nonneg (hτ₀ k) (hυ₁ k)), ← sqrt_mul (mul_nonneg (hτ₀ k) (hυ₀ k))]
    congr 1
    ring
  have ep : ∑ k, p k ^ 2 = R₀ * Q₀ := by
    rw [← h00]
    exact Finset.sum_congr rfl fun k _ => hp2 k
  have eq : ∑ k, q k ^ 2 = R₀ * Q₁ := by
    rw [← h01]
    exact Finset.sum_congr rfl fun k _ => hq2 k
  have er : ∑ k, r k ^ 2 = R₁ * Q₀ := by
    rw [← h10]
    exact Finset.sum_congr rfl fun k _ => hr2 k
  have et : ∑ k, t k ^ 2 = (1 - ε) * (R₁ * Q₁) := by
    rw [← h11]
    exact Finset.sum_congr rfl fun k _ => ht2 k
  have hYsq : (∑ k, p k * t k) ^ 2 ≤ (1 - ε) * (R₀ * Q₁ * (R₁ * Q₀)) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p t
    rw [ep, et] at h
    refine h.trans (le_of_eq ?_)
    ring
  have hqrsum : ∑ k, (q k + r k) ^ 2 = R₀ * Q₁ + R₁ * Q₀ + 2 * ∑ k, p k * t k := by
    have e : ∀ k, (q k + r k) ^ 2 = q k ^ 2 + r k ^ 2 + 2 * (p k * t k) := fun k => by
      rw [← hqr k]
      ring
    rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_add_distrib, Finset.sum_add_distrib,
      eq, er, ← Finset.mul_sum]
  have hXsq : (∑ k, p k * (q k + r k)) ^ 2 ≤
      R₀ * Q₀ * (R₀ * Q₁ + R₁ * Q₀ + 2 * ∑ k, p k * t k) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p fun k => q k + r k
    rw [ep, hqrsum] at h
    exact h
  have hfinal := weighted_core (mul_nonneg hR₀ hQ₀) (mul_nonneg hR₀ hQ₁) (mul_nonneg hR₁ hQ₀)
    hε1 hYsq hXsq
  rw [Finset.sum_congr rfl fun k _ => hpq k, Finset.sum_congr rfl fun k _ => hpr k,
    ← Finset.sum_add_distrib]
  have e : ∑ k, (p k * q k + p k * r k) = ∑ k, p k * (q k + r k) :=
    Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  exact hfinal

/-- A sum over the pairs of a value and a condition, where the condition consists of a coin and
a remaining part. -/
theorem sum_split_coin {K Λ Λ' : Type*} [Fintype K] [Fintype Λ] [Fintype Λ']
    (e : Λ ≃ Bool × Λ') (F : K × Λ → ℝ) :
    ∑ x, F x = ∑ c, (∑ k, F (k, e.symm (true, c)) + ∑ k, F (k, e.symm (false, c))) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type,
    Fintype.sum_bool, ← Finset.sum_add_distrib]

/-- **One coordinate, with weights.** Let the condition `Z` consist of a coin and a remaining
part `c`, and let the joint law of a bit `S`, a variable `Y` and `Z` be `τ₀ υ_s / W` for heads
and `τ_s υ₀ / W` for tails, where for every `c` the sums of `τ_s υ_t` over the values of `Y` are
`R_s Q_t`, and `(1 - ε) R₁ Q₁` for `s = t = 1`. Then `H[S | Y, Z] ≤ log 2 · (1 - ε / 8)`. -/
theorem coordinate_entropy_bound {Ω K Λ Λ' : Type*} [Fintype Ω] [Fintype K] [Fintype Λ]
    [Fintype Λ'] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1) (S : Ω → Bool)
    (Y : Ω → K) (Z : Ω → Λ) (e : Λ ≃ Bool × Λ') (τ υ : Bool → Λ' → K → ℝ)
    (hτ : ∀ s c k, 0 ≤ τ s c k) (hυ : ∀ s c k, 0 ≤ υ s c k) (R Q : Bool → Λ' → ℝ)
    (hR : ∀ s c, 0 ≤ R s c) (hQ : ∀ s c, 0 ≤ Q s c) {W ε : ℝ} (hW : 0 < W) (hε1 : ε ≤ 1)
    (hN : ∀ s t c, ∑ k, τ s c k * υ t c k =
      (if s = true ∧ t = true then 1 - ε else 1) * (R s c * Q t c))
    (hheads : ∀ s k c, law P (fun ω => (S ω, Y ω, Z ω)) (s, k, e.symm (true, c)) =
      τ false c k * υ s c k / W)
    (htails : ∀ s k c, law P (fun ω => (S ω, Y ω, Z ω)) (s, k, e.symm (false, c)) =
      τ s c k * υ false c k / W) :
    condEntropy P S (fun ω => (Y ω, Z ω)) ≤ log 2 * (1 - ε / 8) := by
  have h00 : ∀ c, ∑ k, τ false c k * υ false c k = R false c * Q false c := fun c => by
    simpa using hN false false c
  have h01 : ∀ c, ∑ k, τ false c k * υ true c k = R false c * Q true c := fun c => by
    simpa using hN false true c
  have h10 : ∀ c, ∑ k, τ true c k * υ false c k = R true c * Q false c := fun c => by
    simpa using hN true false c
  have h11 : ∀ c, ∑ k, τ true c k * υ true c k = (1 - ε) * (R true c * Q true c) := fun c => by
    simpa using hN true true c
  -- the total mass
  have hmass : ∑ c, (2 * (R false c * Q false c) + R false c * Q true c +
      R true c * Q false c) = W := by
    have h1 : ∑ t, law P (fun ω => (S ω, Y ω, Z ω)) t = 1 := by rw [sum_law, hP1]
    rw [Fintype.sum_prod_type, Fintype.sum_bool,
      sum_split_coin e fun x => law P (fun ω => (S ω, Y ω, Z ω)) (true, x),
      sum_split_coin e fun x => law P (fun ω => (S ω, Y ω, Z ω)) (false, x),
      ← Finset.sum_add_distrib] at h1
    simp only [hheads, htails, ← Finset.sum_div, h00, h01, h10] at h1
    have h2 : ∀ c, R false c * Q true c / W + R true c * Q false c / W +
        (R false c * Q false c / W + R false c * Q false c / W) =
          (2 * (R false c * Q false c) + R false c * Q true c + R true c * Q false c) / W :=
      fun c => by ring
    rw [Finset.sum_congr rfl fun c _ => h2 c, ← Finset.sum_div] at h1
    exact (div_eq_one_iff_eq hW.ne').mp h1
  -- the square roots
  have hsqrt : ∀ x y : ℝ, √(x / W * (y / W)) = √(x * y) / W := by
    intro x y
    rw [show x / W * (y / W) = x * y / W ^ 2 by ring, sqrt_div', sqrt_sq hW.le]
    positivity
  have hsum : ∑ x : K × Λ, √(law P (fun ω => (S ω, Y ω, Z ω)) (false, x) *
      law P (fun ω => (S ω, Y ω, Z ω)) (true, x)) ≤ (1 - ε / 8) / 2 := by
    rw [sum_split_coin e]
    simp only [hheads, htails, hsqrt]
    have hc : ∀ c, ∑ k, √(τ false c k * υ false c k * (τ false c k * υ true c k)) / W +
        ∑ k, √(τ false c k * υ false c k * (τ true c k * υ false c k)) / W ≤
          (1 - ε / 8) * (2 * (R false c * Q false c) + R false c * Q true c +
            R true c * Q false c) / 2 / W := fun c => by
      rw [← Finset.sum_div, ← Finset.sum_div, ← add_div]
      exact div_le_div_of_nonneg_right (hellinger_weighted (τ false c) (τ true c) (υ false c)
        (υ true c) (hτ _ c) (hτ _ c) (hυ _ c) (hυ _ c) (hR _ c) (hR _ c) (hQ _ c) (hQ _ c) hε1
        (h00 c) (h01 c) (h10 c) (h11 c)) hW.le
    refine (Finset.sum_le_sum fun c _ => hc c).trans (le_of_eq ?_)
    have e : ∀ c, (1 - ε / 8) * (2 * (R false c * Q false c) + R false c * Q true c +
        R true c * Q false c) / 2 / W = (1 - ε / 8) / 2 / W *
          (2 * (R false c * Q false c) + R false c * Q true c + R true c * Q false c) :=
      fun c => by ring
    rw [Finset.sum_congr rfl fun c _ => e c, ← Finset.mul_sum, hmass]
    field_simp
  have hlin := Proof.entropy_hellinger P S (fun ω => (Y ω, Z ω)) hP
  calc condEntropy P S (fun ω => (Y ω, Z ω)) ≤ 2 * log 2 * ((1 - ε / 8) / 2) :=
        hlin.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = log 2 * (1 - ε / 8) := by ring

variable {α K : Type*} [Fintype α] [DecidableEq α] [Fintype K]

/-- A matrix on 0/1 vectors has the **weighted pattern of unique disjointness** with parameter
`ε` and weights `φ` of the rows and `ψ` of the columns if its entries are `φ a * ψ b` on
disjoint pairs and `(1 - ε) * (φ a * ψ b)` on pairs with exactly one common element. -/
def IsWeightedPattern (ε : ℝ) (φ ψ : (α → Bool) → ℝ) (M : Matrix (α → Bool) (α → Bool) ℝ) :
    Prop :=
  (∀ a b, (∀ i, ¬(a i = true ∧ b i = true)) → M a b = φ a * ψ b) ∧
    ∀ a b j, a j = true → b j = true → (∀ i, i ≠ j → ¬(a i = true ∧ b i = true)) →
      M a b = (1 - ε) * (φ a * ψ b)

variable {M : Matrix (α → Bool) (α → Bool) ℝ} {T : Matrix (α → Bool) K ℝ}
  {U : Matrix K (α → Bool) ℝ} {ε : ℝ} {φ ψ : (α → Bool) → ℝ}

/-- The entries of the matrix on the vectors that are joined at `j` from disjoint parts. -/
theorem weighted_join (hM : IsWeightedPattern ε φ ψ M) (j : α) (s t : Bool)
    {c' a' b' : {i // i ≠ j} → Bool} (h0 : rowW c' a' * colW c' b' ≠ 0) :
    M (joinAt j s a') (joinAt j t b') =
      (if s = true ∧ t = true then 1 - ε else 1) *
        (φ (joinAt j s a') * ψ (joinAt j t b')) := by
  have hd := disjoint_of_weight_ne_zero h0
  split_ifs with hst
  · refine hM.2 _ _ j ?_ ?_ fun i hi => ?_
    · rw [joinAt_self, hst.1]
    · rw [joinAt_self, hst.2]
    · have := hd ⟨i, hi⟩
      rwa [← joinAt_ne j s a' ⟨i, hi⟩, ← joinAt_ne j t b' ⟨i, hi⟩] at this
  · rw [one_mul]
    refine hM.1 _ _ fun i => ?_
    by_cases hi : i = j
    · subst hi
      rwa [joinAt_self, joinAt_self]
    · have := hd ⟨i, hi⟩
      rwa [← joinAt_ne j s a' ⟨i, hi⟩, ← joinAt_ne j t b' ⟨i, hi⟩] at this

/-- The total weight of the rows with bit `s` at `j` that are allowed by the coins `c'` at the
other coordinates. -/
def rowMass (φ : (α → Bool) → ℝ) (j : α) (s : Bool) (c' : {i // i ≠ j} → Bool) : ℝ :=
  ∑ a', rowW c' a' * φ (joinAt j s a')

/-- The total weight of the columns with bit `t` at `j` that are allowed by the coins `c'` at
the other coordinates. -/
def colMass (ψ : (α → Bool) → ℝ) (j : α) (t : Bool) (c' : {i // i ≠ j} → Bool) : ℝ :=
  ∑ b', colW c' b' * ψ (joinAt j t b')

/-- The sums over the seed of the products of the row and column sums, with weights. -/
theorem sum_rowSum_mul_colSum_weighted (hM : IsWeightedPattern ε φ ψ M)
    (h : IsNonnegFactorization M T U) (j : α) (s t : Bool) (c' : {i // i ≠ j} → Bool) :
    ∑ k, rowSum T j s c' k * colSum U j t c' k =
      (if s = true ∧ t = true then 1 - ε else 1) * (rowMass φ j s c' * colMass ψ j t c') := by
  have e1 : ∀ k, rowSum T j s c' k * colSum U j t c' k =
      ∑ a', ∑ b', rowW c' a' * colW c' b' * (T (joinAt j s a') k * U k (joinAt j t b')) := by
    intro k
    rw [rowSum, colSum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => by ring
  rw [Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_comm]
  have e2 : ∀ a' : {i // i ≠ j} → Bool,
      ∑ k, ∑ b', rowW c' a' * colW c' b' * (T (joinAt j s a') k * U k (joinAt j t b')) =
        ∑ b', (if s = true ∧ t = true then 1 - ε else 1) *
          ((rowW c' a' * φ (joinAt j s a')) * (colW c' b' * ψ (joinAt j t b'))) := by
    intro a'
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [← Finset.mul_sum, ← h.2.2]
    by_cases h0 : rowW c' a' * colW c' b' = 0
    · rw [h0, zero_mul]
      have e : rowW c' a' * φ (joinAt j s a') * (colW c' b' * ψ (joinAt j t b')) =
          rowW c' a' * colW c' b' * (φ (joinAt j s a') * ψ (joinAt j t b')) := by ring
      rw [e, h0, zero_mul, mul_zero]
    · rw [weighted_join hM j s t h0]
      ring
  rw [Finset.sum_congr rfl fun a' _ => e2 a', rowMass, colMass, Finset.sum_mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.mul_sum]

/-- If a pair of bits is a function of a bit and the condition wherever the distribution is
positive, its conditional entropy is at most that of the bit. -/
theorem condEntropy_le_of_eq_on_support {Ω β γ δ : Type*} [Fintype Ω] [Fintype β] [Fintype γ]
    [Fintype δ] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (X : Ω → β) (S : Ω → δ) (Z : Ω → γ)
    (G : δ → γ → β) (h : ∀ ω, P ω ≠ 0 → X ω = G (S ω) (Z ω)) :
    condEntropy P X Z ≤ condEntropy P S Z := by
  have e : law P (fun ω => (X ω, Z ω)) = law P (fun ω => (G (S ω) (Z ω), Z ω)) :=
    law_congr_of_ne_zero P fun ω hω => by rw [h ω hω]
  have hle := entropy_law_comp_le hP (fun ω => (S ω, Z ω)) fun t : δ × γ => (G t.1 t.2, t.2)
  unfold condEntropy
  rw [e]
  exact sub_le_sub_right hle _

/-- **Seeds of weighted unique disjointness.** For a matrix on 0/1 vectors with the weighted
pattern of unique disjointness, the information of a seed given the condition of unique
disjointness is at least the entropy of the row and the column given the condition, minus
`n · log 2 · (1 - ε / 8)`. -/
theorem seedInfo_weighted_ge (hε1 : ε ≤ 1) (hφ : ∀ a, 0 ≤ φ a) (hψ : ∀ b, 0 ≤ ψ b)
    (hM : IsWeightedPattern ε φ ψ M) (h : IsNonnegFactorization M T U)
    (hW : 0 < ∑ y, seedWeight (boolCond α) T U y) :
    condEntropy (seedLaw (boolCond α) T U) (fun x => (x.2.1, x.2.2.1)) (fun x => x.1) -
        Fintype.card α * (log 2 * (1 - ε / 8)) ≤ seedInfo (boolCond α) T U := by
  obtain ⟨P, hPdef⟩ : ∃ P, P = seedLaw (boolCond α) T U := ⟨_, rfl⟩
  rw [← hPdef]
  have hP : ∀ x, 0 ≤ P x := fun x => by
    rw [hPdef]
    exact seedLaw_nonneg boolCond_nonneg h.1 h.2.1 x
  have hP1 : ∑ x, P x = 1 := by
    rw [hPdef]
    exact (isDistribution_seedLaw boolCond_nonneg h.1 h.2.1 hW.ne').2
  have hsub : seedInfo (boolCond α) T U =
      condEntropy P (fun x => (x.2.1, x.2.2.1)) (fun x => x.1) -
        condEntropy P (fun x => (x.2.1, x.2.2.1)) (fun x => (x.2.2.2, x.1)) := by
    rw [hPdef]
    exact condMutualInfo_eq_sub _ _ _ _
  -- the pairs of bits
  obtain ⟨X, hX⟩ : ∃ X : (α → Bool) × (α → Bool) × (α → Bool) × K → α → Bool × Bool,
      X = fun x i => (x.2.1 i, x.2.2.1 i) := ⟨_, rfl⟩
  have h1 : condEntropy P (fun x => (x.2.1, x.2.2.1)) (fun x => (x.2.2.2, x.1)) ≤
      condEntropy P X fun x => (x.2.2.2, x.1) := by
    have h := condEntropy_comp_le hP X
      (fun p : α → Bool × Bool => ((fun i => (p i).1 : α → Bool), (fun i => (p i).2 : α → Bool)))
      fun x => (x.2.2.2, x.1)
    rw [hX] at h ⊢
    exact h
  have h2 := condEntropy_pi_le hP X fun x => (x.2.2.2, x.1)
  -- one coordinate
  have h3 : ∀ j, condEntropy P (fun x => X x j) (fun x => (x.2.2.2, x.1)) ≤
      log 2 * (1 - ε / 8) := by
    intro j
    have ha : condEntropy P (fun x => X x j) (fun x => (x.2.2.2, x.1)) ≤
        condEntropy P (fun x => x.2.1 j || x.2.2.1 j) fun x => (x.2.2.2, x.1) := by
      refine condEntropy_le_of_eq_on_support hP _ _ _
        (fun (s : Bool) (w : K × (α → Bool)) => if w.2 j = true then (false, s) else (s, false))
        fun x hx => ?_
      obtain ⟨c, a, b, k⟩ := x
      have hw : seedWeight (boolCond α) T U (c, a, b, k) ≠ 0 := by
        intro h0
        apply hx
        rw [hPdef, seedLaw, h0, zero_div]
      have hcond : boolCond α c a b ≠ 0 := fun h0 => hw (by rw [seedWeight, h0, zero_mul])
      rw [boolCond_eq_prod] at hcond
      have hj : rowBit (c j) (a j) * colBit (c j) (b j) ≠ 0 := fun h0 =>
        hcond (Finset.prod_eq_zero (Finset.mem_univ j) h0)
      rw [hX]
      simp only
      rcases hcj : c j with _ | _
      · have hb : b j = false := by
          by_contra hb
          have hb' : b j = true := by simpa using hb
          apply hj
          rw [hcj, hb']
          simp [rowBit, colBit]
        simp [hb]
      · have ha' : a j = false := by
          by_contra ha'
          have ha'' : a j = true := by simpa using ha'
          apply hj
          rw [hcj, ha'']
          simp [rowBit, colBit]
        simp [ha']
    refine ha.trans ?_
    refine coordinate_entropy_bound P hP hP1 _ _ _ (splitAt j) (rowSum T j) (colSum U j) ?_ ?_
      (rowMass φ j) (colMass ψ j) ?_ ?_ hW hε1
      (fun s t c' => sum_rowSum_mul_colSum_weighted hM h j s t c') ?_ ?_
    · intro s c k
      exact Finset.sum_nonneg fun a' _ => mul_nonneg (rowW_nonneg _ _) (h.1 _ _)
    · intro s c k
      exact Finset.sum_nonneg fun b' _ => mul_nonneg (colW_nonneg _ _) (h.2.1 _ _)
    · intro s c
      exact Finset.sum_nonneg fun a' _ => mul_nonneg (rowW_nonneg _ _) (hφ _)
    · intro s c
      exact Finset.sum_nonneg fun b' _ => mul_nonneg (colW_nonneg _ _) (hψ _)
    · intro s k c'
      rw [splitAt_symm_apply, hPdef]
      refine (law_coordinate T U j true s c' k).trans ?_
      cases s <;> simp [rowBit, colBit]
    · intro s k c'
      rw [splitAt_symm_apply, hPdef]
      refine (law_coordinate T U j false s c' k).trans ?_
      cases s <;> simp [rowBit, colBit]
  have h4 : ∑ j, condEntropy P (fun x => X x j) (fun x => (x.2.2.2, x.1)) ≤
      Fintype.card α * (log 2 * (1 - ε / 8)) := by
    refine (Finset.sum_le_sum fun j _ => h3 j).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsub]
  linarith

/-- **The entropy given the condition.** If the weights of the triples of coins, a row and a
column are zero or one, then the entropy of the row and the column given the coins is at least
the logarithm of the total weight minus `n · log 2`. -/
theorem condEntropy_seed_ge (h : IsNonnegFactorization M T U)
    (hW : 0 < ∑ y, seedWeight (boolCond α) T U y)
    (h01 : ∀ c a b, boolCond α c a b * M a b = 0 ∨ boolCond α c a b * M a b = 1) :
    log (∑ y, seedWeight (boolCond α) T U y) - Fintype.card α * log 2 ≤
      condEntropy (seedLaw (boolCond α) T U) (fun x => (x.2.1, x.2.2.1)) fun x => x.1 := by
  obtain ⟨P, hPdef⟩ : ∃ P, P = seedLaw (boolCond α) T U := ⟨_, rfl⟩
  obtain ⟨W, hWdef⟩ : ∃ W, W = ∑ y, seedWeight (boolCond α) T U y := ⟨_, rfl⟩
  rw [← hPdef, ← hWdef]
  rw [← hWdef] at hW
  have hP : IsDistribution P := by
    rw [hPdef]
    exact isDistribution_seedLaw boolCond_nonneg h.1 h.2.1 (by rw [← hWdef]; exact hW.ne')
  have hW' : W = ∑ z, ∑ a, ∑ b, boolCond α z a b * M a b := by
    rw [hWdef, sum_seedWeight_of_factorization _ h]
  -- the law of the row, the column and the coins
  obtain ⟨w, hw⟩ : ∃ w : ((α → Bool) × (α → Bool)) × (α → Bool) → ℝ,
      w = fun t => boolCond α t.2 t.1.1 t.1.2 * M t.1.1 t.1.2 := ⟨_, rfl⟩
  have hw01 : ∀ t, w t = 0 ∨ w t = 1 := fun t => by
    rw [hw]
    exact h01 t.2 t.1.1 t.1.2
  have hinj : Function.Injective fun t : (α → Bool) × (α → Bool) × (α → Bool) =>
      ((t.2.1, t.2.2), t.1) := by
    rintro ⟨c₁, a₁, b₁⟩ ⟨c₂, a₂, b₂⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [h1, h2, h3]
  have hlaw : law P (fun x => ((x.2.1, x.2.2.1), x.1)) = fun t => w t / W := by
    funext t
    obtain ⟨⟨a, b⟩, c⟩ := t
    have hl := law_comp_injective P (fun x => (x.1, x.2.1, x.2.2.1)) hinj (c, a, b)
    rw [hPdef, law_seedLaw_condition _ h, ← hW'] at hl
    rw [hPdef, hw]
    exact hl
  have hsumw : ∑ t, w t = W := by
    rw [hW', hw, Fintype.sum_prod_type, Fintype.sum_prod_type]
    calc ∑ a, ∑ b, ∑ c, boolCond α c a b * M a b = ∑ a, ∑ c, ∑ b, boolCond α c a b * M a b :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ c, ∑ a, ∑ b, boolCond α c a b * M a b := Finset.sum_comm
  have hent2 : entropy (law P fun x => ((x.2.1, x.2.2.1), x.1)) = log W := by
    rw [hlaw, entropy_div w (fun t => by
      rcases hw01 t with h0 | h1
      · rw [h0]
      · rw [h1]
        exact zero_le_one) hW hsumw]
    have hz : ∑ t, negMulLog (w t) = 0 := Finset.sum_eq_zero fun t _ => by
      rcases hw01 t with h0 | h1
      · rw [h0, negMulLog_zero]
      · rw [h1, negMulLog_one]
    rw [hz, zero_div, zero_add]
  have hC : entropy (law P fun x => x.1) ≤ Fintype.card α * log 2 := by
    have h1 := entropy_law_le_log_card hP fun x : (α → Bool) × (α → Bool) × (α → Bool) × K => x.1
    rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, log_pow] at h1
    exact h1
  unfold condEntropy
  rw [hent2]
  linarith

end Lemmata.CommonInfoUDISJ
