module
public import Lemmata.SpanningTreeXcLowerBound.Sharp.Spectral
@[expose] public section
namespace Lemmata.SpanningTreeXcLowerBound.Sharp
open scoped Classical
noncomputable section
namespace TwoLevelAux
open Finset
variable {V : Type} [Fintype V]

lemma bit_inner (p : ℝ) (i j : V) :
    avg p (fun s => bit p i s * bit p j s) = if i = j then variance p else 0 := by
  simpa only [basis_singleton, Finset.card_singleton, pow_one, Finset.singleton_inj]
    using basis_orthogonal p ({i} : Finset V) {j}

lemma linear_cross (p : ℝ) (c : V → ℝ) (f : Finset V → ℝ) :
    avg p (fun s => f s * linear p c s) =
      ∑ i, c i * avg p (fun s => f s * bit p i s) := by
  simp only [linear, Finset.mul_sum, avg_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (fun s => f s * (c i * bit p i s)) =
    (fun s => c i * (f s * bit p i s)) by funext s; ring, avg_mul]

lemma linear_sq (p : ℝ) (c : V → ℝ) :
    avg p (fun s => (linear p c s)^2) = ∑ i, (c i)^2 * variance p := by
  have he (s : Finset V) : (linear p c s)^2 =
      ∑ i, ∑ j, (c i * c j) * (bit p i s * bit p j s) := by
    unfold linear
    rw [pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he, avg_sum, avg_mul, bit_inner]
  simp [mul_ite, pow_two]

def diagonal (p : ℝ) (c : V → ℝ) (s : Finset V) : ℝ := ∑ i, (c i)^2 * (bit p i s)^2

def quadratic (p : ℝ) (c : V → ℝ) (s : Finset V) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else (c i*c j) * (bit p i s * bit p j s)

lemma linear_square_split (p : ℝ) (c : V → ℝ) (s : Finset V) :
    (linear p c s)^2 = diagonal p c s + quadratic p c s := by
  unfold linear diagonal quadratic
  rw [pow_two, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he (j : V) : c i * bit p i s * (c j * bit p j s) =
      (if i = j then (c i)^2 * (bit p i s)^2 else 0) +
      (if i = j then 0 else (c i*c j) * (bit p i s * bit p j s)) := by
    by_cases hij : i = j
    · subst j; simp; ring
    · simp only [hij, ite_false, zero_add]; ring
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp

omit [Fintype V] in
lemma pair_eq (i j k l : V) : ({i,j} : Finset V) = {k,l} ↔
    (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
  rw [← Finset.coe_inj, Finset.coe_pair, Finset.coe_pair]
  exact Set.pair_eq_pair_iff

lemma pair_inner (p : ℝ) {i j k l : V} (hij : i ≠ j) (hkl : k ≠ l) :
    avg p (fun s => (bit p i s * bit p j s) * (bit p k s * bit p l s)) =
      (if k=i then (if l=j then (variance p)^2 else 0) else 0) +
      (if k=j then (if l=i then (variance p)^2 else 0) else 0) := by
  have h := basis_orthogonal p ({i,j} : Finset V) {k,l}
  simp [basis, hij, hkl] at h
  rw [h]
  simp only [pair_eq]
  split_ifs <;> simp_all
  aesop

lemma pair_quadratic (p : ℝ) (c : V → ℝ) {i j : V} (hij : i ≠ j) :
    avg p (fun s => (bit p i s * bit p j s) * quadratic p c s) =
      2 * c i * c j * (variance p)^2 := by
  have he (k l : V) :
      avg p (fun s => (bit p i s * bit p j s) *
        (if k=l then 0 else (c k*c l) * (bit p k s * bit p l s))) =
      (if k=i then (if l=j then (c k*c l) * (variance p)^2 else 0) else 0) +
      (if k=j then (if l=i then (c k*c l) * (variance p)^2 else 0) else 0) := by
    by_cases hkl : k = l
    · subst l
      simp only [ite_true, mul_zero, avg_const]
      by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all
    · simp only [hkl, ite_false]
      rw [show (fun s => (bit p i s * bit p j s) * ((c k*c l) * (bit p k s * bit p l s))) =
        (fun s => (c k*c l) * ((bit p i s * bit p j s) * (bit p k s * bit p l s)))
        by funext s; ring, avg_mul, pair_inner p hij hkl]
      simp only [mul_add, mul_ite, mul_zero]
  simp only [quadratic, Finset.mul_sum, avg_sum, he, Finset.sum_add_distrib]
  simp
  ring

lemma quadratic_sq_bound (p : ℝ) (c : V → ℝ) :
    avg p (fun s => (quadratic p c s)^2) ≤
      2 * (avg p (fun s => (linear p c s)^2))^2 := by
  have he (s : Finset V) : (quadratic p c s)^2 =
      ∑ i, ∑ j, if i=j then 0 else
        (c i*c j) * ((bit p i s * bit p j s) * quadratic p c s) := by
    conv_lhs => rw [pow_two]; arg 1; unfold quadratic
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> ring
  have ht (i j : V) :
      avg p (fun s => if i=j then 0 else
        (c i*c j) * ((bit p i s * bit p j s) * quadratic p c s)) =
      if i=j then 0 else 2 * (c i)^2 * (c j)^2 * (variance p)^2 := by
    by_cases hij : i = j
    · simp [hij, avg_const]
    · simp only [hij, ite_false, avg_mul, pair_quadratic p c hij]
      ring
  simp_rw [he, avg_sum, ht]
  calc
    _ ≤ ∑ i, ∑ j, 2 * (c i)^2 * (c j)^2 * (variance p)^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      split_ifs
      · positivity
      · rfl
    _ = 2 * (avg p (fun s => (linear p c s)^2))^2 := by
      rw [linear_sq]
      conv_rhs => rw [pow_two, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

omit [Fintype V] in
lemma bit_sq (p : ℝ) (i : V) (s : Finset V) :
    (bit p i s)^2 = (1-2*p) * bit p i s + variance p := by
  by_cases hi : i ∈ s <;> simp only [bit, hi, ite_true, ite_false, variance] <;> ring

lemma restricted_diagonal {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (F : Finset V → Prop) (hF : ∀ ⦃s t⦄, s ⊆ t → F s → F t)
    (c : V → ℝ) (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1/16) :
    avg p (fun s => (if F s then 1 else 0) * diagonal p c s) ≤
      (1/16) * avg p (fun s => (if F s then 1 else 0) * linear p c s) +
      avg p (fun s => (linear p c s)^2) * avg p (fun s => if F s then 1 else 0) := by
  let f (s : Finset V) : ℝ := if F s then 1 else 0
  have ht (i : V) : avg p (fun s => f s * ((c i)^2 * (bit p i s)^2)) =
      ((c i)^2 * (1-2*p)) * avg p (fun s => f s * bit p i s) +
      ((c i)^2 * variance p) * avg p f := by
    simp_rw [bit_sq]
    rw [show (fun s => f s * ((c i)^2 * ((1-2*p)*bit p i s + variance p))) =
      (fun s => ((c i)^2 * (1-2*p)) * (f s * bit p i s) +
        ((c i)^2 * variance p) * f s) by funext s; ring, avg_add, avg_mul, avg_mul]
  change avg p (fun s => f s * diagonal p c s) ≤ _
  simp only [diagonal, Finset.mul_sum, avg_sum, ht]
  rw [linear_cross, linear_sq, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply add_le_add _ (le_refl _)
  have hb : 0 ≤ avg p (fun s => f s * bit p i s) := indicator_bit_nonneg hp hp1 F hF i
  have hc : (c i)^2 * (1-2*p) ≤ (1/16) * c i := by
    have hh := mul_le_mul_of_nonneg_left (hc1 i) (hc0 i)
    have hh' := mul_nonneg hp (sq_nonneg (c i))
    nlinarith
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hc hb

end TwoLevelAux
end
end Lemmata.SpanningTreeXcLowerBound.Sharp
