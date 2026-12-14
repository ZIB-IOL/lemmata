module
public import Lemmata.SpanningTreeXcLowerBound.Sharp.Noise
@[expose] public section
namespace Lemmata.SpanningTreeXcLowerBound.Sharp
open scoped Classical
noncomputable section
namespace TwoLevelAux
open Finset
variable {V : Type} [Fintype V]

lemma energy_identity (b a v w : ℝ) (hw : w ≠ 0) (k : ℕ) :
    (b * a^k)^2 * v^k = (b^2 / w^k) * (a^2 * v * w)^k := by
  rw [mul_pow, mul_pow, mul_pow]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm k 2]
  field_simp

lemma filtered_spectral_bound {p z a : ℝ} (hz : 0 < z) (hz1 : z < 1)
    (hq0 : 0 ≤ a^2 * variance p * variance z)
    (hq1 : a^2 * variance p * variance z ≤ 1)
    (f : Finset V → ℝ) (hf : avg z (fun s => (f s)^2) ≤ 1)
    (P : Finset V → Prop) [DecidablePred P] (d : ℕ) (hP : ∀ A, P A → d ≤ A.card) :
    avg p (fun s => (∑ A, (if P A then coeff z f A * a^A.card else 0) * basis p A s)^2) ≤
      (a^2 * variance p * variance z)^d := by
  have hv : 0 < variance z := mul_pos hz (sub_pos.mpr hz1)
  have hb := (bessel hz hz1 f).trans hf
  change (∑ A, (coeff z f A)^2 / (variance z)^A.card) ≤ 1 at hb
  rw [expansion_sq]
  calc
    _ ≤ ∑ A : Finset V, (a^2 * variance p * variance z)^d *
        ((coeff z f A)^2 / (variance z)^A.card) := by
      apply Finset.sum_le_sum
      intro A _
      have he : 0 ≤ (coeff z f A)^2 / (variance z)^A.card :=
        div_nonneg (sq_nonneg _) (pow_nonneg hv.le _)
      by_cases ha : P A
      · simp only [ha, ite_true]
        rw [energy_identity _ _ _ _ hv.ne' A.card, mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0 hq1 (hP A ha)) he
      · simp only [ha, ite_false, zero_pow (by decide : 2 ≠ 0), zero_mul]
        exact mul_nonneg (pow_nonneg hq0 _) he
    _ = (a^2 * variance p * variance z)^d *
        (∑ A : Finset V, (coeff z f A)^2 / (variance z)^A.card) := by rw [Finset.mul_sum]
    _ ≤ (a^2 * variance p * variance z)^d := by
      simpa using mul_le_mul_of_nonneg_left hb (pow_nonneg hq0 d)

lemma noise_scale {p z : ℝ} (hp : 0 < p) (hpz : p ≤ z) (hz : z < 1) :
    0 ≤ (1/(z*(1-p)))^2 * variance p * variance z ∧
    (1/(z*(1-p)))^2 * variance p * variance z ≤ p/z ∧ p/z ≤ 1 := by
  have hz0 : 0 < z := lt_of_lt_of_le hp hpz
  have hp1 : p < 1 := lt_of_le_of_lt hpz hz
  have he : (1/(z*(1-p)))^2 * variance p * variance z = (p/z) * ((1-z)/(1-p)) := by
    unfold variance
    field_simp
  rw [he]
  have hr0 : 0 ≤ p/z := div_nonneg hp.le hz0.le
  have hfrac : (1-z)/(1-p) ≤ 1 := (div_le_one (sub_pos.mpr hp1)).mpr (by linarith)
  exact ⟨mul_nonneg hr0 (div_nonneg (by linarith) (by linarith)),
    by simpa using mul_le_mul_of_nonneg_left hfrac hr0,
    (div_le_one hz0).mpr hpz⟩

lemma remainder_sq_bound {p z : ℝ} (hp : 0 < p) (hpz : p ≤ z) (hz : z < 1)
    (f : Finset V → ℝ) (hf : avg z (fun s => (f s)^2) ≤ 1) :
    avg p (fun s => (remainder p z f s)^2) ≤ (p/z)^2 := by
  obtain ⟨hq0, hqr, hr1⟩ := noise_scale hp hpz hz
  have hz0 : 0 < z := lt_of_lt_of_le hp hpz
  have hs := filtered_spectral_bound hz0 hz hq0 (hqr.trans hr1) f hf
    (fun A => 2 ≤ A.card) 2 (fun _ h => h)
  simpa only [remainder] using hs.trans (pow_le_pow_left₀ hq0 hqr 2)

lemma linear_spectral_bound {p z : ℝ} (hp : 0 < p) (hpz : p ≤ z) (hz : z < 1)
    (f : Finset V → ℝ) (hf : avg z (fun s => (f s)^2) ≤ 1) :
    avg p (fun s => (linear p (fun i => coeff z f {i} / (z*(1-p))) s)^2) ≤ p/z := by
  obtain ⟨hq0, hqr, hr1⟩ := noise_scale hp hpz hz
  have hz0 : 0 < z := lt_of_lt_of_le hp hpz
  have hs := filtered_spectral_bound hz0 hz hq0 (hqr.trans hr1) f hf
    (fun A => A.card = 1) 1 (fun _ h => h.ge)
  have he (s : Finset V) :
      (∑ A : Finset V, (if A.card = 1 then coeff z f A * (1/(z*(1-p)))^A.card else 0) * basis p A s) =
      linear p (fun i => coeff z f {i} / (z*(1-p))) s := by
    simp only [ite_mul, zero_mul]
    rw [sum_singletons]
    simp [linear, basis_singleton, div_eq_mul_inv]
  simp only [he, pow_one] at hs
  exact hs.trans hqr

lemma linear_coeff_bounds {p z : ℝ} (hp : 0 < p) (hpz : p ≤ z) (hz : z < 1)
    (F : Finset V → Prop) (hF : ∀ ⦃s t⦄, s ⊆ t → F s → F t)
    (h1 : ∀ i : V, avg z (fun s => if F (insert i s) then 1 else 0) ≤ 1/16) (i : V) :
    0 ≤ coeff z (fun s => if F s then 1 else 0) {i} / (z*(1-p)) ∧
    coeff z (fun s => if F s then 1 else 0) {i} / (z*(1-p)) ≤ 1/16 := by
  have hz0 : 0 < z := lt_of_lt_of_le hp hpz
  have hp1 : p < 1 := lt_of_le_of_lt hpz hz
  have hd : 0 < z*(1-p) := mul_pos hz0 (sub_pos.mpr hp1)
  simp only [coeff, basis_singleton]
  constructor
  · exact div_nonneg (indicator_bit_nonneg hz0.le hz.le F hF i) hd.le
  · apply (div_le_iff₀ hd).mpr
    have hu := indicator_bit_upper hz0.le hz.le F i
    have hv : 0 ≤ variance z := mul_nonneg hz0.le (sub_nonneg.mpr hz.le)
    have hh := mul_le_mul_of_nonneg_left (h1 i) hv
    dsimp [variance] at hu hh
    nlinarith

end TwoLevelAux
end
end Lemmata.SpanningTreeXcLowerBound.Sharp
