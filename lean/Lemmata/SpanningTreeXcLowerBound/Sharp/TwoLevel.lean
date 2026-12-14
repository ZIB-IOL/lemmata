module
public import Lemmata.SpanningTreeXcLowerBound.Sharp.Moments
@[expose] public section
namespace Lemmata.SpanningTreeXcLowerBound.Sharp
open scoped Classical
noncomputable section
namespace TwoLevelAux
open Finset
variable {V : Type} [Fintype V]

omit [Fintype V] in
lemma indicator_sq (F : Finset V → Prop) (s : Finset V) :
    (if F s then (1 : ℝ) else 0)^2 = if F s then 1 else 0 := by
  split_ifs <;> norm_num

lemma indicator_norm_le_one {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (F : Finset V → Prop) :
    avg p (fun s => (if F s then (1 : ℝ) else 0)^2) ≤ 1 := by
  calc
    _ ≤ avg p (fun _ : Finset V => 1) := by
      apply avg_mono hp hp1
      intro s
      split_ifs <;> norm_num
    _ = 1 := avg_const p 1

lemma indicator_restricted_cauchy {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (F : Finset V → Prop) (g : Finset V → ℝ) :
    (avg p (fun s => (if F s then 1 else 0) * g s))^2 ≤
      avg p (fun s => if F s then 1 else 0) *
        avg p (fun s => (if F s then 1 else 0) * (g s)^2) := by
  have h := avg_cauchy hp hp1 (fun s => if F s then 1 else 0)
    (fun s => (if F s then 1 else 0) * g s)
  have hsq (s : Finset V) : ((if F s then (1 : ℝ) else 0) * g s)^2 =
      (if F s then 1 else 0) * (g s)^2 := by split_ifs <;> simp
  have hmul (s : Finset V) : (if F s then (1 : ℝ) else 0) * ((if F s then 1 else 0) * g s) =
      (if F s then 1 else 0) * g s := by split_ifs <;> simp
  simpa only [indicator_sq, hsq, hmul] using h

lemma numerical_two_level {m r t x u : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hr0 : 0 ≤ r) (ht0 : 0 ≤ t) (ht : t^2 = m)
    (hme : m ≤ m/32 + x + r*t) (hcs : x^2 ≤ m*u)
    (hu : u ≤ x/16 + r*m + 2*r*t) : m ≤ 1000000 * r^2 := by
  by_contra hnot
  have hlarge : 1000000*r^2 < m := lt_of_not_ge hnot
  have hmpos : 0 < m := lt_of_le_of_lt (by positivity) hlarge
  have htpos : 0 < t := by nlinarith
  have ht1 : t ≤ 1 := by nlinarith
  have hrt : 1000*r < t := by
    apply (sq_lt_sq₀ (by positivity : 0 ≤ 1000*r) ht0).mp
    nlinarith
  have hrsmall : r ≤ 1/1000 := by linarith
  have hrtm : r*t ≤ m/1000 := by
    have hh := mul_le_mul_of_nonneg_right hrt.le ht0
    nlinarith
  have hxm : m/2 ≤ x := by linarith
  have hrm : r*m ≤ m/1000 := by
    have hh := mul_le_mul_of_nonneg_right hrsmall hm0
    nlinarith
  have hu' : u ≤ x/16 + m/100 := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hxprod := mul_nonneg (sub_nonneg.mpr hxm) hx0
  have hxu : x/2 ≤ u := by
    by_contra hn
    have hh := mul_pos hmpos (sub_pos.mpr (lt_of_not_ge hn))
    nlinarith
  linarith

lemma family_noise_identity {p z : ℝ} (hz : z ≠ 0) (hp : p ≠ 1)
    (F : Finset V → Prop) (hF : ∀ ⦃s t⦄, s ⊆ t → F s → F t) :
    avg p (fun s => if F s then 1 else 0) =
      avg z (fun s => if F s then 1 else 0) * avg p (fun s => if F s then 1 else 0) +
      avg p (fun s => (if F s then 1 else 0) *
        linear p (fun i => coeff z (fun t => if F t then 1 else 0) {i} / (z*(1-p))) s) +
      avg p (fun s => (if F s then 1 else 0) * remainder p z (fun t => if F t then 1 else 0) s) := by
  let f (s : Finset V) : ℝ := if F s then 1 else 0
  have he (s : Finset V) : f s = f s * noise p z f s := by
    by_cases hs : F s
    · simpa [f, hs] using (noise_on_family hz hp F hF hs).symm
    · simp [f, hs]
  change avg p f = _
  conv_lhs => arg 2; ext s; rw [he s, noise_split]
  simp only [mul_add, avg_add]
  rw [show (fun s => f s * avg z f) = (fun s => avg z f * f s) by funext s; ring, avg_mul]

lemma two_level_avg (F : Finset V → Prop)
    (hF : ∀ ⦃s t⦄, s ⊆ t → F s → F t) {p z : ℝ}
    (hp : 0 < p) (hpz : p ≤ z/2) (hz : z ≤ 1/2)
    (h0 : avg z (fun s => if F s then 1 else 0) ≤ 1/32)
    (h1 : ∀ i : V, avg z (fun s => if F (insert i s) then 1 else 0) ≤ 1/16) :
    avg p (fun s => if F s then 1 else 0) ≤ 1000000 * (p/z)^2 := by
  have hz0 : 0 < z := by linarith
  have hz1 : z < 1 := by linarith
  have hp1 : p < 1 := by linarith
  have hpz' : p ≤ z := by linarith
  let f (s : Finset V) : ℝ := if F s then 1 else 0
  let c (i : V) : ℝ := coeff z f {i} / (z*(1-p))
  let m : ℝ := avg p f
  let r : ℝ := p/z
  let t : ℝ := Real.sqrt m
  let x : ℝ := avg p (fun s => f s * linear p c s)
  let u : ℝ := avg p (fun s => f s * (linear p c s)^2)
  let v : ℝ := avg p (fun s => (linear p c s)^2)
  let e : ℝ := avg p (fun s => f s * remainder p z f s)
  let y : ℝ := avg p (fun s => f s * quadratic p c s)
  have hm0 : 0 ≤ m := avg_nonneg hp.le hp1.le (by intro s; dsimp [f]; split_ifs <;> norm_num)
  have hm1 : m ≤ 1 := by
    simpa only [indicator_sq] using indicator_norm_le_one hp.le hp1.le F
  have ht0 : 0 ≤ t := Real.sqrt_nonneg m
  have ht : t^2 = m := Real.sq_sqrt hm0
  have hr0 : 0 ≤ r := div_nonneg hp.le hz0.le
  have hf : avg z (fun s => (f s)^2) ≤ 1 := indicator_norm_le_one hz0.le hz1.le F
  have hc (i : V) : 0 ≤ c i ∧ c i ≤ 1/16 := linear_coeff_bounds hp hpz' hz1 F hF h1 i
  have hv0 : 0 ≤ v := avg_nonneg hp.le hp1.le (fun s => sq_nonneg _)
  have hv : v ≤ r := linear_spectral_bound hp hpz' hz1 f hf
  have hR : avg p (fun s => (remainder p z f s)^2) ≤ r^2 := remainder_sq_bound hp hpz' hz1 f hf
  have hQ : avg p (fun s => (quadratic p c s)^2) ≤ 2*r^2 := by
    have hh := quadratic_sq_bound p c
    have hv2 : v^2 ≤ r^2 := pow_le_pow_left₀ hv0 hv 2
    change _ ≤ 2*v^2 at hh
    linarith
  have he : e ≤ r*t := by
    have hh := avg_cauchy hp.le hp1.le f (remainder p z f)
    have hfsq : avg p (fun s => (f s)^2) = m := by simp only [f, indicator_sq]; rfl
    rw [hfsq] at hh
    have hh' := mul_le_mul_of_nonneg_left hR hm0
    apply le_of_sq_le_sq _ (mul_nonneg hr0 ht0)
    change e^2 ≤ _ at hh
    calc
      e^2 ≤ m*r^2 := hh.trans hh'
      _ = (r*t)^2 := by rw [mul_pow, ht]; ring
  have hy : y ≤ 2*r*t := by
    have hh := avg_cauchy hp.le hp1.le f (quadratic p c)
    have hfsq : avg p (fun s => (f s)^2) = m := by simp only [f, indicator_sq]; rfl
    rw [hfsq] at hh
    have hh' := mul_le_mul_of_nonneg_left hQ hm0
    apply le_of_sq_le_sq _ (by positivity)
    change y^2 ≤ _ at hh
    calc
      y^2 ≤ m*(2*r^2) := hh.trans hh'
      _ ≤ (2*r*t)^2 := by rw [mul_pow, ht]; nlinarith [mul_nonneg hm0 (sq_nonneg r)]
  have hme : m ≤ m/32 + x + r*t := by
    have hid := family_noise_identity hz0.ne' (ne_of_lt hp1) F hF
    change m = avg z f * m + x + e at hid
    have hh := mul_le_mul_of_nonneg_right h0 hm0
    change avg z f * m ≤ _ at hh
    linarith
  have hcs : x^2 ≤ m*u := indicator_restricted_cauchy hp.le hp1.le F (linear p c)
  have hu : u ≤ x/16 + r*m + 2*r*t := by
    have hd := restricted_diagonal hp.le hp1.le F hF c (fun i => (hc i).1) (fun i => (hc i).2)
    have hu_eq : u = avg p (fun s => f s * diagonal p c s) + y := by
      dsimp [u, y]
      simp_rw [linear_square_split, mul_add, avg_add]
    change avg p (fun s => f s * diagonal p c s) ≤ (1/16)*x + v*m at hd
    have hvm := mul_le_mul_of_nonneg_right hv hm0
    linarith
  exact numerical_two_level hm0 hm1 hr0 ht0 ht hme hcs hu

end TwoLevelAux

/-- A quadratic small-density bound for an increasing family whose measure and all
one-coordinate forced measures are small at the reference density. -/
theorem two_level {V : Type} [Fintype V] [DecidableEq V]
    (F : Finset V → Prop) (hF : ∀ ⦃s t⦄, s ⊆ t → F s → F t) {p z : ℝ}
    (hp : 0 < p) (hpz : p ≤ z / 2) (hz : z ≤ 1 / 2)
    (h0 : (∑ s, if F s then Cap.bias z s else 0) ≤ 1/32)
    (h1 : ∀ i : V, (∑ s, if F (insert i s) then Cap.bias z s else 0) ≤ 1/16) :
    (∑ s, if F s then Cap.bias p s else 0) ≤ 1000000 * (p/z)^2 := by
  have h0' : TwoLevelAux.avg z (fun s => if F s then 1 else 0) ≤ 1/32 := by
    simpa only [TwoLevelAux.avg, mul_ite, mul_one, mul_zero] using h0
  have h1' : ∀ i : V, TwoLevelAux.avg z (fun s => if F (insert i s) then 1 else 0) ≤ 1/16 := by
    intro i
    simpa only [TwoLevelAux.avg, mul_ite, mul_one, mul_zero] using h1 i
  have hh := TwoLevelAux.two_level_avg F hF hp hpz hz h0'
  have hh' : TwoLevelAux.avg p (fun s => if F s then 1 else 0) ≤ 1000000 * (p/z)^2 := by
    apply hh
    intro i
    convert h1' i using 1
    congr 1
    funext s
    congr 2
    ext j
    simp
  simpa only [TwoLevelAux.avg, mul_ite, mul_one, mul_zero] using hh'

end
end Lemmata.SpanningTreeXcLowerBound.Sharp
