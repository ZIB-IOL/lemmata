module

public import Mathlib

@[expose] public section
namespace Lemmata.SpanningTreeXcLowerBound.Cap

open Finset

variable {α : Type*} [DecidableEq α]

/-- Weight of a subset `x` of the ground set `s` under the `q`-biased product measure. -/
noncomputable def bw (q : ℝ) (s x : Finset α) : ℝ :=
  q ^ #x * (1 - q) ^ (#s - #x)

private noncomputable def mean (q : ℝ) (s : Finset α) (f : Finset α → ℝ) : ℝ :=
  ∑ x ∈ s.powerset, bw q s x * f x

private noncomputable def variance (q : ℝ) (s : Finset α) (f : Finset α → ℝ) : ℝ :=
  mean q s (fun x => f x ^ 2) - mean q s f ^ 2

private lemma bw_insert_of_subset (q : ℝ) {a : α} {s x : Finset α}
    (ha : a ∉ s) (hx : x ⊆ s) :
    bw q (insert a s) x = (1 - q) * bw q s x := by
  have hxs : #x ≤ #s := card_le_card hx
  have hc : #s + 1 - #x = (#s - #x) + 1 := by omega
  rw [bw, bw, card_insert_of_notMem ha, hc, pow_succ]
  ring

private lemma bw_insert_insert (q : ℝ) {a : α} {s x : Finset α}
    (ha : a ∉ s) (hx : x ⊆ s) :
    bw q (insert a s) (insert a x) = q * bw q s x := by
  have hax : a ∉ x := fun h => ha (hx h)
  rw [bw, bw, card_insert_of_notMem ha, card_insert_of_notMem hax,
    Nat.add_sub_add_right, pow_succ]
  ring

omit [DecidableEq α] in
private lemma mean_empty (q : ℝ) (f : Finset α → ℝ) : mean q ∅ f = f ∅ := by
  simp [mean, bw]

private lemma mean_insert (q : ℝ) {a : α} {s : Finset α} (ha : a ∉ s)
    (f : Finset α → ℝ) :
    mean q (insert a s) f =
      (1 - q) * mean q s f + q * mean q s (fun x => f (insert a x)) := by
  unfold mean
  rw [sum_powerset_insert ha]
  rw [mul_sum, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro x hx
    rw [bw_insert_of_subset q ha (mem_powerset.mp hx)]
    ring
  · apply sum_congr rfl
    intro x hx
    rw [bw_insert_insert q ha (mem_powerset.mp hx)]
    ring

omit [DecidableEq α] in
private lemma variance_empty (q : ℝ) (f : Finset α → ℝ) : variance q ∅ f = 0 := by
  simp [variance, mean_empty]

private lemma variance_insert (q : ℝ) {a : α} {s : Finset α} (ha : a ∉ s)
    (f : Finset α → ℝ) :
    variance q (insert a s) f =
      (1 - q) * variance q s f + q * variance q s (fun x => f (insert a x)) +
        q * (1 - q) * (mean q s (fun x => f (insert a x)) - mean q s f) ^ 2 := by
  simp only [variance, mean_insert q ha]
  ring

private lemma variance_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : Finset α) (f : Finset α → ℝ) : 0 ≤ variance q s f := by
  induction s using Finset.induction_on generalizing f with
  | empty => rw [variance_empty]
  | @insert a s ha ih =>
    rw [variance_insert q ha]
    have hf0 := ih f
    have hf1 := ih (fun x => f (insert a x))
    have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
    positivity

/-- Weighted Cauchy--Schwarz, with no sign restriction on the two vectors. -/
private lemma weighted_cauchy {ι : Type*} (t : Finset ι) (w u v : ι → ℝ)
    (hw : ∀ i ∈ t, 0 ≤ w i) :
    (∑ i ∈ t, w i * u i * v i) ≤
      Real.sqrt (∑ i ∈ t, w i * u i ^ 2) *
        Real.sqrt (∑ i ∈ t, w i * v i ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt t
    (fun i => Real.sqrt (w i) * u i) (fun i => Real.sqrt (w i) * v i)
  have hleft : (∑ i ∈ t, (Real.sqrt (w i) * u i) * (Real.sqrt (w i) * v i)) =
      ∑ i ∈ t, w i * u i * v i := by
    apply sum_congr rfl
    intro i hi
    calc
      _ = (Real.sqrt (w i)) ^ 2 * u i * v i := by ring
      _ = _ := by rw [Real.sq_sqrt (hw i hi)]
  have hu : (∑ i ∈ t, (Real.sqrt (w i) * u i) ^ 2) =
      ∑ i ∈ t, w i * u i ^ 2 := by
    apply sum_congr rfl
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  have hv : (∑ i ∈ t, (Real.sqrt (w i) * v i) ^ 2) =
      ∑ i ∈ t, w i * v i ^ 2 := by
    apply sum_congr rfl
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rwa [hleft, hu, hv] at h

private lemma cauchy_two (a b c d : ℝ) :
    a * b + c * d ≤ Real.sqrt (a ^ 2 + c ^ 2) * Real.sqrt (b ^ 2 + d ^ 2) := by
  simpa [Fin.sum_univ_two] using
    Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (Fin 2)) ![a, c] ![b, d]

/-- The numerical step in the coordinate induction. -/
private lemma cross_step {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2)
    (F0 F1 G0 G1 u0 u1 v0 v1 : ℝ)
    (h00 : F0 * G0 ≤ (q / (1 - q)) * u0 * v0)
    (h01 : F0 * G1 ≤ (q / (1 - q)) * u0 * v1)
    (h10 : F1 * G0 ≤ (q / (1 - q)) * u1 * v0) :
    ((1 - q) * F0 + q * F1) * ((1 - q) * G0 + q * G1) ≤
      (q / (1 - q)) *
        Real.sqrt ((1 - q) * u0 ^ 2 + q * u1 ^ 2 +
          q * (1 - q) * (F1 - F0) ^ 2) *
        Real.sqrt ((1 - q) * v0 ^ 2 + q * v1 ^ 2 +
          q * (1 - q) * (G1 - G0) ^ 2) := by
  have h1q : 0 < 1 - q := by linarith
  have hc : 0 ≤ 1 - 2 * q := by linarith
  have hr : 0 ≤ q / (1 - q) := div_nonneg hq0 h1q.le
  have hd : 0 ≤ q * (1 - q) := mul_nonneg hq0 h1q.le
  have hu : 0 ≤ (1 - q) * u0 ^ 2 + q * u1 ^ 2 := by positivity
  have hv : 0 ≤ (1 - q) * v0 ^ 2 + q * v1 ^ 2 := by positivity
  have hcs : (1 - 2 * q) * u0 * v0 + q * u0 * v1 + q * u1 * v0 ≤
      Real.sqrt ((1 - q) * u0 ^ 2 + q * u1 ^ 2) *
        Real.sqrt ((1 - q) * v0 ^ 2 + q * v1 ^ 2) := by
    have h := weighted_cauchy (univ : Finset (Fin 3))
      ![1 - 2 * q, q, q] ![u0, u0, u1] ![v0, v1, v0] (by
        intro i _
        fin_cases i <;> simp <;> linarith)
    simp [Fin.sum_univ_three] at h
    convert h using 1
    congr 2 <;> ring
  have hcs2 := cauchy_two
    (Real.sqrt ((1 - q) * u0 ^ 2 + q * u1 ^ 2))
    (Real.sqrt ((1 - q) * v0 ^ 2 + q * v1 ^ 2))
    (Real.sqrt (q * (1 - q)) * (F1 - F0))
    (Real.sqrt (q * (1 - q)) * (G1 - G0))
  rw [Real.sq_sqrt hu, Real.sq_sqrt hv, mul_pow, mul_pow,
    Real.sq_sqrt hd] at hcs2
  have hmix : (1 - 2 * q) * (F0 * G0) + q * (F0 * G1) + q * (F1 * G0) ≤
      (q / (1 - q)) *
        ((1 - 2 * q) * u0 * v0 + q * u0 * v1 + q * u1 * v0) := by
    calc
      _ ≤ (1 - 2 * q) * ((q / (1 - q)) * u0 * v0) +
          q * ((q / (1 - q)) * u0 * v1) + q * ((q / (1 - q)) * u1 * v0) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left h00 hc)
          (mul_le_mul_of_nonneg_left h01 hq0)) (mul_le_mul_of_nonneg_left h10 hq0)
      _ = _ := by ring
  have hcancel : (q / (1 - q)) * (q * (1 - q)) = q ^ 2 := by
    field_simp
  have hmeans : q ^ 2 * (F1 - F0) * (G1 - G0) = (q / (1 - q)) *
      ((Real.sqrt (q * (1 - q)) * (F1 - F0)) *
        (Real.sqrt (q * (1 - q)) * (G1 - G0))) := by
    calc
      _ = ((q / (1 - q)) * (q * (1 - q))) * (F1 - F0) * (G1 - G0) := by
        rw [hcancel]
      _ = (q / (1 - q)) * ((Real.sqrt (q * (1 - q))) ^ 2 *
          (F1 - F0) * (G1 - G0)) := by rw [Real.sq_sqrt hd]; ring
      _ = _ := by ring
  calc
    _ = ((1 - 2 * q) * (F0 * G0) + q * (F0 * G1) + q * (F1 * G0)) +
        q ^ 2 * (F1 - F0) * (G1 - G0) := by ring
    _ ≤ (q / (1 - q)) *
        ((1 - 2 * q) * u0 * v0 + q * u0 * v1 + q * u1 * v0) +
        q ^ 2 * (F1 - F0) * (G1 - G0) := add_le_add hmix le_rfl
    _ = (q / (1 - q)) *
        (((1 - 2 * q) * u0 * v0 + q * u0 * v1 + q * u1 * v0) +
          (Real.sqrt (q * (1 - q)) * (F1 - F0)) *
            (Real.sqrt (q * (1 - q)) * (G1 - G0))) := by rw [hmeans]; ring
    _ ≤ (q / (1 - q)) *
        ((Real.sqrt ((1 - q) * u0 ^ 2 + q * u1 ^ 2) *
          Real.sqrt ((1 - q) * v0 ^ 2 + q * v1 ^ 2)) +
          (Real.sqrt (q * (1 - q)) * (F1 - F0)) *
            (Real.sqrt (q * (1 - q)) * (G1 - G0))) :=
      mul_le_mul_of_nonneg_left (add_le_add hcs le_rfl) hr
    _ ≤ (q / (1 - q)) *
        (Real.sqrt ((1 - q) * u0 ^ 2 + q * u1 ^ 2 +
          q * (1 - q) * (F1 - F0) ^ 2) *
        Real.sqrt ((1 - q) * v0 ^ 2 + q * v1 ^ 2 +
          q * (1 - q) * (G1 - G0) ^ 2)) := mul_le_mul_of_nonneg_left hcs2 hr
    _ = _ := by ring

/-- Specializing the coupling inequality to functions which annihilate on disjoint
pairs lets us carry out the induction without introducing the coupling itself.
The three slice pairs `00`, `01`, and `10` retain this annihilation property. -/
private lemma disjoint_mean_bound {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2)
    (s : Finset α) (f g : Finset α → ℝ)
    (hfg : ∀ x ⊆ s, ∀ y ⊆ s, Disjoint x y → f x * g y = 0) :
    mean q s f * mean q s g ≤
      (q / (1 - q)) * Real.sqrt (variance q s f) * Real.sqrt (variance q s g) := by
  have hq1 : q ≤ 1 := by linarith
  induction s using Finset.induction_on generalizing f g with
  | empty =>
    simp only [mean_empty, variance_empty, Real.sqrt_zero, mul_zero]
    exact le_of_eq (hfg ∅ (empty_subset _) ∅ (empty_subset _) (by simp))
  | @insert a s ha ih =>
    have h00 := ih f g (by
      intro x hx y hy hxy
      exact hfg x (hx.trans (subset_insert a s)) y (hy.trans (subset_insert a s)) hxy)
    have h01 := ih f (fun x => g (insert a x)) (by
      intro x hx y hy hxy
      apply hfg x (hx.trans (subset_insert a s)) (insert a y) (insert_subset_insert a hy)
      exact disjoint_insert_right.mpr ⟨fun h => ha (hx h), hxy⟩)
    have h10 := ih (fun x => f (insert a x)) g (by
      intro x hx y hy hxy
      apply hfg (insert a x) (insert_subset_insert a hx) y (hy.trans (subset_insert a s))
      exact disjoint_insert_left.mpr ⟨fun h => ha (hy h), hxy⟩)
    have h := cross_step hq0 hq
      (mean q s f) (mean q s (fun x => f (insert a x)))
      (mean q s g) (mean q s (fun x => g (insert a x)))
      (Real.sqrt (variance q s f)) (Real.sqrt (variance q s (fun x => f (insert a x))))
      (Real.sqrt (variance q s g)) (Real.sqrt (variance q s (fun x => g (insert a x))))
      h00 h01 h10
    have hsqrt (k : Finset α → ℝ) :
        Real.sqrt (variance q s k) ^ 2 = variance q s k :=
      Real.sq_sqrt (variance_nonneg hq0 hq1 s k)
    simpa only [hsqrt, mean_insert q ha, variance_insert q ha] using h

private lemma mean_indicator (q : ℝ) (s : Finset α) (P : Finset (Finset α))
    (hP : P ⊆ s.powerset) :
    mean q s (fun x => if x ∈ P then 1 else 0) = ∑ x ∈ P, bw q s x := by
  unfold mean
  calc
    _ = ∑ x ∈ P, bw q s x * (if x ∈ P then 1 else 0) := by
      symm
      apply sum_subset hP
      intro x _ hxP
      simp only [ite_eq_right hxP, mul_zero]
    _ = _ := by
      apply sum_congr rfl
      intro x hx
      simp only [ite_eq_left hx, mul_one]

/-- Biased cross-intersecting inequality. -/
theorem cross_biased {q : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 2) (s : Finset α)
    (P Q : Finset (Finset α)) (hP : P ⊆ s.powerset) (hQ : Q ⊆ s.powerset)
    (cross : ∀ x ∈ P, ∀ y ∈ Q, ¬ Disjoint x y) :
    (∑ x ∈ P, bw q s x) * (∑ y ∈ Q, bw q s y) ≤ (q / (1 - q)) ^ 2 := by
  let f : Finset α → ℝ := fun x => if x ∈ P then 1 else 0
  let g : Finset α → ℝ := fun x => if x ∈ Q then 1 else 0
  have hPmean : mean q s f = ∑ x ∈ P, bw q s x := mean_indicator q s P hP
  have hQmean : mean q s g = ∑ x ∈ Q, bw q s x := mean_indicator q s Q hQ
  rw [← hPmean, ← hQmean]
  have hf2 : (fun x => f x ^ 2) = f := by
    funext x
    by_cases hx : x ∈ P <;> simp [f, hx]
  have hg2 : (fun x => g x ^ 2) = g := by
    funext x
    by_cases hx : x ∈ Q <;> simp [g, hx]
  have hvf : variance q s f = mean q s f - mean q s f ^ 2 := by rw [variance, hf2]
  have hvg : variance q s g = mean q s g - mean q s g ^ 2 := by rw [variance, hg2]
  have hq1 : q ≤ 1 := by linarith
  have hvf0 := variance_nonneg hq0.le hq1 s f
  have hvg0 := variance_nonneg hq0.le hq1 s g
  have hmf0 : 0 ≤ mean q s f := by
    nlinarith only [hvf0, hvf, sq_nonneg (mean q s f)]
  have hmg0 : 0 ≤ mean q s g := by
    nlinarith only [hvg0, hvg, sq_nonneg (mean q s g)]
  have hvf_le : variance q s f ≤ mean q s f := by
    nlinarith only [hvf, sq_nonneg (mean q s f)]
  have hvg_le : variance q s g ≤ mean q s g := by
    nlinarith only [hvg, sq_nonneg (mean q s g)]
  have hmain := disjoint_mean_bound hq0.le hq s f g (by
    intro x _ y _ hxy
    by_cases hx : x ∈ P
    · have hy : y ∉ Q := fun hy => cross x hx y hy hxy
      simp [g, hy]
    · simp [f, hx])
  have hprod0 : 0 ≤ mean q s f * mean q s g := mul_nonneg hmf0 hmg0
  have hsq : (mean q s f * mean q s g) ^ 2 ≤
      (q / (1 - q)) ^ 2 * variance q s f * variance q s g := by
    have h := pow_le_pow_left₀ hprod0 hmain 2
    simpa only [mul_pow, Real.sq_sqrt hvf0, Real.sq_sqrt hvg0] using h
  have hvprod : variance q s f * variance q s g ≤ mean q s f * mean q s g :=
    mul_le_mul hvf_le hvg_le hvg0 hmf0
  have hsq' : (mean q s f * mean q s g) ^ 2 ≤
      (q / (1 - q)) ^ 2 * (mean q s f * mean q s g) := by
    calc
      _ ≤ (q / (1 - q)) ^ 2 * variance q s f * variance q s g := hsq
      _ = (q / (1 - q)) ^ 2 * (variance q s f * variance q s g) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hvprod (sq_nonneg _)
  by_cases hz : mean q s f * mean q s g = 0
  · rw [hz]
    exact sq_nonneg _
  · have hp : 0 < mean q s f * mean q s g := lt_of_le_of_ne' hprod0 hz
    apply (mul_le_mul_iff_left₀ hp).mp
    simpa only [pow_two] using hsq'

end Lemmata.SpanningTreeXcLowerBound.Cap

#print axioms Lemmata.SpanningTreeXcLowerBound.Cap.cross_biased
