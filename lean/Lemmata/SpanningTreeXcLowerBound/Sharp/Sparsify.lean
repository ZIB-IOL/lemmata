module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Fractional
public import Lemmata.SpanningTreeXcLowerBound.Sharp.Parameters
public import Lemmata.SpanningTreeXcLowerBound.Cap.Bias

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound.Sharp

open scoped Classical
noncomputable section

/-- The exponential moment of independent samples, written as a finite sum. -/
private lemma sample_moment {K : Type} [Fintype K] (w g : K → ℝ)
    (a t : ℝ) (r : ℕ) :
    (∑ f : Fin r → K, (∏ j, w (f j)) *
      Real.exp (a * (t - ∑ j, g (f j)))) =
      Real.exp (a * t) * (∑ k, w k * Real.exp (-a * g k)) ^ r := by
  have heq (f : Fin r → K) :
      (∏ j, w (f j)) * Real.exp (a * (t - ∑ j, g (f j))) =
      Real.exp (a * t) * ∏ j, w (f j) * Real.exp (-a * g (f j)) := by
    rw [show a * (t - ∑ j, g (f j)) = a * t + ∑ j, -a * g (f j) by
      rw [← Finset.mul_sum]; ring, Real.exp_add, Real.exp_sum,
      Finset.prod_mul_distrib]
    ring
  simp_rw [heq]
  rw [← Finset.mul_sum, ← Fintype.prod_sum
    (fun (_ : Fin r) (k : K) ↦ w k * Real.exp (-a * g k))]
  simp

/-- A finite exponential-potential version of the sampling and union-bound argument. -/
private lemma sample_exists {K X : Type} [Fintype K]
    (w : K → ℝ) (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1)
    (g : X → K → ℝ) (E : Finset X) (a b t : ℝ) (r : ℕ)
    (ha : 0 ≤ a)
    (hmoment : ∀ x ∈ E, (∑ k, w k * Real.exp (-a * g x k)) ≤ Real.exp (-b))
    (htotal : (E.card : ℝ) * Real.exp (a * t - (r : ℝ) * b) < 1) :
    ∃ f : Fin r → K, ∀ x ∈ E, t ≤ ∑ j, g x (f j) := by
  let W : (Fin r → K) → ℝ := fun f ↦ ∏ j, w (f j)
  have hW (f : Fin r → K) : 0 ≤ W f := Finset.prod_nonneg fun j _ ↦ hw (f j)
  have hWsum : ∑ f, W f = 1 := by
    dsimp [W]
    rw [← Fintype.prod_sum]
    simp [hsum]
  have hbound (x : X) (hx : x ∈ E) :
      (∑ f : Fin r → K, W f * Real.exp (a * (t - ∑ j, g x (f j)))) ≤
        Real.exp (a * t - (r : ℝ) * b) := by
    rw [show (∑ f : Fin r → K, W f * Real.exp (a * (t - ∑ j, g x (f j)))) =
      Real.exp (a * t) * (∑ k, w k * Real.exp (-a * g x k)) ^ r from
        sample_moment w (g x) a t r]
    calc
      _ ≤ Real.exp (a * t) * Real.exp (-b) ^ r :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k)
            (Real.exp_pos _).le) (hmoment x hx) r) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  by_contra! hbad
  have hlarge (f : Fin r → K) : 1 ≤ ∑ x ∈ E, Real.exp (a * (t - ∑ j, g x (f j))) := by
    obtain ⟨x, hx, hxt⟩ := hbad f
    exact (Real.one_le_exp_iff.mpr (mul_nonneg ha (sub_nonneg.mpr hxt.le))).trans
      (Finset.single_le_sum (f := fun y ↦ Real.exp (a * (t - ∑ j, g y (f j))))
        (fun _ _ ↦ (Real.exp_pos _).le) hx)
  have hone : 1 ≤ ∑ f : Fin r → K, W f *
      ∑ x ∈ E, Real.exp (a * (t - ∑ j, g x (f j))) := by
    rw [← hWsum]
    exact Finset.sum_le_sum fun f _ ↦ le_mul_of_one_le_right (hW f) (hlarge f)
  have hupper : (∑ f : Fin r → K, W f *
      ∑ x ∈ E, Real.exp (a * (t - ∑ j, g x (f j)))) ≤
      (E.card : ℝ) * Real.exp (a * t - (r : ℝ) * b) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _x ∈ E, Real.exp (a * t - (r : ℝ) * b) :=
        Finset.sum_le_sum hbound
      _ = _ := by simp
  exact (not_le_of_gt htotal) (hone.trans hupper)

/-- The elementary bound `exp (-1/L) ≤ L/(L+1)` suffices for the lower tail. -/
private lemma hit_moment {K : Type} [Fintype K]
    (w : K → ℝ) (hsum : ∑ k, w k = 1)
    (P : K → Prop) [DecidablePred P] (L c : ℝ) (hL : 0 < L) (hc : 0 < c)
    (hcover : 1 / c ≤ ∑ k, if P k then w k else 0) :
    (∑ k, w k * Real.exp (-(1 / L) * (if P k then 1 else 0))) ≤
      Real.exp (-(1 / ((L + 1) * c))) := by
  have he : Real.exp (-(1 / L)) ≤ L / (L + 1) := by
    rw [Real.exp_neg]
    calc
      _ ≤ (1 / L + 1)⁻¹ := inv_anti₀ (by positivity) (Real.add_one_le_exp _)
      _ = _ := by field_simp; ring
  have hd : 1 / (L + 1) ≤ 1 - Real.exp (-(1 / L)) := by
    have hid : 1 - L / (L + 1) = 1 / (L + 1) := by field_simp; ring
    linarith
  have hprod : 1 / ((L + 1) * c) ≤
      (1 - Real.exp (-(1 / L))) * ∑ k, if P k then w k else 0 := by
    calc
      _ = (1 / (L + 1)) * (1 / c) := by simp [one_div, mul_comm]
      _ ≤ _ := mul_le_mul hd hcover (by positivity)
        ((by positivity : 0 ≤ 1 / (L + 1)).trans hd)
  have heq : (∑ k, w k * Real.exp (-(1 / L) * (if P k then 1 else 0))) =
      1 - (1 - Real.exp (-(1 / L))) * ∑ k, if P k then w k else 0 := by
    calc
      _ = (∑ k, w k) -
          (1 - Real.exp (-(1 / L))) * ∑ k, if P k then w k else 0 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : P k
        · simp only [ite_eq_left hk, mul_one]
          ring
        · simp [hk]
      _ = _ := by rw [hsum]
  rw [heq]
  have hexp := Real.add_one_le_exp (-(1 / ((L + 1) * c)))
  linarith

/-- Convenient, deliberately weak numerical consequences of the large-`n` regime. -/
private lemma sampling_regime {n : ℕ} {L z : ℝ} (h : Regime n 0 L z) :
    4 ≤ L ∧ 4 * L ≤ (n : ℝ) := by
  have hL : 4 ≤ L := le_trans (by norm_num) h.hL
  have hpow : L ^ 2 ≤ L ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  constructor
  · exact hL
  · have hsq : 4 * L ≤ L ^ 2 := by nlinarith
    exact hsq.trans (hpow.trans h.hn)

private lemma sampling_size {n : ℕ} {L c : ℝ}
    (hL : 4 ≤ L) (hn : 4 * L ≤ (n : ℝ))
    (hc : 1 ≤ c) (hsmall : c ≤ (n : ℝ) ^ 2 * L) :
    ⌈(1 + 2 / L) * (n : ℝ) ^ 5 * c⌉₊ ≤ n ^ 12 ∧
    (⌈(1 + 2 / L) * (n : ℝ) ^ 5 * c⌉₊ : ℝ) ≤
      (1 + 3 / L) * (n : ℝ) ^ 5 * c := by
  have hL0 : 0 < L := by linarith
  have hn1 : 1 ≤ (n : ℝ) := by linarith
  have hpow : L ≤ (n : ℝ) ^ 5 := by
    calc
      L ≤ (n : ℝ) := by linarith
      _ = (n : ℝ) ^ 1 := by simp
      _ ≤ _ := pow_le_pow_right₀ hn1 (by norm_num)
  have hunit : 1 ≤ (n : ℝ) ^ 5 * c / L := (one_le_div hL0).mpr
    (hpow.trans (le_mul_of_one_le_right (by positivity) hc))
  have hreal : (⌈(1 + 2 / L) * (n : ℝ) ^ 5 * c⌉₊ : ℝ) ≤
      (1 + 3 / L) * (n : ℝ) ^ 5 * c := by
    calc
      _ ≤ (1 + 2 / L) * (n : ℝ) ^ 5 * c + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ (1 + 2 / L) * (n : ℝ) ^ 5 * c + (n : ℝ) ^ 5 * c / L :=
        by linarith
      _ = _ := by ring
  have hcap : (1 + 3 / L) * (n : ℝ) ^ 5 * c ≤ (n : ℝ) ^ 12 := by
    calc
      _ ≤ (1 + 3 / L) * (n : ℝ) ^ 5 * ((n : ℝ) ^ 2 * L) :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = (n : ℝ) ^ 7 * (L + 3) := by field_simp
      _ ≤ (n : ℝ) ^ 7 * (n : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (n : ℝ) ^ 8 := by ring
      _ ≤ _ := pow_le_pow_right₀ hn1 (by norm_num)
  refine ⟨?_, hreal⟩
  exact_mod_cast hreal.trans hcap

private lemma sampling_tail {n : ℕ} {L c : ℝ}
    (hL : 4 ≤ L) (hn : 4 * L ≤ (n : ℝ)) (hc : 0 < c)
    (r m : ℕ) (hr : (1 + 2 / L) * (n : ℝ) ^ 5 * c ≤ (r : ℝ))
    (hm : m ≤ 2 ^ (n ^ 3)) :
    (m : ℝ) * Real.exp ((1 / L) * (n : ℝ) ^ 5 -
      (r : ℝ) * (1 / ((L + 1) * c))) < 1 := by
  have hL0 : 0 < L := by linarith
  have hn0 : 0 < (n : ℝ) := by linarith
  have hn2 : 2 * L * (L + 1) ≤ (n : ℝ) ^ 2 := by
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 4 * L) hn 2
    nlinarith
  have ht : 2 * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 5 / (L * (L + 1)) := by
    apply (le_div_iff₀ (by positivity : 0 < L * (L + 1))).mpr
    calc
      _ = (n : ℝ) ^ 3 * (2 * L * (L + 1)) := by ring
      _ ≤ (n : ℝ) ^ 3 * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hn2 (by positivity)
      _ = _ := by ring
  have hd : (1 / L) * (n : ℝ) ^ 5 - (r : ℝ) * (1 / ((L + 1) * c)) ≤
      -2 * (n : ℝ) ^ 3 := by
    calc
      _ = (n : ℝ) ^ 5 / L - (r : ℝ) / ((L + 1) * c) := by ring
      _ ≤ (n : ℝ) ^ 5 / L -
          ((1 + 2 / L) * (n : ℝ) ^ 5 * c) / ((L + 1) * c) :=
        sub_le_sub_left (div_le_div_of_nonneg_right hr (by positivity)) _
      _ = -((n : ℝ) ^ 5 / (L * (L + 1))) := by field_simp; ring
      _ ≤ _ := by linarith
  have hmexp : (m : ℝ) ≤ Real.exp ((n : ℝ) ^ 3) := by
    calc
      _ ≤ (2 : ℝ) ^ (n ^ 3) := by exact_mod_cast hm
      _ ≤ Real.exp 1 ^ (n ^ 3) :=
        pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
      _ = _ := by rw [← Real.exp_nat_mul]; simp
  calc
    _ ≤ Real.exp ((n : ℝ) ^ 3) * Real.exp (-2 * (n : ℝ) ^ 3) :=
      mul_le_mul hmexp (Real.exp_le_exp.mpr hd) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (-((n : ℝ) ^ 3)) := by rw [← Real.exp_add]; congr 1; ring
    _ < 1 := Real.exp_lt_one_iff.mpr (by linarith [pow_pos hn0 3])

/-- Sampling any positive fractional rectangle cover gives a polynomial-size multicover
of the prescribed finite collection of positive entries. The sample size is
`⌈(1 + 2/L) * n^5 * C.cost⌉₊`; the extra `1/L` in the bound absorbs rounding. -/
theorem sparsify {n : ℕ} {L z : ℝ} (h : Regime n 0 L z)
    {I J K : Type} [Fintype K] {M : Matrix I J ℝ}
    (C : FractionalCover M K) (hcost : 1 ≤ C.cost)
    (hsmall : C.cost ≤ (n : ℝ) ^ 2 * L)
    (E : Finset (I × J)) (hcard : E.card ≤ 2 ^ (n ^ 3)) :
    ∃ (r : ℕ) (f : Fin r → K), r ≤ n ^ 12 ∧
      (r : ℝ) ≤ (1 + 3 / L) * (n : ℝ) ^ 5 * C.cost ∧
      ∀ x ∈ E, 0 < M x.1 x.2 →
        (n : ℝ) ^ 5 ≤ ∑ j : Fin r,
          if x.1 ∈ C.rows (f j) ∧ x.2 ∈ C.cols (f j) then (1 : ℝ) else 0 := by
  obtain ⟨hL, hn⟩ := sampling_regime h
  have hL0 : 0 < L := by linarith
  have hc : 0 < C.cost := by linarith
  let r : ℕ := ⌈(1 + 2 / L) * (n : ℝ) ^ 5 * C.cost⌉₊
  let w : K → ℝ := fun k ↦ C.wt k / C.cost
  let g : (I × J) → K → ℝ := fun x k ↦
    if x.1 ∈ C.rows k ∧ x.2 ∈ C.cols k then 1 else 0
  let E' := E.filter fun x ↦ 0 < M x.1 x.2
  have hw : ∀ k, 0 ≤ w k := fun k ↦ div_nonneg (C.nonneg k) hc.le
  have hsum : ∑ k, w k = 1 := by
    dsimp [w]
    rw [← Finset.sum_div]
    change C.cost / C.cost = 1
    exact div_self hc.ne'
  have hcover (x : I × J) (hx : 0 < M x.1 x.2) :
      1 / C.cost ≤ ∑ k, if x.1 ∈ C.rows k ∧ x.2 ∈ C.cols k then w k else 0 := by
    calc
      _ ≤ (∑ k, {k | x.1 ∈ C.rows k ∧ x.2 ∈ C.cols k}.indicator C.wt k) /
          C.cost := div_le_div_of_nonneg_right (C.cover x.1 x.2 hx) hc.le
      _ = _ := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : x.1 ∈ C.rows k ∧ x.2 ∈ C.cols k <;>
          simp [hk, w]
  have hmoment : ∀ x ∈ E',
      (∑ k, w k * Real.exp (-(1 / L) * g x k)) ≤
        Real.exp (-(1 / ((L + 1) * C.cost))) := by
    intro x hx
    simpa only [g] using hit_moment w hsum
      (fun k ↦ x.1 ∈ C.rows k ∧ x.2 ∈ C.cols k) L C.cost hL0 hc
      (by simpa only using hcover x (Finset.mem_filter.mp hx).2)
  have hEcard : E'.card ≤ 2 ^ (n ^ 3) :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans hcard
  have htotal : (E'.card : ℝ) * Real.exp ((1 / L) * (n : ℝ) ^ 5 -
      (r : ℝ) * (1 / ((L + 1) * C.cost))) < 1 :=
    sampling_tail hL hn hc r E'.card (Nat.le_ceil _) hEcard
  obtain ⟨f, hf⟩ := sample_exists w hw hsum g E' (1 / L)
    (1 / ((L + 1) * C.cost)) ((n : ℝ) ^ 5) r (by positivity) hmoment htotal
  have hsize := sampling_size hL hn hcost hsmall
  refine ⟨r, f, hsize.1, hsize.2, ?_⟩
  intro x hx hpos
  exact hf x (Finset.mem_filter.mpr ⟨hx, hpos⟩)

end
end Lemmata.SpanningTreeXcLowerBound.Sharp
