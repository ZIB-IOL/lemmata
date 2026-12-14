module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Densities

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound.Sharp
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem product_expectation (p : ℝ) (f g : V → ℝ) :
    (∑ s : Finset V, Cap.bias p s *
      ((∏ v ∈ s, f v) * ∏ v ∈ sᶜ, g v)) =
      ∏ v, (p * f v + (1 - p) * g v) := by
  rw [Fintype.prod_add]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Cap.bias, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_compl]
  ring

private theorem generating_function (W : Finset V) (p z : ℝ) :
    (∑ s : Finset V, Cap.bias p s * z ^ (s ∩ W).card) =
      (1 - p + p * z) ^ W.card := by
  have h := product_expectation p (fun v => if v ∈ W then z else 1) (fun _ => 1)
  simp only [Finset.prod_ite, Finset.prod_const, one_pow, mul_one,
    Finset.filter_mem_eq_inter] at h
  rw [h]
  calc
    (∏ v : V, (p * (if v ∈ W then z else 1) + (1 - p))) =
        ∏ v : V, if v ∈ W then 1 - p + p * z else 1 := by
      apply Finset.prod_congr rfl
      intro v _
      split_ifs <;> ring
    _ = (1 - p + p * z) ^ W.card := by
      rw [Finset.prod_ite_mem_eq, Finset.prod_const]

/-- Complementing a random set replaces its sampling rate by `1 - p`. -/
theorem prob_compl {p : ℝ} (F : Finset V → Prop) :
    prob p (fun S => F Sᶜ) = prob (1 - p) F := by
  let e : Finset V ≃ Finset V :=
    { toFun := fun s => sᶜ
      invFun := fun s => sᶜ
      left_inv := compl_compl
      right_inv := compl_compl }
  unfold prob
  rw [← e.sum_comp (fun s => if F sᶜ then Cap.bias p s else 0)]
  apply Finset.sum_congr rfl
  intro s _
  simp only [e, Equiv.coe_fn_mk, compl_compl]
  congr 1
  simp only [Cap.bias, Finset.card_compl, Nat.sub_sub_self (Finset.card_le_univ s)]
  ring

/-- Every prescribed vertex is sampled independently. -/
theorem prob_subset (W : Finset V) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    prob p (fun S => W ⊆ S) = p ^ W.card := by
  classical
  have _ := hp
  have _ := hp1
  have h := product_expectation p (fun _ : V => 1)
    (fun v => if v ∉ W then 1 else 0)
  have hsub (s : Finset V) : (∀ v ∈ sᶜ, v ∉ W) ↔ W ⊆ s := by
    simp only [Finset.mem_compl, Finset.subset_iff]
    constructor
    · intro h v hv
      by_contra hn
      exact h v hn hv
    · intro h v hn hv
      exact hn (h hv)
  simp only [Finset.prod_const_one, Finset.prod_boole, hsub,
    mul_ite, mul_one, mul_zero] at h
  calc
    prob p (fun S => W ⊆ S) = ∑ s : Finset V, if W ⊆ s then Cap.bias p s else 0 := by
      unfold prob
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : W ⊆ s <;> simp [hs]
    _ = ∏ v : V, (p + if v ∉ W then 1 - p else 0) := h
    _ = ∏ v : V, if v ∈ W then p else 1 := by
      apply Finset.prod_congr rfl
      intro v _
      by_cases hv : v ∈ W <;> simp [hv]
    _ = p ^ W.card := by rw [Finset.prod_ite_mem_eq, Finset.prod_const]

private theorem sum_split_vertex (v : V) (f : Finset V → ℝ) :
    (∑ s : Finset V, f s) =
      ∑ s ∈ (Finset.univ.erase v).powerset, (f s + f (insert v s)) := by
  rw [Finset.sum_add_distrib, ← Finset.sum_powerset_insert (Finset.notMem_erase v _)]
  simp

private theorem bias_insert_split (v : V) (s : Finset V) (hv : v ∉ s) (p : ℝ) :
    Cap.bias p (insert v s) = p * (Cap.bias p s + Cap.bias p (insert v s)) := by
  have hn : s.card + 1 ≤ Fintype.card V := by
    simpa only [Finset.card_insert_of_notMem hv] using Finset.card_le_univ (insert v s)
  have he : (1 - p) ^ (Fintype.card V - s.card) =
      (1 - p) ^ (Fintype.card V - (s.card + 1)) * (1 - p) := by
    rw [← pow_succ]
    congr 1
    omega
  simp only [Cap.bias, Finset.card_insert_of_notMem hv, he, pow_succ]
  ring

/-- The inclusion of one vertex is independent of the sample after erasing it. -/
theorem prob_insert (v : V) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (F : Finset V → Prop) :
    prob p (fun S => v ∈ S ∧ F (S.erase v)) =
      p * prob p (fun S => F (S.erase v)) := by
  have _ := hp
  have _ := hp1
  unfold prob
  rw [sum_split_vertex v, sum_split_vertex v, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hv : v ∉ s := by
    have hsub := Finset.mem_powerset.mp hs
    exact fun h => Finset.notMem_erase v Finset.univ (hsub h)
  by_cases hF : F s
  · simp only [hv, Finset.mem_insert_self, Finset.erase_eq_of_notMem hv,
      Finset.erase_insert hv, hF, and_self, false_and, ite_true, ite_false, zero_add]
    exact bias_insert_split v s hv p
  · simp [hv, hF, Finset.erase_insert hv]

private theorem mgf_bound (W : Finset V) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (t : ℝ) :
    (∑ s : Finset V, Cap.bias p s * Real.exp (t * (s ∩ W).card)) ≤
      Real.exp ((Real.exp t - 1) * p * W.card) := by
  calc
    (∑ s : Finset V, Cap.bias p s * Real.exp (t * (s ∩ W).card)) =
        ∑ s : Finset V, Cap.bias p s * (Real.exp t) ^ (s ∩ W).card := by
      apply Finset.sum_congr rfl
      intro s _
      rw [mul_comm t, Real.exp_nat_mul]
    _ = (1 - p + p * Real.exp t) ^ W.card := generating_function W p (Real.exp t)
    _ ≤ (Real.exp (p * (Real.exp t - 1))) ^ W.card := by
      apply pow_le_pow_left₀ (by positivity)
      have h := Real.add_one_le_exp (p * (Real.exp t - 1))
      nlinarith
    _ = Real.exp ((Real.exp t - 1) * p * W.card) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

omit [DecidableEq V] in
private theorem exponential_markov {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (F : Finset V → Prop) (f : Finset V → ℝ) (a : ℝ)
    (hF : ∀ s, F s → a ≤ f s) :
    prob p F ≤ Real.exp (-a) * ∑ s, Cap.bias p s * Real.exp (f s) := by
  calc
    prob p F ≤ ∑ s, Cap.bias p s * Real.exp (f s - a) := by
      unfold prob
      apply Finset.sum_le_sum
      intro s _
      by_cases hs : F s
      · simp only [ite_eq_left hs]
        exact le_mul_of_one_le_right (Cap.bias_nonneg hp hp1 s)
          (Real.one_le_exp (sub_nonneg.mpr (hF s hs)))
      · simp only [ite_eq_right hs]
        exact mul_nonneg (Cap.bias_nonneg hp hp1 s) (Real.exp_nonneg _)
    _ = Real.exp (-a) * ∑ s, Cap.bias p s * Real.exp (f s) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [sub_eq_add_neg, Real.exp_add]
      ring

private theorem exp_neg_quadratic {d : ℝ} (hd : 0 ≤ d) :
    Real.exp (-d) ≤ 1 - d + d ^ 2 / 2 := by
  have hderiv (x : ℝ) :
      HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2 - Real.exp (-x))
        (-1 + x + Real.exp (-x)) x := by
    convert (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
      (((hasDerivAt_id x).pow 2).div_const 2)).sub
      (((hasDerivAt_id x).neg).exp) using 1
    · rfl
    · simp only [id_eq, Pi.neg_apply]
      ring
  have hmono : Monotone (fun x : ℝ => 1 - x + x ^ 2 / 2 - Real.exp (-x)) := by
    apply monotone_of_hasDerivAt_nonneg hderiv
    intro x
    change 0 ≤ -1 + x + Real.exp (-x)
    have h := Real.add_one_le_exp (-x)
    linarith
  have h := hmono hd
  norm_num at h
  linarith

/-- Multiplicative lower-tail bound for the number of sampled vertices in `W`. -/
theorem lower_tail (W : Finset V) {p d : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    prob p (fun S => ((S ∩ W).card : ℝ) < (1 - d) * p * W.card) ≤
      Real.exp (-(d ^ 2) * p * W.card / 2) := by
  have _ := hd1
  have hm := exponential_markov hp hp1
    (fun S => ((S ∩ W).card : ℝ) < (1 - d) * p * W.card)
    (fun S => -d * ((S ∩ W).card : ℝ)) (-d * ((1 - d) * p * W.card))
    (fun S hS => mul_le_mul_of_nonpos_left hS.le (neg_nonpos.mpr hd))
  calc
    prob p (fun S => ((S ∩ W).card : ℝ) < (1 - d) * p * W.card) ≤
        Real.exp (-(-d * ((1 - d) * p * W.card))) *
          ∑ s, Cap.bias p s * Real.exp (-d * ((s ∩ W).card : ℝ)) := hm
    _ ≤ Real.exp (-(-d * ((1 - d) * p * W.card))) *
          Real.exp ((Real.exp (-d) - 1) * p * W.card) :=
      mul_le_mul_of_nonneg_left (mgf_bound W hp hp1 (-d)) (Real.exp_nonneg _)
    _ ≤ Real.exp (-(d ^ 2) * p * W.card / 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right (exp_neg_quadratic hd)
        (show 0 ≤ p * (W.card : ℝ) by positivity)
      nlinarith

/-- A uniform upper-tail bound at twice the expected number of sampled vertices. -/
theorem upper_tail (W : Finset V) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    prob p (fun S => 2 * p * W.card < ((S ∩ W).card : ℝ)) ≤
      Real.exp (-p * W.card / 4) := by
  have hm := exponential_markov hp hp1
    (fun S => 2 * p * W.card < ((S ∩ W).card : ℝ))
    (fun S => (1 / 2 : ℝ) * ((S ∩ W).card : ℝ))
    ((1 / 2 : ℝ) * (2 * p * W.card))
    (fun S hS => mul_le_mul_of_nonneg_left hS.le (by norm_num))
  calc
    prob p (fun S => 2 * p * W.card < ((S ∩ W).card : ℝ)) ≤
        Real.exp (-((1 / 2 : ℝ) * (2 * p * W.card))) *
          ∑ s, Cap.bias p s * Real.exp ((1 / 2 : ℝ) * ((s ∩ W).card : ℝ)) := hm
    _ ≤ Real.exp (-((1 / 2 : ℝ) * (2 * p * W.card))) *
          Real.exp ((Real.exp (1 / 2) - 1) * p * W.card) :=
      mul_le_mul_of_nonneg_left (mgf_bound W hp hp1 (1 / 2)) (Real.exp_nonneg _)
    _ ≤ Real.exp (-p * W.card / 4) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have he : Real.exp (1 / 2 : ℝ) ≤ 7 / 4 := by
        have h := Real.exp_le_two_add_div_two_sub (x := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)
        norm_num at h ⊢
        linarith
      have h := mul_le_mul_of_nonneg_right he (show 0 ≤ p * (W.card : ℝ) by positivity)
      nlinarith

end
end Lemmata.SpanningTreeXcLowerBound.Sharp
