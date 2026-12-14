module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Densities
public import Lemmata.SpanningTreeXcLowerBound.Cap.Bias

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound.Sharp
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private def bitSet (b : V → Bool) : Finset V :=
  Finset.univ.filter fun v => b v = true

private def bits : Finset V ≃ (V → Bool) where
  toFun s v := decide (v ∈ s)
  invFun := bitSet
  left_inv s := by ext v; simp [bitSet]
  right_inv b := by funext v; simp [bitSet]

private theorem bias_prod (p : ℝ) (s : Finset V) :
    Cap.bias p s = ∏ v, if v ∈ s then p else 1 - p := by
  simp [Finset.prod_ite, Finset.filter_not,
    ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Cap.bias]

private theorem observation_average {L : Type} [Fintype L]
    (w : L → ℝ) (obs : L → Bool) (bw : Bool → ℝ)
    (law : ∀ b, (∑ l, if obs l = b then w l else 0) = bw b)
    (g : (V → Bool) → ℝ) :
    (∑ z : V → L, (∏ v, w (z v)) * g (obs ∘ z)) =
      ∑ b : V → Bool, (∏ v, bw (b v)) * g b := by
  calc
    _ = ∑ b : V → Bool,
        (∑ z : V → L, if obs ∘ z = b then ∏ v, w (z v) else 0) * g b := by
      simp only [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      convert congrArg (fun x => x * g b) (Cap.fiber (ι := V) w obs bw law b) using 1
      congr 3
      exact Subsingleton.elim _ _

private def pairBits : (Finset V × Finset V) ≃ (V → Bool × Bool) where
  toFun st v := (decide (v ∈ st.1), decide (v ∈ st.2))
  invFun z := (bitSet fun v => (z v).1, bitSet fun v => (z v).2)
  left_inv st := by ext v <;> simp [bitSet]
  right_inv z := by funext v; apply Prod.ext <;> simp [bitSet]

private theorem union_average (f : Finset V → ℝ) (p q : ℝ) :
    (∑ s : Finset V, ∑ t : Finset V, Cap.bias p s * Cap.bias q t * f (s ∪ t)) =
      ∑ u : Finset V, Cap.bias (p + q - p * q) u * f u := by
  let w (b : Bool × Bool) : ℝ :=
    (if b.1 then p else 1 - p) * (if b.2 then q else 1 - q)
  let obs (b : Bool × Bool) : Bool := b.1 || b.2
  have law (b : Bool) :
      (∑ l, if obs l = b then w l else 0) = if b then p + q - p * q else 1 - (p + q - p * q) := by
    cases b <;> simp [Fintype.sum_prod_type, obs, w] <;> ring
  calc
    _ = ∑ st : Finset V × Finset V,
        Cap.bias p st.1 * Cap.bias q st.2 * f (st.1 ∪ st.2) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ z : V → Bool × Bool, (∏ v, w (z v)) * f (bitSet (obs ∘ z)) := by
      apply Fintype.sum_equiv pairBits
      intro st
      have hset : bitSet (obs ∘ pairBits st) = st.1 ∪ st.2 := by
        ext v
        simp [bitSet, obs, pairBits]
      rw [hset, bias_prod, bias_prod, ← Finset.prod_mul_distrib]
      simp [w, pairBits]
    _ = ∑ b : V → Bool,
        (∏ v, if b v then p + q - p * q else 1 - (p + q - p * q)) * f (bitSet b) :=
      observation_average w obs _ law (fun b => f (bitSet b))
    _ = ∑ u : Finset V, Cap.bias (p + q - p * q) u * f u := by
      symm
      apply Fintype.sum_equiv bits
      intro s
      simp [bits, bitSet, bias_prod]

/-- The union of two independent product samples has the usual product rate. -/
theorem prob_union_product (F : Finset V → Prop) (p q : ℝ) :
    (∑ s : Finset V, Cap.bias p s * prob q (fun t => F (s ∪ t))) =
      prob (p + q - p * q) F := by
  simpa only [prob, Finset.mul_sum, mul_ite, mul_one, mul_zero, ite_mul] using
    union_average (fun s => if F s then (1 : ℝ) else 0) p q

omit [DecidableEq V] in
private theorem prob_nonneg_aux (F : Finset V → Prop) {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ prob p F := by
  exact Finset.sum_nonneg fun s _ => by
    split_ifs <;> first | exact Cap.bias_nonneg hp hp1 s | exact le_rfl

omit [DecidableEq V] in
private theorem prob_le_one_aux (F : Finset V → Prop) {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) : prob p F ≤ 1 := by
  rw [← Cap.bias_sum (V := V) p]
  apply Finset.sum_le_sum
  intro s _
  split_ifs <;> first | exact le_rfl | exact Cap.bias_nonneg hp hp1 s

omit [DecidableEq V] in
private theorem prob_mono_aux {F G : Finset V → Prop} {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (h : ∀ s, F s → G s) : prob p F ≤ prob p G := by
  apply Finset.sum_le_sum
  intro s _
  by_cases hf : F s <;> by_cases hg : G s <;> simp_all [Cap.bias_nonneg hp hp1]

omit [DecidableEq V] in
private theorem prob_not_aux (F : Finset V → Prop) (p : ℝ) :
    prob p (fun s => ¬ F s) = 1 - prob p F := by
  rw [← Cap.bias_sum (V := V) p]
  simp only [prob]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : F s <;> simp [h]

/-- Increasing events are monotone in the sampling rate. -/
theorem prob_rate_mono (F : Finset V → Prop)
    (hF : ∀ ⦃s t⦄, s ⊆ t → F s → F t)
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    prob p F ≤ prob q F := by
  by_cases hp1 : p = 1
  · have hq1 : q = 1 := by linarith
    simp [hp1, hq1]
  have hp_lt : p < 1 := lt_of_le_of_ne (hpq.trans hq) hp1
  let a : ℝ := (q - p) / (1 - p)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hpq) (by linarith)
  have ha1 : a ≤ 1 := (div_le_one (by linarith : 0 < 1 - p)).2 (by linarith)
  have heq : a + p - a * p = q := by
    have h := div_mul_cancel₀ (q - p) (ne_of_gt (by linarith : 0 < 1 - p))
    change a * (1 - p) = q - p at h
    nlinarith
  rw [← heq, ← prob_union_product]
  calc
    prob p F = ∑ s : Finset V, Cap.bias a s * prob p F := by
      rw [← Finset.sum_mul, Cap.bias_sum, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left
        (prob_mono_aux hp hp_lt.le fun t ht => hF Finset.subset_union_right ht)
        (Cap.bias_nonneg ha ha1 s)

private theorem union_failure (F : Finset V → Prop)
    (hF : ∀ ⦃s t⦄, s ⊆ t → F s → F t)
    {p q : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    1 - prob (p + q - p * q) F ≤ (1 - prob p F) * (1 - prob q F) := by
  rw [← prob_not_aux, ← prob_union_product, ← prob_not_aux F p, ← prob_not_aux F q]
  calc
    _ ≤ ∑ s : Finset V, Cap.bias p s *
        prob q (fun t => ¬F s ∧ ¬F t) := by
      apply Finset.sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (Cap.bias_nonneg hp hp1 s)
      apply prob_mono_aux hq hq1
      intro t ht
      exact ⟨fun hs => ht (hF Finset.subset_union_left hs),
        fun ht' => ht (hF Finset.subset_union_right ht')⟩
    _ = _ := by
      rw [prob, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : F s
      · simp [prob, hs]
      · simp only [hs, not_false_eq_true, true_and, ite_true]

private theorem trials_failure (F : Finset V → Prop)
    (hF : ∀ ⦃s t⦄, s ⊆ t → F s → F t)
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    1 - prob (1 - (1 - p)^n) F ≤ (1 - prob p F)^n := by
  have hP : 0 ≤ 1 - prob p F := sub_nonneg.mpr (prob_le_one_aux F hp hp1)
  induction n with
  | zero =>
      simpa using prob_nonneg_aux F (p := 0) le_rfl zero_le_one
  | succ n ih =>
      have hu : 0 ≤ 1 - (1 - p)^n := by
        have := pow_le_one₀ (n := n) (by linarith : 0 ≤ 1 - p) (by linarith : 1 - p ≤ 1)
        linarith
      have hu1 : 1 - (1 - p)^n ≤ 1 := by
        have := pow_nonneg (by linarith : 0 ≤ 1 - p) n
        linarith
      have heq : 1 - (1 - p)^(n + 1) =
          (1 - (1 - p)^n) + p - (1 - (1 - p)^n) * p := by
        rw [pow_succ]
        ring
      rw [heq, pow_succ]
      exact (union_failure F hF hu hu1 hp hp1).trans
        (mul_le_mul_of_nonneg_right ih hP)

/-- Independent trials amplify an increasing event, with a floor loss of at most two. -/
theorem amplification (F : Finset V → Prop)
    (hF : ∀ ⦃s t⦄, s ⊆ t → F s → F t)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q / 2) (hq : q ≤ 1) :
    1 - prob q F ≤ Real.exp (-(q / (2 * p)) * prob p F) := by
  have hq0 : 0 ≤ q := by linarith
  have hp1 : p ≤ 1 := by linarith
  let n : ℕ := ⌊q / p⌋₊
  have hn_upper : (n : ℝ) * p ≤ q :=
    (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hq0 hp.le))
  have hn_lower : q / (2 * p) ≤ (n : ℝ) := by
    have hratio : 2 ≤ q / p := (le_div_iff₀ hp).2 (by linarith)
    have hfloor := Nat.lt_floor_add_one (q / p)
    have hhalf : q / p / 2 ≤ (n : ℝ) := by dsimp [n]; linarith
    simpa only [div_div, mul_comm p 2] using hhalf
  have hu : 0 ≤ 1 - (1 - p)^n := by
    have := pow_le_one₀ (n := n) (by linarith : 0 ≤ 1 - p) (by linarith : 1 - p ≤ 1)
    linarith
  have huq : 1 - (1 - p)^n ≤ q := by
    have h := one_add_mul_le_pow (a := -p) (by linarith : -2 ≤ -p) n
    have heq : 1 + -p = 1 - p := by ring
    rw [heq] at h
    nlinarith
  have hP := prob_nonneg_aux F hp.le hp1
  have hP1 := prob_le_one_aux F hp.le hp1
  calc
    1 - prob q F ≤ 1 - prob (1 - (1 - p)^n) F :=
      sub_le_sub_left (prob_rate_mono F hF hu huq hq) 1
    _ ≤ (1 - prob p F)^n := trials_failure F hF hp.le hp1 n
    _ ≤ (Real.exp (-prob p F))^n :=
      pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) n
    _ = Real.exp ((n : ℝ) * (-prob p F)) := (Real.exp_nat_mul _ n).symm
    _ ≤ Real.exp (-(q / (2 * p)) * prob p F) := by
      apply Real.exp_le_exp.mpr
      nlinarith

/-- An event sparse at rate `q` has probability at most `p/q` at rate `p`. -/
theorem sparse_prob (F : Finset V → Prop)
    (hF : ∀ ⦃s t⦄, s ⊆ t → F s → F t)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q / 2) (hq : q ≤ 1)
    (hs : prob q F ≤ 1 / 32) : prob p F ≤ p / q := by
  have hqpos : 0 < q := by linarith
  by_contra! hbad
  have hmul : p < prob p F * q := (div_lt_iff₀ hqpos).mp hbad
  have hscale : (1 : ℝ) / 2 < q / (2 * p) * prob p F := by
    rw [div_mul_eq_mul_div]
    apply (lt_div_iff₀ (by positivity : 0 < 2 * p)).2
    nlinarith
  have hexp : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
    rw [Real.exp_neg, ← one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).2
    have := Real.add_one_le_exp (1 / 2 : ℝ)
    linarith
  have hamp := amplification F hF hp hpq hq
  have hcomp : Real.exp (-(q / (2 * p)) * prob p F) ≤
      Real.exp (-(1 / 2 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  linarith [hamp.trans (hcomp.trans hexp)]

omit [DecidableEq V] in
private theorem prob_mem_aux (p : ℝ) (v : V) :
    prob p (fun S : Finset V => v ∈ S) = p := by
  have hlocal (i : V) :
      (∑ b : Bool, if (i = v → b = true) then (if b then p else 1 - p) else 0) =
        if i = v then p else 1 := by
    by_cases hi : i = v <;> simp [hi]
  calc
    _ = ∑ b : V → Bool, if b v then ∏ i, if b i then p else 1 - p else 0 := by
      unfold prob
      apply Fintype.sum_equiv bits
      intro s
      simp [bits, bias_prod]
    _ = ∏ i : V, ∑ b : Bool,
        if (i = v → b = true) then (if b then p else 1 - p) else 0 := by
      convert Cap.cylinder (fun (_ : V) (b : Bool) => if b then p else 1 - p)
          (fun i b => i = v → b = true) using 1
      · simp only [forall_eq]
      · congr 3
        funext i
        apply Finset.sum_congr rfl
        intro b _
        split_ifs <;> rfl
    _ = p := by simp_rw [hlocal]; simp

omit [DecidableEq V] in
private theorem prob_or_aux (F G : Finset V → Prop) {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    prob p (fun S => F S ∨ G S) ≤ prob p F + prob p G := by
  simp only [prob, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro S _
  by_cases hF : F S <;> by_cases hG : G S <;> simp [hF, hG, Cap.bias_nonneg hp hp1]

omit [DecidableEq V] in
private theorem prob_exists_aux (G : V → Finset V → Prop) (W : Finset V)
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    prob p (fun S => ∃ v ∈ W, G v S) ≤ ∑ v ∈ W, prob p (G v) := by
  simp only [prob]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro S _
  have hn (v : V) : 0 ≤ if G v S then Cap.bias p S else 0 := by
    split_ifs <;> first | exact Cap.bias_nonneg hp hp1 S | exact le_rfl
  by_cases h : ∃ v ∈ W, G v S
  · rw [ite_eq_left h]
    obtain ⟨v, hv, hg⟩ := h
    have hsingle := Finset.single_le_sum (fun i (_ : i ∈ W) => hn i) hv
    simpa only [ite_eq_left hg] using hsingle
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg fun v _ => hn v

/-- Deleting fixed coordinates changes any event's probability by at most `|W|p`. -/
theorem delete_prob (F : Finset V → Prop) (W : Finset V) {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    prob p F - W.card * p ≤ prob p (fun S => F (S \ W)) := by
  have hcouple : prob p F ≤
      prob p (fun S => F (S \ W) ∨ ∃ v ∈ W, v ∈ S) := by
    apply prob_mono_aux hp hp1
    intro S hS
    by_cases hbad : ∃ v ∈ W, v ∈ S
    · exact Or.inr hbad
    · left
      have heq : S \ W = S := by
        ext v
        simp only [Finset.mem_sdiff]
        exact and_iff_left_iff_imp.mpr (fun hv hw => hbad ⟨v, hw, hv⟩)
      simpa only [heq] using hS
  have hunion := prob_or_aux (fun S => F (S \ W))
    (fun S => ∃ v ∈ W, v ∈ S) hp hp1
  have hbad := prob_exists_aux (fun v S => v ∈ S) W hp hp1
  simp only [prob_mem_aux, Finset.sum_const, nsmul_eq_mul] at hbad
  linarith

end
end Lemmata.SpanningTreeXcLowerBound.Sharp
