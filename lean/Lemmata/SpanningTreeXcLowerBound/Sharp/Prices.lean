module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Budget
public import Lemmata.SpanningTreeXcLowerBound.Cap.Bias

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound.Sharp
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem spineSum_erase (X : Finset V) (f : V → V → V → ℝ) :
    spineSum X f = ∑ b ∈ X, ∑ a ∈ X.erase b, ∑ t ∈ (X.erase b).erase a, f b a t := by
  unfold spineSum
  apply Finset.sum_congr rfl
  intro b hb
  rw [← Finset.sum_erase X (a := b) (by simp [Valid])]
  apply Finset.sum_congr rfl
  intro a ha
  have haX := (Finset.mem_erase.mp ha).2
  have hab := (Finset.mem_erase.mp ha).1
  rw [← Finset.sum_erase X (a := b) (by simp [Valid]),
    ← Finset.sum_erase (X.erase b) (a := a) (by simp [Valid])]
  apply Finset.sum_congr rfl
  intro t ht
  have hta := (Finset.mem_erase.mp ht).1
  have htb := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
  have htX := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2
  simp [Valid, hb, haX, htX, hab, Ne.symm hta, Ne.symm htb]

omit [Fintype V] in
/-- The number of ordered triples of distinct vertices of `X`. -/
theorem spine_count (X : Finset V) :
    spineSum X (fun _ _ _ => 1) =
      (X.card : ℝ) * ((X.card : ℝ) - 1) * ((X.card : ℝ) - 2) := by
  rw [spineSum_erase]
  have hcount :
      (∑ b ∈ X, ∑ a ∈ X.erase b, ∑ _t ∈ (X.erase b).erase a, (1 : ℝ)) =
        (X.card : ℝ) * ((X.card - 1 : ℕ) : ℝ) * ((X.card - 2 : ℕ) : ℝ) := by
    calc
      _ = ∑ b ∈ X, ∑ _a ∈ X.erase b, ((X.card - 2 : ℕ) : ℝ) := by
        apply Finset.sum_congr rfl
        intro b hb
        apply Finset.sum_congr rfl
        intro a ha
        simp [Finset.card_erase_of_mem ha, Finset.card_erase_of_mem hb, Nat.sub_sub]
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [Finset.sum_congr rfl (fun b hb => by rw [Finset.card_erase_of_mem hb])]
        simp [mul_assoc]
  rw [hcount]
  by_cases h : 2 ≤ X.card
  · rw [Nat.cast_sub (by omega : 1 ≤ X.card), Nat.cast_sub h]
    norm_num
  · have hsmall : X.card = 0 ∨ X.card = 1 := by omega
    rcases hsmall with hsmall | hsmall <;> simp [hsmall]

/-- Summing reciprocal tags over the third spine vertex costs at most the graph score. -/
theorem tag_sum (A : Finset V → Prop) (X : Finset V) (z : ℝ) :
    spineSum X (tagCost A X z) ≤ score A X z := by
  unfold spineSum score graphScore
  apply Finset.sum_le_sum
  intro b hb
  apply Finset.sum_le_sum
  intro a ha
  by_cases hg : link A z b a ⊆ X ∧ Independent (link A z b) (X.erase a)
  · rw [ite_eq_left hg]
    calc
      (∑ t ∈ X, if Valid X b a t then tagCost A X z b a t else 0) ≤
          ∑ t ∈ X, if t ∈ missing A X b then
            ((link A z b a).card : ℝ) / (missing A X b).card else 0 := by
        apply Finset.sum_le_sum
        intro t ht
        by_cases hv : Valid X b a t
        · rw [ite_eq_left hv]
          unfold tagCost
          split_ifs with hl hm
          · exact le_rfl
          · exact False.elim (hm hl.2.1)
          · positivity
          · exact le_rfl
        · rw [ite_eq_right hv]
          split <;> positivity
      _ = (∑ _t ∈ missing A X b,
          ((link A z b a).card : ℝ) / (missing A X b).card) := by
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr]
        exact Finset.filter_subset _ _
      _ ≤ ((link A z b a).card : ℝ) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        by_cases he : (missing A X b).card = 0
        · simp [he]
        · have he' : ((missing A X b).card : ℝ) ≠ 0 := by exact_mod_cast he
          rw [mul_div_cancel₀ _ he']
  · rw [ite_eq_right hg]
    apply Finset.sum_nonpos
    intro t ht
    by_cases hv : Valid X b a t
    · rw [ite_eq_left hv]
      have hl : ¬Live A X z b a t := fun h => hg ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
      simp [tagCost, hl]
    · simp [hv]

private theorem reciprocal_interval (e W : ℕ) (he : 1 ≤ e) :
    (∑ U ∈ Finset.Icc e W, (1 : ℝ) / ((U : ℝ) * (U + 1))) ≤ 1 / (e : ℝ) := by
  by_cases h : e ≤ W
  · have hstep : ∀ U ∈ Finset.Icc e W,
        (1 : ℝ) / ((U : ℝ) * (U + 1)) =
          (-(1 : ℝ) / (U + 1)) - (-(1 : ℝ) / U) := by
      intro U hU
      have hUpos : 0 < (U : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le (by omega : 0 < e) (Finset.mem_Icc.mp hU).1)
      field_simp
      ring
    rw [Finset.sum_congr rfl hstep]
    have hs := Finset.sum_Icc_sub h (fun U : ℕ => -(1 : ℝ) / U)
    push_cast at hs
    rw [hs]
    simp only [neg_div]
    have hn : 0 ≤ (1 : ℝ) / (W + 1) := by positivity
    linarith
  · rw [Finset.Icc_eq_empty_of_lt (by omega : W < e), Finset.sum_empty]
    positivity

private theorem masked_reciprocal_interval (e D W : ℕ) (he : 1 ≤ e)
    (c : ℝ) (hc : 0 ≤ c) :
    (∑ U ∈ Finset.Icc D W,
      (if e ≤ U then c else 0) / ((U : ℝ) * (U + 1))) ≤ c / e := by
  calc
    _ = ∑ U ∈ (Finset.Icc D W).filter (e ≤ ·), c / ((U : ℝ) * (U + 1)) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro U hU
      split <;> simp_all
    _ ≤ ∑ U ∈ Finset.Icc e W, c / ((U : ℝ) * (U + 1)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro U hU
        obtain ⟨hU, heU⟩ := Finset.mem_filter.mp hU
        exact Finset.mem_Icc.mpr ⟨heU, (Finset.mem_Icc.mp hU).2⟩
      · intro U hU hnot
        positivity
    _ = c * ∑ U ∈ Finset.Icc e W, (1 : ℝ) / ((U : ℝ) * (U + 1)) := by
      rw [Finset.mul_sum]
      simp only [mul_one_div]
    _ ≤ c * (1 / (e : ℝ)) := mul_le_mul_of_nonneg_left (reciprocal_interval e W he) hc
    _ = c / e := by ring

/-- Integrating all list sizes against the discrete reciprocal-square weight costs one tag. -/
theorem list_integral (A : Finset V → Prop) (X : Finset V) (z : ℝ)
    (D W : ℕ) (b a t : V) :
    (∑ U ∈ Finset.Icc D W,
      listSize A X z U b a t / ((U : ℝ) * (U + 1))) ≤ tagCost A X z b a t := by
  by_cases hl : Live A X z b a t
  · have he : 1 ≤ (missing A X b).card := Finset.card_pos.mpr ⟨t, hl.2.1⟩
    simpa only [listSize, tagCost, hl, true_and, ↓reduceIte] using
      masked_reciprocal_interval (missing A X b).card D W he
        ((link A z b a).card : ℝ) (by positivity)
  · simp [listSize, tagCost, hl]

private theorem power_difference_lower (r : ℕ) {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) :
    ((r : ℝ) + 1) * y ^ r * (x - y) ≤ x ^ (r + 1) - y ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hm := mul_le_mul_of_nonneg_left ih hy
    have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hxy (r + 1))
      (sub_nonneg.mpr hxy)
    simp only [pow_succ, Nat.cast_succ] at *
    nlinarith

private theorem kernel_scalar_full (n e : ℕ) (hn : 1 ≤ n) (he : 1 ≤ e) :
    (∑ k ∈ Finset.Icc 1 n, (1 - (k : ℝ) / n) ^ (e - 1) / n) ≤ 1 / (e : ℝ) := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn0 := ne_of_gt hnpos
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  simp only [Nat.succ_sub_one, Nat.cast_succ]
  apply (le_div_iff₀ (by positivity : 0 < (r : ℝ) + 1)).mpr
  rw [Finset.sum_mul]
  let f : ℕ → ℝ := fun k => -(1 - ((k - 1 : ℕ) : ℝ) / n) ^ (r + 1)
  calc
    _ ≤ ∑ k ∈ Finset.Icc 1 n, (f (k + 1) - f k) := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
      have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
      have hy : 0 ≤ 1 - (k : ℝ) / n := by
        exact sub_nonneg.mpr ((div_le_one hnpos).mpr hkn')
      have hxy : 1 - (k : ℝ) / n ≤ 1 - ((k - 1 : ℕ) : ℝ) / n := by
        rw [Nat.cast_sub hk1, Nat.cast_one]
        apply sub_le_sub_left
        exact div_le_div_of_nonneg_right (by linarith) hnpos.le
      have hp := power_difference_lower r hy hxy
      have hdiff : (1 - ((k - 1 : ℕ) : ℝ) / n) - (1 - (k : ℝ) / n) = 1 / n := by
        rw [Nat.cast_sub hk1, Nat.cast_one]
        ring
      rw [hdiff] at hp
      calc
        _ = ((r : ℝ) + 1) * (1 - (k : ℝ) / n) ^ r * (1 / n) := by ring
        _ ≤ _ := hp
        _ = _ := by simp only [f, Nat.add_sub_cancel]; ring
    _ = 1 := by
      rw [Finset.sum_Icc_sub hn]
      simp [f, hn0]

private theorem kernel_scalar_interval (D W n e : ℕ) (hD : 1 ≤ D) (hW : W ≤ n)
    (he : 1 ≤ e) :
    (∑ k ∈ Finset.Icc D W, (1 - (k : ℝ) / n) ^ (e - 1) / n) ≤ 1 / (e : ℝ) := by
  by_cases hDW : D ≤ W
  · have hn : 1 ≤ n := hD.trans (hDW.trans hW)
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
    calc
      _ ≤ ∑ k ∈ Finset.Icc 1 n, (1 - (k : ℝ) / n) ^ (e - 1) / n := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk
          obtain ⟨hkD, hkW⟩ := Finset.mem_Icc.mp hk
          exact Finset.mem_Icc.mpr ⟨hD.trans hkD, hkW.trans hW⟩
        · intro k hk hnot
          have hkn : (k : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hk).2
          have hbase : 0 ≤ 1 - (k : ℝ) / n :=
            sub_nonneg.mpr ((div_le_one hnpos).mpr hkn)
          exact div_nonneg (pow_nonneg hbase _) hnpos.le
      _ ≤ _ := kernel_scalar_full n e hn he
  · rw [Finset.Icc_eq_empty_of_lt (by omega : W < D), Finset.sum_empty]
    positivity

/-- Discrete integration of the fractional kernel costs at most one reciprocal tag. -/
theorem kernel_integral (A : Finset V → Prop) (X : Finset V) (z : ℝ)
    (D W n : ℕ) (hD : 1 ≤ D) (hW : W ≤ n) (b a t : V) :
    (∑ k ∈ Finset.Icc D W, kernel A X z ((k : ℝ) / n) b a t / k) ≤
      tagCost A X z b a t := by
  by_cases hl : Live A X z b a t
  · have he : 1 ≤ (missing A X b).card := Finset.card_pos.mpr ⟨t, hl.2.1⟩
    simp only [kernel, tagCost, hl, ↓reduceIte]
    calc
      _ = ((link A z b a).card : ℝ) *
          ∑ k ∈ Finset.Icc D W, (1 - (k : ℝ) / n) ^ ((missing A X b).card - 1) / n := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        have hkpos : 0 < (k : ℝ) := by
          exact_mod_cast (hD.trans (Finset.mem_Icc.mp hk).1)
        have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hkpos
        field_simp
      _ ≤ ((link A z b a).card : ℝ) * (1 / (missing A X b).card) :=
        mul_le_mul_of_nonneg_left
          (kernel_scalar_interval D W n (missing A X b).card hD hW he) (by positivity)
      _ = _ := by ring
  · simp [kernel, tagCost, hl]

/-- A logarithmic lower bound for the harmonic mass of a tag interval. -/
theorem harmonic_interval (D W : ℕ) (hD : 1 ≤ D) (hW : D ≤ W) :
    Real.log W - Real.log D - 2 ≤ ∑ U ∈ Finset.Icc D W, (1 : ℝ) / (U + 1) := by
  have hsum : (∑ U ∈ Finset.Icc D W, (1 : ℝ) / (U + 1)) =
      (harmonic (W + 1) : ℝ) - (harmonic D : ℝ) := by
    rw [← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_eq_sub (fun U : ℕ => (1 : ℝ) / (U + 1))
        (show D ≤ W + 1 by omega)]
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_add, Rat.cast_one,
      Rat.cast_natCast, Nat.cast_add, Nat.cast_one, one_div]
  have hWpos : 0 < (W : ℝ) := by exact_mod_cast (hD.trans hW)
  have hlog : Real.log W ≤ (harmonic (W + 1) : ℝ) := by
    calc
      _ ≤ Real.log ((W + 1 + 1 : ℕ) : ℝ) :=
        Real.log_le_log hWpos (by exact_mod_cast (by omega : W ≤ W + 1 + 1))
      _ ≤ _ := log_add_one_le_harmonic (W + 1)
  rw [hsum]
  linarith [harmonic_le_one_add_log D]

end
end Lemmata.SpanningTreeXcLowerBound.Sharp
