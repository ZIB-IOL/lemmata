module

public import Lemmata.MaximumRatioAugmentation.Model

@[expose] public section

/-! Lean 4.35 port of reusable lemmas from `geoscaling-sidecar/lean/GeometricScaling/` (UpperArithmetic.lean and UpperBound.lean).
No previous MRA dimension theorem is imported. -/
namespace Lemmata.MaximumRatioAugmentation
 theorem unit_progress_sum (delta : ℕ → ℝ) (k n : ℕ)
    (hstep : ∀ i < n, delta (k + i + 1) + 1 ≤ delta (k + i)) :
    delta (k + n) + n ≤ delta k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev : delta (k + n) + n ≤ delta k :=
      ih (fun i hi => hstep i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    have hlast := hstep n (Nat.lt_succ_self n)
    push_cast
    simpa [Nat.add_assoc] using (show delta (k + n + 1) + (n + 1 : ℝ) ≤ delta k by linarith)

 theorem exponential_gap_bound (delta : ℕ → ℝ) (D C : ℝ)
    (hD : 1 ≤ D) (hC : 0 ≤ C)
    (hinit : delta 0 ≤ D * C)
    (hstep : ∀ n, delta (n + 1) ≤ (1 - 1 / D) * delta n) (n : ℕ) :
    delta n ≤ D * C * Real.exp (-(n : ℝ) / D) := by
  have hDp : 0 < D := by linarith
  have hq : 0 ≤ 1 - 1 / D := by
    have : 1 / D ≤ 1 := (div_le_one hDp).mpr hD
    linarith
  induction n with
  | zero => simpa using hinit
  | succ n ih =>
    have he : 1 - 1 / D ≤ Real.exp (-1 / D) := by
      simpa only [neg_div, sub_eq_add_neg, add_comm] using
        Real.add_one_le_exp (-(1 / D))
    calc
      delta (n + 1) ≤ (1 - 1 / D) * delta n := hstep n
      _ ≤ (1 - 1 / D) * (D * C * Real.exp (-(n : ℝ) / D)) :=
        mul_le_mul_of_nonneg_left ih hq
      _ ≤ Real.exp (-1 / D) * (D * C * Real.exp (-(n : ℝ) / D)) :=
        mul_le_mul_of_nonneg_right he (by positivity)
      _ = D * C * Real.exp (-(↑(n + 1) : ℝ) / D) := by
        rw [show -(↑(n + 1) : ℝ) / D = -1 / D + -(n : ℝ) / D by push_cast; ring,
          Real.exp_add]
        ring

/-- The precise ceiling-plus-diameter bound, expressed as a real inequality.
For an integral objective C can be its infinity norm. -/
 theorem logarithmic_termination (delta : ℕ → ℝ) (D C : ℝ) (T : ℕ)
    (hD : 1 ≤ D) (hC : 1 ≤ C) (hnonneg : ∀ n, 0 ≤ delta n)
    (hinit : delta 0 ≤ D * C)
    (hcontract : ∀ n, delta (n + 1) ≤ (1 - 1 / D) * delta n)
    (hprogress : ∀ n < T, delta (n + 1) + 1 ≤ delta n) :
    (T : ℝ) ≤ (⌈D * Real.log C⌉₊ : ℝ) + D := by
  let k : ℕ := ⌈D * Real.log C⌉₊
  have hDp : 0 < D := by linarith
  have hCp : 0 < C := by linarith
  have hk : D * Real.log C ≤ (k : ℝ) := Nat.le_ceil _
  have hexp : Real.exp (-(k : ℝ) / D) ≤ Real.exp (-Real.log C) := by
    apply Real.exp_le_exp.mpr
    apply (div_le_iff₀ hDp).mpr
    nlinarith only [hk]
  have hsmall : delta k ≤ D := by
    have hbound := exponential_gap_bound delta D C hD (by linarith) hinit hcontract k
    have hmul := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ D * C)
    rw [Real.exp_neg, Real.exp_log hCp] at hmul
    have heq : D * C * C⁻¹ = D := by field_simp
    rw [heq] at hmul
    exact le_trans hbound hmul
  by_cases hkt : k ≤ T
  · have htail := unit_progress_sum delta k (T-k) (by
      intro i hi
      have hindex : k + i < T := by omega
      simpa [Nat.add_assoc] using hprogress (k+i) hindex)
    have hid : k + (T-k) = T := Nat.add_sub_of_le hkt
    rw [hid] at htail
    have hcast : ((T-k : ℕ) : ℝ) = (T : ℝ) - k := Nat.cast_sub hkt
    rw [hcast] at htail
    have := hnonneg T
    change (T : ℝ) ≤ (k : ℝ) + D
    linarith
  · have hTk : (T : ℝ) < k := by exact_mod_cast (show T < k by omega)
    change (T : ℝ) ≤ (k : ℝ) + D
    linarith




theorem gain_le_dimension_mul_coefficient_bound {m : ℕ} (c : Fin m → ℤ)
    (C : ℝ) (hC : 0 ≤ C) (hc : ∀ i, |(c i : ℝ)| ≤ C) (y x : Vertex m) :
    (gain c y x : ℝ) ≤ m * C := by
  simp only [gain, objective, Int.cast_sub, Int.cast_sum]
  rw [← Finset.sum_sub_distrib]
  calc
    (∑ i : Fin m, (((c i * bit (x i) : ℤ) : ℝ) - ((c i * bit (y i) : ℤ) : ℝ)))
        ≤ ∑ _i : Fin m, C := by
      apply Finset.sum_le_sum
      intro i _
      have hh := abs_le.mp (hc i)
      cases x i <;> cases y i <;> simp [bit] <;> linarith
    _ = m * C := by simp

/-- A coefficient-dependent bound for every valid finite prefix. Gaps are
set to zero after the supplied prefix solely to use the recurrence lemma;
there is no assumption that the last vertex is already optimal. -/
theorem ratio_prefix_coefficient_bound {m : ℕ} (hm : 1 ≤ m)
    (S : Finset (Vertex m)) (c : Fin m → ℤ) (x : ℕ → Vertex m) (T : ℕ)
    (hx0 : x 0 ∈ S) (hsteps : ∀ n < T, RatioMax S c (x n) (x (n + 1)))
    (C : ℝ) (hC : 1 ≤ C) (hc : ∀ i, |(c i : ℝ)| ≤ C) :
    (T : ℝ) ≤ (⌈(m : ℝ) * Real.log C⌉₊ : ℝ) + m := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hmem : ∀ n ≤ T, x n ∈ S := by
    intro n hn
    cases n with
    | zero => exact hx0
    | succ n => exact (hsteps n (by omega)).1
  obtain ⟨opt, hopt, hmax⟩ := S.exists_max_image (objective c) ⟨x 0, hx0⟩
  let delta : ℕ → ℝ := fun n => if n ≤ T then (gain c (x n) opt : ℝ) else 0
  have hnonneg : ∀ n, 0 ≤ delta n := by
    intro n
    dsimp [delta]
    split_ifs with hn
    · have hh := hmax (x n) (hmem n hn)
      change (0 : ℝ) ≤ ((objective c opt - objective c (x n) : ℤ) : ℝ)
      exact_mod_cast sub_nonneg.mpr hh
    · rfl
  have htel : ∀ n < T, delta (n + 1) = delta n - (gain c (x n) (x (n + 1)) : ℝ) := by
    intro n hn
    simp only [delta, if_pos (show n + 1 ≤ T by omega), if_pos (Nat.le_of_lt hn),
      gain, Int.cast_sub]
    ring
  have hq : 0 ≤ 1 - 1 / (m : ℝ) := by
    have hh := (div_le_one hmpos).mpr hmR
    linarith
  have hcontract : ∀ n, delta (n + 1) ≤ (1 - 1 / (m : ℝ)) * delta n := by
    intro n
    by_cases hn : n < T
    · have hr := hsteps n hn
      have hg : 0 < (gain c (x n) (x (n + 1)) : ℝ) := by exact_mod_cast hr.2.1
      have hne : x n ≠ x (n + 1) := by
        intro heq
        have hh := hr.2.1
        simp [gain, heq] at hh
      have hs : (1 : ℝ) ≤ hamming (x n) (x (n + 1)) := by
        exact_mod_cast (hamming_pos hne)
      have hd : (hamming (x n) opt : ℝ) ≤ m := by
        exact_mod_cast hamming_le_dimension (x n) opt
      have hcompare : delta n * (hamming (x n) (x (n + 1)) : ℝ) ≤
          (gain c (x n) (x (n + 1)) : ℝ) * (hamming (x n) opt : ℝ) := by
        dsimp [delta]
        rw [if_pos (Nat.le_of_lt hn)]
        exact_mod_cast hr.2.2 opt hopt
      rw [htel n hn]
      exact gap_contraction _ _ _ _ _ (hnonneg n) (le_of_lt hg) hs hd hmpos hcompare
    · have hn1 : ¬n + 1 ≤ T := by omega
      have hd1 : delta (n + 1) = 0 := by simp [delta, hn1]
      rw [hd1]
      exact mul_nonneg hq (hnonneg n)
  have hprogress : ∀ n < T, delta (n + 1) + 1 ≤ delta n := by
    intro n hn
    have hgI : (1 : ℤ) ≤ gain c (x n) (x (n + 1)) := (hsteps n hn).2.1
    have hgR : (1 : ℝ) ≤ (gain c (x n) (x (n + 1)) : ℝ) := by exact_mod_cast hgI
    rw [htel n hn]
    linarith
  apply logarithmic_termination delta m C T hmR hC hnonneg _ hcontract hprogress
  simpa [delta] using gain_le_dimension_mul_coefficient_bound c C (by linarith) hc (x 0) opt

end Lemmata.MaximumRatioAugmentation
