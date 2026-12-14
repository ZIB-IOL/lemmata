module

public import Lemmata.MaximumRatioAugmentation.PaperClaims
public import Lemmata.MaximumRatioAugmentation.UniqueProducts
public import Lemmata.MaximumRatioAugmentation.EdgeTransfer

@[expose] public section

namespace Lemmata.MaximumRatioAugmentation

-- DOCS_BEGIN_MAIN
theorem productPrefixes : type_of% (@unique_product_prefix) := @unique_product_prefix
theorem largeLower : type_of% (@Arithmetic.lower_large) := @Arithmetic.lower_large
theorem printedHalf : type_of% (@Arithmetic.printed_half) := @Arithmetic.printed_half
/-- The strict all-ties bound in the paper's unrestricted binary model. -/
theorem allTiesLower (n : ℕ) (hn : 1 ≤ n) :
    ∃ (S : Finset (Vertex n)) (d : Fin n → ℤ) (x : ℕ → Vertex n) (T : ℕ),
      d ≠ 0 ∧ ForcedRatioRun S d x T ∧ ∀ (y : ℕ → Vertex n) (N : ℕ),
        y 0 = x 0 → (∀ i < N, RealStep S (fun j => (d j : ℝ)) (y i) (y (i+1))) →
        (∀ z ∈ S, value (fun j => (d j : ℝ)) z ≤ value (fun j => (d j : ℝ)) (y N)) →
        (n : ℝ) * Real.sqrt n / 128 < N := by
  obtain ⟨S, d, x, T, run, lower⟩ := Arithmetic.lower_all_dimensions n hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have pos := mul_pos hnR (Real.sqrt_pos.mpr hnR)
  have hT : 0 < T := by
    exact_mod_cast (show 0 < (T : ℝ) by linarith only [pos, lower])
  have nz : d ≠ 0 := by
    intro eq
    have step := (run.2.2.1 0 hT).2.1
    simp [eq, gain, objective] at step
  refine ⟨S, d, x, T, nz, run, ?_⟩
  intro y N start steps last
  have count := run.length_le_of_terminal_run y N start
    (fun i hi => real_step_int_iff.mp (steps i hi)) (by simpa using last)
  calc _ < (n : ℝ) * Real.sqrt n / 86 := by linarith only [pos]
       _ ≤ T := lower
       _ ≤ _ := by exact_mod_cast count

theorem exactUpper : type_of% (@upper_all_ties) := @upper_all_ties
theorem coefficientBudget : type_of% (@coefficient_budget_run) := @coefficient_budget_run

/-- The printed grid bounds for unrestricted feasible sets, with `κ ≤ n`. -/
theorem gridBounds {n k κ : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hκ : κ ≤ n) :
    (n : ℝ) * Real.sqrt n / 86 < Grid.A n k ∧
    (Grid.A n k : ℝ) ≤ 3 * (n*k : ℕ)^2 * Real.log (n*k : ℕ) / 2 ∧
    (n : ℝ) * Real.sqrt κ / 86 < Grid.Aκ n k κ ∧
    (Grid.Aκ n k κ : ℝ) ≤ (⌈(n*k : ℕ) * (κ : ℝ) * Real.log 2⌉₊ : ℝ) + (n*k : ℕ) := by
  obtain ⟨hDim, hBudget⟩ := Grid.three_extrema_eq hn hk κ
  simpa only [hDim, hBudget] using Grid.three_grid_bounds hn hk hκ
theorem weakReplay : type_of% (@Approx.exact_to_weak) := @Approx.exact_to_weak
theorem weakUpper : type_of% (@Approx.weak_upper_printed) := @Approx.weak_upper_printed
-- DOCS_END_MAIN

end Lemmata.MaximumRatioAugmentation
