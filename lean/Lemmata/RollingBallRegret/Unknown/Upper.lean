module

public import Lemmata.RollingBallRegret.Unknown.Path
public import Mathlib.Tactic

/-! The unknown-radius upper theorem. All choices of parameters and
workers precede the choice of admitted radius, body and fixed oracle. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
variable {n m T : ℕ} {D L : ℝ} {U : Units T m} {G : Grid U}

theorem ListRule.correct (A : ListRule G n) (P : Plan G) (a : Space n)
    (f : Fits U A.D A.b) : A.recipe.Correct P a A.D A.b := by
  refine ⟨fun X _ hs => A.safe X hs, ?_⟩
  intro C O X z g t ht hg ho hb hq hr
  have hc : X.1 ∈ C.core := by
    rw [ho]
    have h := (O.core_reply C f.nonneg (q := -A.v₀) (by simp [A.unit])).1
    rw [smul_neg, ← sub_eq_add_neg] at h
    exact h
  have hv : A.Valid O X := ⟨f,hc,hr⟩
  obtain ⟨hu,hs⟩ := A.face_support O f X hc hr
  exact ⟨hu,hs,hv.path ht hg hb hq,fun _ h => A.mixture X h⟩

/-- Single-guess phase including the zero guess and the empty suffix. -/
theorem phase_bound (a : Space n) (D : ℝ) (hL : 0 < L) (hm : 0 < m) (hc : m ≤ T) :
    PhaseBound a D L 4000000000 T m := by
  intro b hb
  obtain ⟨U,f⟩ := fits_exists hm hc hL hb
  obtain ⟨G⟩ := grid_exists U
  obtain ⟨P⟩ := plan_exists G
  rcases le_or_gt T (3 * P.calendar.N) with h | h
  · exact ⟨Strategy.anchor a _, fun _ _ _ _ => rfl, fun _ _ => Strategy.anchor_certified,
      short_phase P f hL h⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨Strategy.anchor a _, fun _ _ _ _ => rfl, fun _ _ => Strategy.anchor_certified, ?_⟩
    intro C O ω _ _ u _
    have hD : 0 ≤ D := by linarith [f.width, f.nonneg]
    have hbase : 0 ≤ baseline D L T := by unfold baseline; positivity
    have hr := hbase.trans (baseline_le hL U.ht U.hm f.nonneg (by linarith [f.width]))
    simp only [Strategy.position_anchor, Subsingleton.elim u a, sub_self, inner_zero_right, Finset.sum_const_zero]
    positivity
  let A : ListRule G n := ⟨D,b,firstDirection hn,norm_firstDirection hn⟩
  exact P.worker_strategy hn f hL h (Recipe.hasWorker f hL (A.correct P a f))

/-- One deterministic measurable strategy. It is certified at every positive
radius and meets the rate simultaneously for every admitted radius. -/
theorem upper (a : Space n) (hD : 0 < D) (hL : 0 < L) (ht : 0 < T) (hm : 0 < m) :
    ∃ A : Strategy (Space n) m, (∀ r : ℝ, 0 < r → A.Certified a D r) ∧
      ∀ r : ℝ, 0 < r → 2 * r ≤ D →
        A.Guarantees a D L r T (64000000000 * rate D L T m r) := by
  have hp := phase_bound a D hL (lt_min hm ht) (min_le_right ..)
  simpa only [show (16 : ℝ) * 4000000000 = 64000000000 by norm_num] using
    upper_of_phase hD hL ht hm (by norm_num) hp

/-- The preprint formula, with the second term zero at the ball endpoint. -/
theorem upper_explicit (a : Space n) (hD : 0 < D) (hL : 0 < L) (ht : 0 < T) (hm : 0 < m) :
    ∃ A : Strategy (Space n) m, (∀ r : ℝ, 0 < r → A.Certified a D r) ∧
      ∀ r : ℝ, 0 < r → 2 * r ≤ D →
        A.Guarantees a D L r T (64000000000 * (L * (D * Real.sqrt T +
          (D - 2 * r) ^ 2 / r * Real.sqrt ((T : ℝ) / m) *
          Real.log (1 + r / (D - 2 * r) * ((m : ℝ) * T) ^ (1 / 4 : ℝ))))) := by
  obtain ⟨A,hc,h⟩ := upper a hD hL ht hm
  refine ⟨A,hc,fun r hr hd => ?_⟩
  rw [← rate_eq ht hm hr hd]
  exact h r hr hd

end Lemmata.RollingBallRegret.Unknown
