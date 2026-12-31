module

public import Lemmata.RollingBallRegret.Unknown.Lens
public import Lemmata.RollingBallRegret.Unknown.UniquePrefix
public import Lemmata.RollingBallRegret.Unknown.Baseline
public import Mathlib.Tactic

/-! Uniform finite laws for the unique-minimizer class, and the planar baseline. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown.Unique
open MeasureTheory Minimax Finset
variable {n T m : ℕ} {D L r b : ℝ} {I : Type} [Fintype I] {E : I → Oblivious n T D L r}

/-- The learner is only required to certify against promised bodies.
Every instance in the law has both geometric parameters exact. -/
def Hard (E : I → Oblivious n T D L r) (m : ℕ) (b : ℝ) : Prop :=
  (∀ i, (E i).Exact ∧ UniqueMin (E i).body) ∧
  ∀ (S : Type) (ms : MeasurableSpace S) (μ : @Measure S ms) [IsProbabilityMeasure μ]
    (A : @RandomStrategy S ms n m), CertifiedAE μ A T D L →
      (Fintype.card I : ℝ) * b ≤ ∑ i, (E i).expected μ A

def LowerAt (T m : ℕ) (D L r : ℝ) (dim : ℕ) (b : ℝ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ n ≤ dim ∧ ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I)
    (E : I → Oblivious n T D L r), Hard E m b

theorem hard_of_hull (hr : 0 < r) (geom : ∀ i, (E i).Exact ∧ UniqueMin (E i).body)
    (avg : ∀ P : Strategy (Space n) m,
      (∀ i, ∀ t < T, (((E i).game m).run P t).play ∈
        hull 0 (prefixReply (((E i).game m).trace P) (t + 1))) →
      (Fintype.card I : ℝ) * b ≤ ∑ i, ((E i).game m).regret P) : Hard E m b := by
  refine ⟨geom, ?_⟩
  intro S ms μ prob A cert
  exact expected_of_hull (ae_all_iff.mpr fun i => cert.hull_mem hr (E i) (geom i).2) avg

theorem Hard.fixed [Nonempty I] (hard : Hard E m b) {S : Type} [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ] {A : RandomStrategy S n m}
    (cert : CertifiedAE μ A T D L) : ∃ i, b ≤ (E i).expected μ A := by
  by_contra! h
  have below := sum_lt_sum_of_nonempty (s := (univ : Finset I)) univ_nonempty (fun i _ => h i)
  simp only [sum_const, card_univ, nsmul_eq_mul] at below
  exact (hard.2 S _ μ A cert).not_gt below

theorem LowerAt.mono {d d' : ℕ} {b' : ℝ} (h : LowerAt T m D L r d b)
    (hd : d ≤ d') (hb : b' ≤ b) : LowerAt T m D L r d' b' := by
  obtain ⟨n, hn, hd₀, I, fi, ne, E, geom, hard⟩ := h
  exact ⟨n, hn, hd₀.trans hd, I, fi, ne, E, geom, fun S ms μ prob A cert =>
    (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans (hard S ms μ A cert)⟩

/-- One selector independently of all signs, horizons and call budgets. -/
noncomputable def lens (hd : 2 * r ≤ D) (hr : 0 ≤ r) (hL : 0 ≤ L)
    (w : Signs.Word T) : Oblivious 2 T D L r :=
  let O := (Lens.body hd hr).oracle_nonempty.some
  linear (signInstance O ((Lens.unique hd hr).measurable O) hL w)

theorem lens_hard (m : ℕ) (ht : 0 < T) (hL : 0 ≤ L) (hr : 0 < r) (hd : 2 * r ≤ D) :
    Hard (I := Signs.Word T) (lens hd hr.le hL) m (baseline D L T / (2 * Real.sqrt 3)) := by
  refine hard_of_hull hr ?_ ?_
  · intro w
    exact ⟨⟨Lens.diameter hd hr.le, Lens.maximum hd hr.le⟩, Lens.unique hd hr.le⟩
  intro P _
  simp only [lens, linear_game, Instance.embedded_regret, baseline, ← mul_assoc]
  let O := (Lens.body hd hr.le).oracle_nonempty.some
  exact sign_average O ((Lens.unique hd hr.le).measurable O) (by linarith)
    (Lens.extremes hd hr.le) hL ht P

theorem baseline_lower (m : ℕ) (ht : 0 < T) (hL : 0 ≤ L) (hr : 0 < r) (hd : 2 * r ≤ D) :
    LowerAt T m D L r 2 (baseline D L T / (2 * Real.sqrt 3)) :=
  ⟨2, by decide, le_rfl, Signs.Word T, inferInstance, inferInstance, _,
    lens_hard m ht hL hr hd⟩

theorem lower_ball (m : ℕ) (ht : 0 < T) (hL : 0 ≤ L) (hD : 0 < D) :
    LowerAt T m D L (D / 2) 2 (rate D L T m (D / 2) / (2 * Real.sqrt 3)) := by
  rw [rate_ball]
  exact baseline_lower m ht hL (by positivity) (by linarith)

end Lemmata.RollingBallRegret.Unknown.Unique
