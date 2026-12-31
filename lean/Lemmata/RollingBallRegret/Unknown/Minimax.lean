module

public import Lemmata.RollingBallRegret.Unknown.Lower
public import Lemmata.RollingBallRegret.Unknown.Upper
public import Mathlib.Tactic

/-! Dimension-uniform minimax regret for certified randomized strategies.
Certification tests every compatible positive radius on every adaptive
interaction. The regret supremum is evaluated at the specified radius. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open MeasureTheory Minimax
variable {n T m : ℕ} {D L r b : ℝ} {S : Type} [MeasurableSpace S]
  {μ : Measure S} {A : RandomStrategy S n m}

def AdaptiveCertifiedAE (μ : Measure S) (A : RandomStrategy S n m) (T : ℕ) (D L : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ (e : AdaptiveInstance n m T D L r) (t : ℕ), t < T →
    ∀ᵐ s ∂μ, ∀ b : ℝ, 0 < b → ∀ (B : Body (0 : Space n) D b) (F : Oracle B),
      (A.policy s).Consistent F (e.trace (A.policy s)) (t + 1) →
        (e.run (A.policy s) t).play ∈ B.carrier

theorem AdaptiveCertifiedAE.oblivious (h : AdaptiveCertifiedAE μ A T D L) :
    CertifiedAE μ A T D L :=
  fun r hr e => h r hr (e.game m)

def Achievable (T m : ℕ) (D L r b : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ (S : Type) (ms : MeasurableSpace S) (μ : @Measure S ms),
    IsProbabilityMeasure μ ∧ ∃ A : @RandomStrategy S ms n m, AdaptiveCertifiedAE μ A T D L ∧
      ∀ e : AdaptiveInstance n m T D L r, UpperExpectationLE μ (fun s => e.regret (A.policy s)) b

noncomputable def minimaxValue (T m : ℕ) (D L r : ℝ) :=
  sInf {b : ℝ | Unknown.Achievable T m D L r b}

theorem achievable_upper (ht : 0 < T) (hm : 0 < m) (hL : 0 < L)
    (hr : 0 < r) (hd : 2 * r ≤ D) :
    Unknown.Achievable T m D L r (64000000000 * Unknown.rate D L T m r) := by
  intro n _
  obtain ⟨P, cert, guar⟩ := upper (0 : Space n) (by linarith : 0 < D) hL ht hm
  let A : RandomStrategy Unit n m :=
    ⟨fun _ => P, fun t j => (P.measurable_query t j).comp measurable_snd,
      fun t => (P.measurable_play t).comp measurable_snd⟩
  refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance, A, ?_, ?_⟩
  · intro a _ e t _
    apply Filter.Eventually.of_forall
    intro s b hb B F hF
    rw [AdaptiveInstance.play_position]
    exact cert b hb B F _ t hF
  intro e ε he
  refine ⟨fun _ => e.regret P, integrable_const _, Filter.Eventually.of_forall (fun _ => le_rfl), ?_⟩
  simpa using (e.regret_bound P (cert r hr) (guar r hr hd)).trans (le_add_of_nonneg_right he.le)

theorem LowerAt.le_achievable {d : ℕ} {a : ℝ} (law : LowerAt T m D L r d a)
    (hr : 0 < r) (ach : Unknown.Achievable T m D L r b) : a ≤ b := by
  obtain ⟨n, hn, _, I, fi, ne, E, hard⟩ := law
  obtain ⟨S, ms, μ, prob, A, cert, bound⟩ := ach n hn
  obtain ⟨i, hi⟩ := hard.fixed cert.oblivious
  exact hi.trans ((upperExpectationLE_iff ((E i).integrable cert.oblivious hr)).mp
    (bound ((E i).game m)))

theorem two_sided_minimax :
    ∃ c : ℝ, 0 < c ∧ ∀ T m : ℕ, 0 < T → 0 < m → ∀ D L r : ℝ,
      0 < L → 0 < r → 2 * r ≤ D →
      c * Unknown.rate D L T m r ≤ minimaxValue T m D L r ∧
      minimaxValue T m D L r ≤ 64000000000 * Unknown.rate D L T m r := by
  obtain ⟨c, hc, _, law⟩ := lower
  refine ⟨c, hc, ?_⟩
  intro T m ht hm D L r hL hr hd
  have up := Unknown.achievable_upper ht hm hL hr hd
  have lo := law T m ht hm D L r hL hr hd
  exact ⟨le_csInf ⟨_, up⟩ (fun _ h => lo.le_achievable hr h),
    csInf_le ⟨_, fun _ h => lo.le_achievable hr h⟩ up⟩

end Lemmata.RollingBallRegret.Unknown
