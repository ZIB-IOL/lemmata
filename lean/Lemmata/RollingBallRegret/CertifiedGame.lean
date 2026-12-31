module

public import Lemmata.RollingBallRegret.Rates
public import Mathlib.Tactic

/-! The adaptive game with the manuscript's certification event for
both information models. A bound is a function of the evaluation radius.
The learner is chosen once for the whole function. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Rates
open MeasureTheory Minimax
variable {T m n : ℕ} {D L r : ℝ} {S : Type} [MeasurableSpace S]
  {bound : ℝ → ℝ}
  {radius : Option ℝ} {unique : Bool}

def Matches (radius : Option ℝ) (r : ℝ) := radius = none ∨ radius = some r

def Promised {a : Space n} (unique : Bool) (C : Body a D r) : Prop :=
  unique = true → Unknown.UniqueMin C

/-- All comparison bodies and selectors are quantified inside the
almost-sure event. The exceptional set can depend on the interaction. -/
def CertifiedOn {a : Space n} (radius : Option ℝ) (unique : Bool)
    (μ : Measure S) (A : RandomStrategy S n m) (e : AdaptiveInstance n m T D L r a) : Prop :=
  ∀ᵐ s ∂μ, ∀ t < T, ∀ b : ℝ, 0 < b → Matches radius b →
      ∀ B : Body a D b, Promised unique B → ∀ F : Oracle B,
      (A.policy s).Consistent F (e.trace (A.policy s)) (t+1) →
        (e.run (A.policy s) t).play ∈ B.carrier

def Certifies (radius : Option ℝ) (unique : Bool) (T : ℕ) (D L : ℝ)
    (μ : Measure S) (A : RandomStrategy S n m) (a : Space n) : Prop :=
  ∀ r : ℝ, 0 < r → Matches radius r → ∀ e : AdaptiveInstance n m T D L r a,
    Promised unique e.body → CertifiedOn radius unique μ A e

def Plays (radius : Option ℝ) (unique : Bool) (T : ℕ) (D L : ℝ)
    (μ : Measure S) (A : RandomStrategy S n m) (bound : ℝ → ℝ) (a : Space n := 0) : Prop :=
  ∀ r : ℝ, 0 < r → Matches radius r → ∀ e : AdaptiveInstance n m T D L r a,
    Promised unique e.body →
    CertifiedOn radius unique μ A e ∧
    (2*r ≤ D → UpperExpectationLE μ (fun s => e.regret (A.policy s)) (bound r))

def Attainable (radius : Option ℝ) (unique : Bool) (T m : ℕ) (D L : ℝ)
    (bound : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ (S : Type) (ms : MeasurableSpace S) (μ : @Measure S ms),
    IsProbabilityMeasure μ ∧ ∃ A : @RandomStrategy S ms n m, Plays radius unique T D L μ A bound

def fixed (P : Strategy (Space n) m) : RandomStrategy Unit n m :=
  ⟨fun _ => P, fun t j => (P.measurable_query t j).comp measurable_snd,
    fun t => (P.measurable_play t).comp measurable_snd⟩

theorem fixed_plays {P : Strategy (Space n) m}
    (cert : ∀ b : ℝ, 0 < b → Matches radius b → P.Certified 0 D b)
    (reg : ∀ r : ℝ, 0 < r → Matches radius r → 2*r ≤ D → P.Guarantees 0 D L r T (bound r)) :
    ∀ u, Plays radius u T D L (Measure.dirac ()) (fixed P) bound := by
  intro u r hr h e _
  constructor
  · apply Filter.Eventually.of_forall
    intro s t _ b hb h' B _ F eq
    rw [AdaptiveInstance.play_position]
    exact cert b hb h' B F _ t eq
  intro hd ε he
  refine ⟨fun _ => e.regret P,integrable_const _, Filter.Eventually.of_forall (fun _ => le_rfl),?_⟩
  simpa using (e.regret_bound P (cert r hr h) (reg r hr h hd)).trans (le_add_of_nonneg_right he.le)

/-- One seed law and policy before both the radius and the optional
uniqueness promise. The seed can be ignored. -/
theorem simultaneous (ht : 0 < T) (hm : 0 < m) (hD : 0 < D) (hL : 0 < L)
    (hn : 0 < n) :
    ∃ A : RandomStrategy Unit n m, ∀ u, Plays none u T D L (Measure.dirac ()) A
      (fun r => 64000000000 * formula .unknown T m D L r) := by
  obtain ⟨P,hp,reg⟩ := (strategies T m ht hm D L hD hL n hn 0).2
  exact ⟨fixed P, fixed_plays (fun b hb _ => hp b hb) (fun r hr _ => reg r hr)⟩

theorem Attainable.known (h : Attainable (some r) unique T m D L bound)
    (hr : 0 < r) (hd : 2*r ≤ D) : Known.Achievable T m D L r (bound r) := by
  intro n hn
  obtain ⟨S,ms,μ,hμ,A,ok⟩ := h n hn
  refine ⟨S,ms,μ,hμ,A,?_⟩
  intro e he
  obtain ⟨cert,reg⟩ := ok r hr (Or.inr rfl) e (fun _ => he)
  refine ⟨?_,reg hd⟩
  intro t ht
  filter_upwards [cert] with s hs
  exact hs t ht r hr (Or.inr rfl) e.body (fun _ => he) e.oracle (e.consistent _ _)

theorem Attainable.unknown (h : Attainable none unique T m D L bound)
    (hr : 0 < r) (hd : 2*r ≤ D) : Unknown.Unique.Achievable T m D L r (bound r) := by
  intro n hn
  obtain ⟨S,ms,μ,hμ,A,ok⟩ := h n hn
  refine ⟨S,ms,μ,hμ,A,?_,fun e he => (ok r hr (Or.inl rfl) e (fun _ => he)).2 hd⟩
  intro a ha e he t ht
  filter_upwards [(ok a ha (Or.inl rfl) e (fun _ => he)).1] with s hs b hb B hB F eq
  exact hs t ht b hb (Or.inl rfl) B (fun _ => hB) F eq

theorem Attainable.ordinary (h : Attainable none false T m D L bound)
    (hr : 0 < r) (hd : 2*r ≤ D) : Unknown.Achievable T m D L r (bound r) := by
  intro n hn
  obtain ⟨S,ms,μ,hμ,A,ok⟩ := h n hn
  refine ⟨S,ms,μ,hμ,A,?_,fun e => (ok r hr (Or.inl rfl) e (by simp [Promised])).2 hd⟩
  intro a ha e t ht
  filter_upwards [(ok a ha (Or.inl rfl) e (by simp [Promised])).1] with s hs b hb B F eq
  exact hs t ht b hb (Or.inl rfl) B (by simp [Promised]) F eq

end Lemmata.RollingBallRegret.Rates
