module

public import Lemmata.RollingBallRegret.Unknown.Lens
public import Lemmata.RollingBallRegret.Unknown.Baseline
public import Mathlib.Tactic

/-! Known-radius lower laws use the original linear game. For a lower
bound it suffices to assume almost sure feasibility separately on each
promised linear instance, with no common null set across bodies. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Known
open Minimax MeasureTheory Finset
open Unknown (UniqueMin MaximumRadius)
variable {n T m : ℕ} {D L r b : ℝ} {S : Type} [MeasurableSpace S]
  {μ : Measure S} {A : RandomStrategy S n m}

def Feasible (μ : Measure S) (A : RandomStrategy S n m) (T : ℕ) (D L r : ℝ) : Prop :=
  ∀ e : Instance n T D L r, UniqueMin e.body → ∀ t < T,
    ∀ᵐ s ∂μ, e.play (A.policy s) t ∈ e.body.carrier

def Exact (e : Instance n T D L r) :=
  UniqueMin e.body ∧ Metric.diam e.body.carrier = D ∧ MaximumRadius e.body

def LowerAt (T m : ℕ) (D L r b : ℝ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (E : I → Instance n T D L r),
    (∀ i, Exact (E i)) ∧ ∀ (S : Type) (ms : MeasurableSpace S) (μ : @Measure S ms)
      [IsProbabilityMeasure μ] (A : @RandomStrategy S ms n m), Feasible μ A T D L r →
        (Fintype.card I : ℝ) * b ≤ ∑ i, expected μ A (E i)

theorem LowerAt.mono {a : ℝ} (h : LowerAt T m D L r b) (ha : a ≤ b) :
    LowerAt T m D L r a := by
  obtain ⟨n,hn,I,fi,ne,E,geom,avg⟩ := h
  exact ⟨n,hn,I,fi,ne,E,geom,fun S ms μ prob A cert =>
    (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)).trans (avg S ms μ A cert)⟩

theorem Feasible.integrable [IsProbabilityMeasure μ] (h : Feasible μ A T D L r)
    (e : Instance n T D L r) (he : UniqueMin e.body) :
    Integrable (fun s => e.regret (A.policy s)) μ := by
  have hh := (Unknown.linear e).integrable_of_feasible (μ := μ) (A := A)
    (by rw [Unknown.linear_game]; simpa only [Instance.embedded_play, Unknown.linear] using h e he)
  simpa only [Unknown.linear_game, Instance.embedded_regret] using hh

theorem baseline (m : ℕ) (ht : 0 < T) (hL : 0 ≤ L) (hr : 0 < r) (hd : 2*r ≤ D) :
    LowerAt T m D L r (L*D*Real.sqrt T/(2*Real.sqrt 3)) := by
  let O := (Unknown.Lens.body hd hr.le).oracle_nonempty.some
  have unique := Unknown.Lens.unique hd hr.le
  let E := signInstance O (unique.measurable O) hL (T := T)
  refine ⟨2,by decide, Signs.Word T,inferInstance,inferInstance,E,
    fun _ => ⟨unique,Unknown.Lens.diameter hd hr.le,Unknown.Lens.maximum hd hr.le⟩,?_⟩
  intro S ms μ prob A cert
  have hi := fun i => cert.integrable (E i) unique
  have h := integral_mono_ae (μ := μ) (integrable_const _) (integrable_finsetSum _ (fun i _ => hi i))
    (Filter.Eventually.of_forall fun s => sign_average O (unique.measurable O)
      (by linarith) (Unknown.Lens.extremes hd hr.le) hL ht (A.policy s))
  rw [integral_finsetSum _ (fun i _ => hi i)] at h
  simpa only [expected, integral_const, probReal_univ, one_smul] using h

end Lemmata.RollingBallRegret.Known
