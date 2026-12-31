module

public import Lemmata.RollingBallRegret.Known.Lower
public import Mathlib.Tactic

/-! Known-radius minimax bounds under the unique-minimizer promise.
See `Known.lower_explicit` for the finite law and `Known.two_sided_minimax`
for the adaptive convex game. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Known
open Minimax MeasureTheory Finset
variable {T m : ℕ} {D L r b : ℝ}

/-- The radius is public. Feasibility is required on every adaptive
interaction in the promised class, with a separate null set allowed
for each instance. -/
def Achievable (T m : ℕ) (D L r b : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ (S : Type) (ms : MeasurableSpace S) (μ : @Measure S ms),
    IsProbabilityMeasure μ ∧ ∃ A : @RandomStrategy S ms n m,
      ∀ e : AdaptiveInstance n m T D L r, Unknown.UniqueMin e.body →
        (∀ t < T, ∀ᵐ s ∂μ, (e.run (A.policy s) t).play ∈ e.body.carrier) ∧
          UpperExpectationLE μ (fun s => e.regret (A.policy s)) b

noncomputable def minimaxValue (T m : ℕ) (D L r : ℝ) :=
  sInf {b : ℝ | Known.Achievable T m D L r b}

theorem LowerAt.le_achievable {a : ℝ} (law : LowerAt T m D L r a)
    (ach : Known.Achievable T m D L r b) : a ≤ b := by
  obtain ⟨n,hn,I,fi,ne,E,geom,avg⟩ := law
  obtain ⟨S,ms,μ,prob,A,h⟩ := ach n hn
  have hf : Feasible μ A T D L r := by
    intro e he t ht
    filter_upwards [(h (e.adaptive m) he).1 t ht] with s hs
    change ((e.adaptive m).run (A.policy s) t).play ∈ e.body.carrier at hs
    rwa [e.embedded_play] at hs
  have bound (i : I) : expected μ A (E i) ≤ b := by
    have ub := (h ((E i).adaptive m) (geom i).1).2
    simp_rw [(E i).embedded_regret] at ub
    exact (upperExpectationLE_iff (hf.integrable (E i) (geom i).1)).mp ub
  have le := (avg S ms μ A hf).trans (sum_le_sum (fun i _ => bound i))
  rw [sum_const,card_univ,nsmul_eq_mul] at le
  exact le_of_mul_le_mul_left le (by exact_mod_cast Fintype.card_pos (α := I))

theorem two_sided_minimax :
    ∃ c : ℝ, 0 < c ∧ ∀ T m : ℕ, 0 < T → 0 < m → ∀ D L r : ℝ,
      0 < L → 0 < r → 2*r ≤ D →
      c * rate D L r T m ≤ minimaxValue T m D L r ∧
      minimaxValue T m D L r ≤ 72 * rate D L r T m := by
  obtain ⟨c,hc,law⟩ := lower
  refine ⟨c,hc,?_⟩
  intro T m ht hm D L r hL hr hd
  have up : Known.Achievable T m D L r (72 * rate D L r T m) := by
    intro n hn
    obtain ⟨S,ms,μ,prob,A,h⟩ := adaptive_achievable_upper ht hm hL hr hd n hn
    exact ⟨S,ms,μ,prob,A,fun e _ => h e⟩
  have lo := law T m ht hm D L r hL hr hd
  exact ⟨le_csInf ⟨_,up⟩ (fun _ h => lo.le_achievable h),
    csInf_le ⟨_,fun _ h => lo.le_achievable h⟩ up⟩

end Lemmata.RollingBallRegret.Known
