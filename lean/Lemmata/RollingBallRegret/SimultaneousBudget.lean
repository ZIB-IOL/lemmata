module

public import Lemmata.RollingBallRegret.CertifiedRates
public import Mathlib.Tactic

/-! The budget threshold with a single policy for all ratios.
The function of the ratio in the guarantee is not a learner input. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Rates
open MeasureTheory Minimax Real Unknown
variable {T m n : ℕ} {D L r : ℝ} {S : Type} [MeasurableSpace S]
  {μ : Measure S} {A : RandomStrategy S n m} {u : Bool}

theorem Plays.mono {f g : ℝ → ℝ} (h : Plays none u T D L μ A f)
    (le : ∀ r : ℝ, 0 < r → 2*r ≤ D → f r ≤ g r) :
    Plays none u T D L μ A g := by
  intro r hr hm e he
  obtain ⟨cert,reg⟩ := h r hr hm e he
  refine ⟨cert,?_⟩
  intro hd ε hε
  obtain ⟨w,hw,maj,ub⟩ := reg hd ε hε
  exact ⟨w,hw,maj,ub.trans (add_le_add (le r hr hd) le_rfl)⟩

theorem certified_bounds (u : Bool) : RateBounds (certifiedValue .unknown u) := by
  obtain ⟨c,hc,h⟩ := certified_sharp .unknown u
  refine ⟨c,hc,?_⟩
  intro T m ht hm D L r hL hr hd
  rw [← unknown_eq ht hm hr hd]
  exact h T m ht hm D L r hL hr hd

def UniformSqrt (calls : ℕ → ℕ) (u : Bool) : Prop :=
  ∃ K : ℝ → ℝ, (∀ ρ, 0 < K ρ) ∧ ∀ T, 0 < T → ∀ D L : ℝ, 0 < D → 0 < L →
    Attainable none u T (calls T) D L (fun r => K (r/D) * baseline D L T)

def Enough (calls : ℕ → ℕ) :=
  ∃ B : ℝ, 0 < B ∧ ∀ T : ℕ, 0 < T → log (2*T)^2 ≤ B * calls T

variable {calls : ℕ → ℕ}

/-- Necessity follows already by evaluating a guaranteed curve at one
interior ratio. The learner in this direction may be randomized. -/
theorem UniformSqrt.necessary (h : UniformSqrt calls u)
    (hm : ∀ T, 0 < T → 0 < calls T) : Enough calls := by
  obtain ⟨K,hK,upper⟩ := h
  have cmp := certified_bounds u
  apply (cmp.sqrt_regret_iff (ρ := 1/4) (by norm_num) (by norm_num) calls hm).mp
  refine ⟨K (1/4),hK _,?_⟩
  intro T ht D L hD hL
  let r := 1/4 * D
  have hr : 0 < r := by unfold r; positivity
  have hd : 2*r ≤ D := by unfold r; linarith
  obtain ⟨_,c,_,_,_,law⟩ := laws
  have lower := (law T _ ht (hm T ht) D L r hL hr hd).2
  apply csInf_le
  · refine ⟨c * formula .unknown T (calls T) D L r,?_⟩
    rintro _ ⟨f,hf,rfl⟩
    exact lower.le_achievable hr (Attainable.unknown hf hr hd)
  exact ⟨_,upper T ht D L hD hL,by simp [mul_div_cancel_right₀ _ hD.ne']⟩

theorem Enough.ratio (en : Enough calls) (hm : ∀ T, 0 < T → 0 < calls T) (ρ : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ T, 0 < T → ∀ D L : ℝ, 0 < D → 0 < L → 0 < ρ → 2*ρ ≤ 1 →
      formula .unknown T (calls T) D L (ρ*D) ≤ B * baseline D L T := by
  by_cases valid : 0 < ρ ∧ 2*ρ ≤ 1
  case neg => exact ⟨1,one_pos,fun _ _ _ _ _ _ hp hd => (valid ⟨hp,hd⟩).elim⟩
  obtain ⟨hp,hd⟩ := valid
  rcases hd.eq_or_lt with he|hl
  · refine ⟨1,one_pos,?_⟩
    intro T ht D L hD _ _ _
    have eq : ρ*D = D/2 := by rw [show ρ = 1/2 by linarith]; ring
    rw [eq,unknown_eq ht (hm T ht) (by positivity) (by linarith),rate_ball,one_mul]
  obtain ⟨B,hB,h⟩ := ((certified_bounds false).sqrt_regret_iff hp hl calls hm).mpr en
  obtain ⟨k,hk,low⟩ := certified_sharp .unknown false
  refine ⟨B/k,by positivity,?_⟩
  intro T ht D L hD hL _ _
  have bound := (low T _ ht (hm T ht) D L (ρ*D) hL (by positivity) (by nlinarith)).1
  rw [div_mul_eq_mul_div,le_div_iff₀' hk]
  exact bound.trans (h T ht D L hD hL)

/-- A single deterministic policy in the randomized interface, before
the uniqueness promise, all actual radii and all interactions. -/
theorem Enough.simultaneous (en : Enough calls) (hm : ∀ T, 0 < T → 0 < calls T) :
    ∃ K : ℝ → ℝ, (∀ ρ, 0 < K ρ) ∧ ∀ T, 0 < T → ∀ D L : ℝ, 0 < D → 0 < L →
      ∀ n : ℕ, 0 < n → ∃ A : RandomStrategy Unit n (calls T), ∀ u,
        Plays none u T D L (Measure.dirac ()) A (fun r => K (r/D) * baseline D L T) := by
  choose B hB h using en.ratio hm
  refine ⟨fun ρ => 64000000000 * B ρ,fun ρ => mul_pos (by norm_num) (hB ρ),?_⟩
  intro T ht D L hD hL n hn
  obtain ⟨A,hA⟩ := Rates.simultaneous ht (hm T ht) hD hL hn
  refine ⟨A,fun u => (hA u).mono ?_⟩
  intro r hr hd
  have hh := h (r/D) T ht D L hD hL (by positivity)
    (by rw [← mul_div_assoc,div_le_one hD]; exact hd)
  rw [div_mul_cancel₀ _ hD.ne'] at hh
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

theorem simultaneous_budget_iff (u : Bool) (hm : ∀ T, 0 < T → 0 < calls T) :
    UniformSqrt calls u ↔ Enough calls := by
  refine ⟨fun h => h.necessary hm,?_⟩
  intro en
  obtain ⟨K,hK,h⟩ := en.simultaneous hm
  refine ⟨K,hK,?_⟩
  intro T ht D L hD hL n hn
  obtain ⟨A,hA⟩ := h T ht D L hD hL n hn
  exact ⟨Unit,inferInstance,Measure.dirac (),inferInstance,A,hA u⟩

end Lemmata.RollingBallRegret.Rates
