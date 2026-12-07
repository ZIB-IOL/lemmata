module

public import Lemmata.FWNonstationary.Geometry
public import Lemmata.FWNonstationary.Sequences
public import Lemmata.FWNonstationary.Quartic

@[expose] public section

namespace Lemmata.FWNonstationary

open Filter Finset Set Lemmata.FrankWolfe Lemmata.FWLogAdaptive
open scoped Topology BigOperators

/-- Absorb the negative power term, retaining the full coefficient of the old error. -/
private theorem balance {p c M : ℝ} (hp : 2 < p) (hc : 0 < c) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {g d : ℝ}, 0 < g → 0 ≤ d →
      M*g*d^2-c*d^p ≤ K*g^(p/(p-2)) := by
  let s := 2/(p-2)
  have hs : 0 < s := div_pos (by norm_num) (sub_pos.mpr hp)
  have ps : (p-2)*s = 2 := by dsimp [s]; field_simp
  have beta : p/(p-2) = 1+s := by dsimp [s]; field_simp; ring
  refine ⟨M*(M/c)^s,mul_nonneg hM (Real.rpow_nonneg (div_nonneg hM hc.le) _),?_⟩
  intro g d hg hd
  have factor : d^p = d^2*d^(p-2) := by
    conv_lhs => rw [show p = 2+(p-2) by ring,Real.rpow_add_of_nonneg hd (by norm_num) (by linarith),Real.rpow_two]
  by_cases high : M/c*g ≤ d^(p-2)
  · have le : M*g ≤ c*d^(p-2) := by
      have := mul_le_mul_of_nonneg_left high hc.le
      field_simp at this
      linarith
    have rhs : 0 ≤ M*(M/c)^s*g^(p/(p-2)) := by positivity
    rw [factor]
    nlinarith only [rhs,mul_le_mul_of_nonneg_right le (sq_nonneg d)]
  · have pow := Real.rpow_le_rpow (Real.rpow_nonneg hd _) (le_of_not_ge high) hs.le
    rw [← Real.rpow_mul hd,ps,Real.rpow_two,Real.mul_rpow (div_nonneg hM hc.le) hg.le] at pow
    rw [beta, Real.rpow_add hg,Real.rpow_one]
    nlinarith only [mul_le_mul_of_nonneg_left pow (mul_nonneg hM hg.le),mul_nonneg hc.le (Real.rpow_nonneg hd p)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {C U : Set E} {f : E → ℝ} {a : E} {L : NNReal} {κ p : ℝ} {x v : ℕ → E}

private theorem forcing (P : Problem C U f a L κ p) {g : ℕ → ℝ}
    (run : IsFWRun C (fderiv ℝ f) x v g) (ht : Tendsto g atTop (𝓝 0)) (hpos : ∀ n, 0 < g n) :
    let e := fun n => f (x n)-f a
    (p=2 → ∀ᶠ n in atTop, e (n+1) ≤ (1-g n)*e n) ∧
    (2<p → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, e (n+1) ≤ (1-g n)*e n+K*g n^(1+p/(p-2))) := by
  dsimp only
  obtain ⟨c,hc,step⟩ := P.descent run ht
  constructor
  · rintro rfl
    have van : Tendsto (fun n => (2*(L:ℝ))*g n) atTop (𝓝 0) := by simpa using ht.const_mul (2*(L:ℝ))
    filter_upwards [step,van.eventually_le_const hc] with n h hn
    simp only [Real.rpow_two] at h
    nlinarith only [h, mul_nonpos_of_nonneg_of_nonpos (hpos n).le
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) (sq_nonneg ‖v n-a‖))]
  · intro hp
    obtain ⟨K,hK,bound⟩ := balance hp hc (show 0 ≤ 2*(L:ℝ) by positivity)
    refine ⟨K,hK,step.mono fun n h => ?_⟩
    dsimp only at h
    rw [Real.rpow_add (hpos n),Real.rpow_one]
    apply h.trans
    calc _ ≤ (1-g n)*(f (x n)-f a) + g n*(K*g n^(p/(p-2))) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (bound (hpos n) (norm_nonneg (v n-a))) (hpos n).le)
         _ = _ := by ring

/-- The order in the table, written with powers of the harmonic step to absorb fixed factors. -/
noncomputable def harmonicOrder (p ℓ N : ℝ) : ℕ → ℝ :=
  let β := p/(p-2)
  if p=2 ∨ ℓ<β then fun n => (harmonic ℓ N n)^ℓ
  else if ℓ=β then fun n => (harmonic ℓ N n)^ℓ*(1+Real.log ((n:ℝ)+N))
  else fun n => (harmonic ℓ N n)^β

/-- The two log-schedule bounds, including the homogeneous product at power two. -/
noncomputable def logOrder (p : ℝ) : ℕ → ℝ :=
  if p=2 then fun n => ∏ i ∈ Ico 1 n, (1-etaG logStep i)
  else fun n => (etaG logStep n)^(p/(p-2))

-- DOCS_BEGIN_MAIN
/-- Current-iterate primal rates for exact Frank–Wolfe, under an anchored midpoint
condition and a nonzero derivative at the constrained minimizer. -/
theorem primal_rates (P : Problem C U f a L κ p) (hp : 2 ≤ p) :
    (∀ ℓ N : ℝ, 0 < ℓ → ℓ ≤ N → IsFWRun C (fderiv ℝ f) x v (harmonic ℓ N) →
      HasRate (fun t => f (x t) - f a) (harmonicOrder p ℓ N)) ∧
    (IsFWRun C (fderiv ℝ f) x v (etaG logStep) →
      HasRate (fun t => f (x t) - f a) (logOrder p))
-- DOCS_END_MAIN
    := by
  have nonneg {g} (run : IsFWRun C (fderiv ℝ f) x v g) (t : ℕ) :
      0 ≤ f (x t)-f a := sub_nonneg.mpr (P.optimum.2 _ (run.mem P.convex t))
  constructor
  · intro ℓ N hl hN run
    obtain ⟨hr,ht⟩ := harmonic_properties hl hN
    obtain ⟨quad,power⟩ := forcing P run ht (fun n => (hr n).1)
    by_cases q : p=2
    · simp [harmonicOrder,q]
      exact harmonic_subcritical (β:=ℓ+1) (K:=0) hl (hl.trans_le hN) (by linarith)
        le_rfl (nonneg run) (by simpa using quad q)
    have hgt : 2 < p := lt_of_le_of_ne hp (Ne.symm q)
    have hb : 0 < p/(p-2) := div_pos (by linarith) (by linarith)
    obtain ⟨K,hK,rec⟩ := power hgt
    rcases lt_trichotomy ℓ (p/(p-2)) with below | eq | above
    · simpa [harmonicOrder,q,below] using harmonic_subcritical hl (hl.trans_le hN) below hK (nonneg run) rec
    · subst ℓ
      simpa [harmonicOrder,q] using harmonic_critical hl (hl.trans_le hN) hK (nonneg run) rec
    · simpa [harmonicOrder,q,not_lt.mpr above.le,above.ne'] using harmonic_supercritical (e:=fun n => f (x n)-f a) hl hN hb above hK rec
  · intro run
    have steps (n : ℕ) := etaG_mem logStep_isAdmissible.1 n
    have pos := etaG_pos logStep_isAdmissible.1
    obtain ⟨quad,power⟩ := forcing P run log_properties.1 pos
    by_cases q : p=2
    · simp [logOrder,q]
      apply product_rate (nonneg run) _ (quad q)
      intro n hn
      have t : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have := logStep_isAdmissible.1 n
      exact (div_lt_one (by positivity)).mpr (by linarith)
    have hgt : 2 < p := lt_of_le_of_ne hp (Ne.symm q)
    have hb : 0 < p/(p-2) := div_pos (by linarith) (by linarith)
    obtain ⟨K,hK,rec⟩ := power hgt
    simp [logOrder,q]
    exact fast_rate (e:=fun n => f (x n)-f a) (c:=1/2) hb (by norm_num) hK (fun n => ⟨pos n,(steps n).2⟩)
      rec (log_properties.2 _ (by positivity))

end Lemmata.FWNonstationary
