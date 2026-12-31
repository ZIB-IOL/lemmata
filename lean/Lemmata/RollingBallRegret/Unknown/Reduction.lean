module

public import Lemmata.RollingBallRegret.Unknown.Budget
public import Lemmata.RollingBallRegret.Unknown.Rate
public import Lemmata.RollingBallRegret.Unknown.Prefix
public import Mathlib.Tactic

/-! Reduction from one certified phase for a public guess to a single
unknown-radius strategy. The phase construction is in Upper. -/

@[expose] public section
namespace Lemmata.RollingBallRegret
open Strategy
variable {n m k T : ℕ} {a : Space n} {D L r b U : ℝ}

/-- The linear guarantee for a valid guess transfers to the original body
and original answers, including a zero guess. -/
theorem Strategy.LinearBound.of_smaller_radius {A : Strategy (Space n) m}
    (h : A.LinearBound a D L b T U) (hb : 0 ≤ b) (hbr : b ≤ r) :
    A.LinearBound a D L r T U :=
  fun C O ω hc hg u hu => h (C.reduceRadius hb hbr) (O.reduceRadius hb hbr) ω hc hg u hu

namespace Strategy

def fewerSlots (h : k ≤ m) (x : Round (Space n) m) : Round (Space n) k :=
  (fun j => x.1 (Fin.castLE h j), x.2)

/-- An algorithm using fewer slots can always be run within a larger cap.
The extra slots are padded with zero and their replies are never used. -/
def widen (A : Strategy (Space n) k) (h : k ≤ m) : Strategy (Space n) m where
  query t j x := if hj : j.val < k then
    A.query t ⟨j.val, hj⟩ (fun i => fewerSlots h (x.1 i), x.2) else 0
  play t x := A.play t (fun i => fewerSlots h (x.1 i), fun j => x.2 (Fin.castLE h j))
  measurable_query t j := by
    split
    · exact (A.measurable_query _ _).comp (by unfold fewerSlots; fun_prop)
    · exact measurable_const
  measurable_play t := (A.measurable_play _).comp (by unfold fewerSlots; fun_prop)

theorem widen_consistent {A : Strategy (Space n) k} {h : k ≤ m}
    {C : Body a D r} {O : Oracle C} {ω : Trace n m}
    (hc : (A.widen h).Consistent O ω T) : A.Consistent O (fewerSlots h ∘ ω) T := by
  intro t ht j
  simpa only [widen, Function.comp_apply, fewerSlots, Fin.val_castLE, dite_eq_left j.isLt]
    using! hc t ht (Fin.castLE h j)

theorem widen_position (A : Strategy (Space n) k) (h : k ≤ m) (ω : Trace n m) (t : ℕ) :
    (A.widen h).position a ω t = A.position a (fewerSlots h ∘ ω) t := by
  unfold position
  split <;> rfl

theorem widen_certified {A : Strategy (Space n) k} (h : k ≤ m) (ha : A.Certified a D r) :
    (A.widen h).Certified a D r := by
  intro C O ω t hc
  rw [widen_position]
  exact ha C O _ _ (widen_consistent hc)

theorem widen_bound {A : Strategy (Space n) k} (h : k ≤ m) (ha : A.LinearBound a D L r T U) :
    (A.widen h).LinearBound a D L r T U := by
  intro C O ω hc hg u hu
  simp only [widen_position]
  exact ha C O _ (widen_consistent hc) hg u hu

end Strategy

namespace Unknown
variable {K : ℝ}

/-- The single-guess guarantee. It uses work rounds only, remains
certified at every radius, and needs its regret guarantee only on bodies
admitting the guessed radius. The zero case includes general convex bodies. -/
def PhaseBound (a : Space n) (D L K : ℝ) (T m : ℕ) : Prop :=
  ∀ b : ℝ, Eligible D L T m b → ∃ A : Strategy (Space n) m,
    (∀ i, i % 2 = 0 → ∀ j x, A.query i j x = 0) ∧
    (∀ r : ℝ, 0 < r → A.Certified a D r) ∧
    A.LinearBound a D L b T (K * rate D L T m b)

/-- Dispatch the chosen guesses to the phase family. All arbitrary real
choices here depend on public parameters and a countable phase index only. -/
theorem tested_phases (hD : 0 < D) (hL : 0 < L) (ht : 0 < T) (hm : 0 < m)
    (hK : 1 ≤ K) (hp : PhaseBound a D L K T m) :
    ∃ A : Strategy (Space n) m, (∀ r : ℝ, 0 < r → A.Certified a D r) ∧
      ∀ r : ℝ, 0 < r → 2 * r ≤ D →
        A.LinearBound a D L r T (8 * K * rate D L T m r) := by
  have hk : 0 < K := by linarith
  let B := 2 * K * baseline D L T
  have hi : 2 * (L * D) ≤ B := by
    have hs : 1 ≤ Real.sqrt T := Real.one_le_sqrt.mpr (by exact_mod_cast ht)
    unfold B baseline
    calc
      _ = 2 * 1 * (L * (D * 1)) := by ring
      _ ≤ _ := by gcongr
  have hB : 0 ≤ B := by unfold B baseline; positivity
  have hbud (j : ℕ) : B ≤ 2 ^ j * B :=
    le_mul_of_one_le_left hB (one_le_pow₀ (by norm_num))
  choose guess he using fun j => exists_guess hD hL ht hm hk (hbud j)
  choose A hw hc ha using fun j => hp (guess j) (he j).1
  let W : Testing n m := ⟨a, ⟨0, hm⟩, rfl, A, B⟩
  have hwork : W.WorkOnly := hw
  refine ⟨W.strategy, fun r hr => W.strategy_certified hwork (fun j => hc j r hr), ?_⟩
  intro r hr hd
  have hsafe (j : ℕ) (hj : K * rate D L T m r ≤ W.budget j) :
      (W.phase j).LinearBound W.anchor D L r T (W.budget j) := by
    have hbr := (he j).2.2.2 r ⟨hr.le, by linarith⟩ hj
    have hlin := (ha j).of_smaller_radius (he j).1.1 hbr
    exact fun C O ω hω hg u hu => (hlin C O ω hω hg u hu).trans (he j).2.1
  have h := W.linear_bound hwork hL.le hi (fun j => hc j r hr) hsafe
  have hmax : W.initial ≤ 2 * (K * rate D L T m r) := by
    change 2 * K * baseline D L T ≤ _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (baseline_le hL ht hm hr.le hd) hk.le) (by norm_num)
  rw [max_eq_right hmax, show 4 * (2 * (K * rate D L T m r)) =
    8 * K * rate D L T m r by ring] at h
  exact h

/-- Conditional only on the capped single-guess phase problem. This theorem
includes the original horizon, first anchor, fixed selector, strict budget,
and the simultaneous pathwise bound for every true radius. -/
theorem upper_of_phase (hD : 0 < D) (hL : 0 < L) (ht : 0 < T) (hm : 0 < m)
    (hK : 1 ≤ K) (hp : PhaseBound a D L K T (min m T)) :
    ∃ A : Strategy (Space n) m, (∀ r : ℝ, 0 < r → A.Certified a D r) ∧
      ∀ r : ℝ, 0 < r → 2 * r ≤ D →
        A.Guarantees a D L r T (16 * K * rate D L T m r) := by
  obtain ⟨A, hc, ha⟩ := tested_phases hD hL ht (lt_min hm ht) hK hp
  refine ⟨A.widen (min_le_left ..), fun r hr => widen_certified _ (hc r hr), ?_⟩
  intro r hr hd
  apply Strategy.guarantees_of_linear
  intro C O ω hω hg u hu
  refine (widen_bound (min_le_left m T) (ha r hr hd) C O ω hω hg u hu).trans ?_
  have h := mul_le_mul_of_nonneg_left (cap_rate hL ht hm hr.le hd)
    (show 0 ≤ 8 * K by linarith)
  linarith

end Unknown
end Lemmata.RollingBallRegret
