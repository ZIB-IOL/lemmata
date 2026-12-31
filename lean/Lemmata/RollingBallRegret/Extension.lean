module

public import Lemmata.RollingBallRegret.Model
public import Mathlib.Tactic

/-! A consistent finite prefix can be extended with zero gradients. This
includes the adaptive order of the oracle replies within each round. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Strategy

variable {n m : ℕ} {a : Space n} {D r : ℝ} (A : Strategy (Space n) m) {C : Body a D r}
variable (O : Oracle C)
abbrev Trace (n m : ℕ) := ℕ → Round (Space n) m

noncomputable def slots (t : ℕ) (past : Fin t → Round (Space n) m) (j : Fin m) : Space n :=
  if t = 0 then a else O.answer (A.query t j (past,
    fun k => slots t past ⟨k.val,k.isLt.trans j.isLt⟩))
termination_by j.val
decreasing_by exact k.isLt

noncomputable def run (g : ℕ → Space n) (t : ℕ) : Round (Space n) m :=
  (slots A O t (fun s => run g s.val),g t)
termination_by t
decreasing_by exact s.isLt

theorem run_consistent (g : ℕ → Space n) (k : ℕ) : A.Consistent O (A.run O g) k := by
  intro t _ j
  conv_lhs => rw [run]; dsimp only; rw [slots]
  split_ifs with h
  · rfl
  · congr 2
    exact Prod.ext rfl (funext fun s => by rw [run])

theorem run_grad (g : ℕ → Space n) (t : ℕ) : (A.run O g t).2 = g t := by rw [run]

theorem run_prefix (ω : Trace n m) {k : ℕ} (hω : A.Consistent O ω k) (g : ℕ → Space n)
    (hg : ∀ t < k, g t = (ω t).2) : ∀ t < k, A.run O g t = ω t := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    apply Prod.ext _ ((A.run_grad O g t).trans (hg t ht))
    funext j
    have slots_eq (i : ℕ) (hi : i < m) : (A.run O g t).1 ⟨i,hi⟩ = (ω t).1 ⟨i,hi⟩ := by
      induction i using Nat.strong_induction_on with
      | h i prev =>
        rw [A.run_consistent O g k t ht, hω t ht]
        split_ifs with ht0
        · rfl
        · congr 2
          exact Prod.ext (funext fun s => ih s.val s.isLt (s.isLt.trans ht))
            (funext fun s => prev s.val s.isLt (s.isLt.trans hi))
    exact slots_eq j.val j.isLt

theorem position_prefix {ω τ : Trace n m} {t : ℕ} (h : ∀ j ≤ t, ω j = τ j) :
    A.position a ω t = A.position a τ t := by
  unfold position
  split_ifs
  · rfl
  · rw [h t le_rfl]
    exact congrArg (A.play t) (Prod.ext (funext fun j => h j j.isLt.le) rfl)

end Lemmata.RollingBallRegret.Strategy
