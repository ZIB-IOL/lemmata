module

public import Lemmata.RollingBallRegret.Extension
public import Mathlib.Tactic

/-! A simulation with a separate response function at each oracle slot.
A fixed original oracle matches this simulation whenever it agrees on the
actual queries in the observed prefix. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Minimax
variable {n m : ℕ}

abbrev Responses (n m : ℕ) := ℕ → Fin m → Space n → Space n
variable (A : Strategy (Space n) m) (R : Responses n m)

noncomputable def simSlots (t : ℕ) (past : Fin t → Round (Space n) m) (j : Fin m) : Space n :=
  if t=0 then 0 else R t j (A.query t j (past,
    fun k => simSlots t past ⟨k.val,k.isLt.trans j.isLt⟩))
termination_by j.val
decreasing_by exact k.isLt

noncomputable def simRun (g : ℕ → Space n) (t : ℕ) : Round (Space n) m :=
  (simSlots A R t (fun s => simRun g s),g t)
termination_by t
decreasing_by exact s.isLt

def probe (ω : Strategy.Trace n m) (t : ℕ) (j : Fin m) :=
  A.query t j (fun s => ω s,fun k => (ω t).1 ⟨k.val,k.isLt.trans j.isLt⟩)

theorem sim_grad (g : ℕ → Space n) (t : ℕ) : (simRun A R g t).2=g t := by rw [simRun]

theorem sim_reply (g : ℕ → Space n) (t : ℕ) (j : Fin m) :
    (simRun A R g t).1 j = if t=0 then 0 else R t j (probe A (simRun A R g) t j) := by
  conv_lhs => rw [simRun]; dsimp only; rw [simSlots]
  split_ifs
  · rfl
  · congr 2
    exact Prod.ext rfl (funext fun i => by rw [simRun])

private theorem slots_congr (R' : Responses n m) (t : ℕ) (past : Fin t → Round (Space n) m)
    (j : Fin m) (eq : 0 < t → ∀ i ≤ j, R t i=R' t i) :
    simSlots A R t past j = simSlots A R' t past j := by
  conv_lhs => rw [simSlots]
  conv_rhs => rw [simSlots]
  split_ifs with zero
  · rfl
  · have ht := Nat.pos_of_ne_zero zero
    rw [eq ht j le_rfl]
    congr 2
    exact Prod.ext rfl (funext fun i => slots_congr R' t past ⟨i.val,i.isLt.trans j.isLt⟩
      (fun _ z hz => eq ht z (hz.trans (show (⟨i.val,i.isLt.trans j.isLt⟩ : Fin m) ≤ j from i.isLt.le))))
termination_by j.val
decreasing_by exact i.isLt

theorem sim_prefix (R' : Responses n m) (g g' : ℕ → Space n) (t : ℕ)
    (grads : ∀ s < t, g s = g' s) (replies : ∀ s, 0 < s → s < t → ∀ j, R s j=R' s j) :
    ∀ s < t, simRun A R g s = simRun A R' g' s := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs
    have past : (fun i : Fin s => simRun A R g i) = (fun i : Fin s => simRun A R' g' i) :=
      funext fun i => ih i i.isLt (i.isLt.trans hs)
    conv_lhs => rw [simRun]
    conv_rhs => rw [simRun]
    rw [past,grads s hs]
    exact Prod.ext (funext fun j => slots_congr A R R' s _ j (fun ht i _ => replies s ht hs i)) rfl

theorem probe_congr (R' : Responses n m) (g g' : ℕ → Space n) (t : ℕ) (j : Fin m)
    (grads : ∀ s < t, g s = g' s) (replies : ∀ s, 0 < s → s < t → ∀ j, R s j=R' s j)
    (earlier : ∀ i < j, R t i=R' t i) :
    probe A (simRun A R g) t j = probe A (simRun A R' g') t j := by
  have past := funext (fun i : Fin t => sim_prefix A R R' g g' t grads replies i i.isLt)
  apply congrArg (A.query t j)
  refine Prod.ext past (funext fun z => ?_)
  change (simRun A R g t).1 _ = (simRun A R' g' t).1 _
  conv_lhs => rw [simRun]
  conv_rhs => rw [simRun]
  dsimp only
  rw [past]
  exact slots_congr A R R' t _ _ (fun _ i hi => earlier i (hi.trans_lt z.isLt))

theorem consistent_sim {D r : ℝ} {C : Body (0 : Space n) D r} (O : Oracle C)
    (g : ℕ → Space n) (h : ℕ)
    (eq : ∀ t, 0 < t → t < h → ∀ j, R t j (probe A (simRun A R g) t j) =
      O.answer (probe A (simRun A R g) t j)) : A.Consistent O (simRun A R g) h := by
  intro t ht j
  rw [sim_reply]
  split_ifs with zero
  · rfl
  · exact eq t (Nat.pos_of_ne_zero zero) ht j

end Lemmata.RollingBallRegret.Minimax
