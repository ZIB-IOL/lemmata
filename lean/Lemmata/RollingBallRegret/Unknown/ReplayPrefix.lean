module

public import Lemmata.RollingBallRegret.Unknown.Winner
public import Lemmata.RollingBallRegret.Unknown.Interaction
public import Mathlib.Tactic

/-! Replay with a deleted name or a resampled signal. It suffices that
the two oracles agree on the original sequence of earlier queries. The
current query agrees even when its reply is the first one to change. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open Minimax Strategy
variable {n T m : ℕ} {D L r : ℝ} {ι : Type}

/-- Stable values are needed only at surviving nodes. The disk and the
relative order of the surviving names remain unchanged. -/
theorem DiskCore.delete_answer {a : ℝ} (ha : 0 ≤ a) (K K' : DiskCore n)
    (axis : K'.e = K.e) (is : List ι) (x x' : ι → Space n) (keep : ι → Bool)
    (old : K.nodes = is.map x) (new : K'.nodes = (is.filter keep).map x')
    (stable : ∀ i ∈ is, keep i = true → x' i = x i) (q : Space n)
    (kept : q ≠ 0 → ∀ i, Ordered.winner q (diskPoint K.e 24 q) x is = some i → keep i = true) :
    (K.oracle ha).answer q = (K'.oracle ha).answer q := by
  by_cases hz : q = 0
  · rw [hz, Oracle.at_zero, Oracle.at_zero]
  rw [(K.answer ha hz).1, (K'.answer ha hz).1, new, old, axis, Ordered.delete _ _ _ _ _ _ stable (kept hz)]

namespace Oblivious
variable (e f : Oblivious n T D L r) (P : Strategy (Space n) m)

noncomputable def query (t : ℕ) (j : Fin m) :=
  prefixQuery P ((e.game m).trace P) (t + 1) (⟨t, Nat.lt_succ_self _⟩, j)

theorem reply (t : ℕ) (j : Fin m) :
    ((e.game m).trace P t).1 j = e.oracle.answer (e.query P t j) :=
  ((consistent_iff P _ (t + 1) e.oracle).mp ((e.game m).consistent P (t + 1))
    (⟨t, Nat.lt_succ_self _⟩, j)).symm

private theorem current_query {t : ℕ} {j : Fin m}
    (past : ∀ u < t, (e.game m).trace P u = (f.game m).trace P u)
    (prior : ∀ i : Fin m, i < j →
      ((e.game m).trace P t).1 i = ((f.game m).trace P t).1 i) :
    e.query P t j = f.query P t j := by
  have hp : (fun i : Fin t => (e.game m).trace P i) = fun i : Fin t => (f.game m).trace P i :=
    funext fun i => past i i.isLt
  have hs : (fun i : Fin j.val => ((e.game m).trace P t).1 ⟨i.val, i.isLt.trans j.isLt⟩) =
      fun i : Fin j.val => ((f.game m).trace P t).1 ⟨i.val, i.isLt.trans j.isLt⟩ :=
    funext fun i => prior _ i.isLt
  simp only [query, prefixQuery, hp, hs]

private theorem current_replies {t k : ℕ}
    (past : ∀ u < t, (e.game m).trace P u = (f.game m).trace P u)
    (same : ∀ i : Fin m, i.val < k →
      e.oracle.answer (e.query P t i) = f.oracle.answer (e.query P t i)) :
    ∀ i : Fin m, i.val < k →
      ((e.game m).trace P t).1 i = ((f.game m).trace P t).1 i := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hi
    have hq := current_query e f P (j := i) past (fun j hj => ih j hj (Nat.lt_trans hj hi))
    rw [e.reply, f.reply, same i hi, hq]

/-- Earlier convex feedback maps are evaluated at the same plays. The
condition on replies includes just the strictly earlier slots. -/
theorem replay_query (t : ℕ) (j : Fin m)
    (grad : ∀ u < t, (e.loss u).gradient = (f.loss u).gradient)
    (same : ∀ u (i : Fin m), u < t ∨ (u = t ∧ i < j) →
      e.oracle.answer (e.query P u i) = f.oracle.answer (e.query P u i)) :
    e.query P t j = f.query P t j := by
  have past (u) (hu : u < t) : (e.game m).trace P u = (f.game m).trace P u := by
    induction u using Nat.strong_induction_on with
    | h u ih =>
      have hp := fun k hk => ih k hk (hk.trans hu)
      have hr : ((e.game m).trace P u).1 = ((f.game m).trace P u).1 :=
        funext fun i => current_replies e f P (k := m) hp
          (fun i _ => same u i (Or.inl hu)) i i.isLt
      have he : (fun i : Fin u => (e.game m).trace P i) = fun i : Fin u => (f.game m).trace P i :=
        funext fun i => hp i i.isLt
      refine Prod.ext hr ?_
      rw [e.run_gradient, f.run_gradient, grad u hu, AdaptiveInstance.play_position,
        AdaptiveInstance.play_position]
      simp only [position, he, hr]
  exact current_query e f P past (current_replies e f P (k := j.val) past
    (fun i hi => same t i (Or.inr ⟨rfl, hi⟩)))

end Oblivious
end Lemmata.RollingBallRegret.Unknown
