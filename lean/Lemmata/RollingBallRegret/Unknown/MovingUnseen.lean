module

public import Lemmata.RollingBallRegret.Unknown.MovingBirth
public import Mathlib.Tactic

/-! Charge a signal leak only if the prefix has at most N marked names.
This truncation depends on the prefix alone, and is inactive on safe paths. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree.MovingRun
open Finset Classical LowerUnits Private Function
variable {n T m : ℕ} {C : ℝ} {U : LowerUnits T m C} {α : Type} [Private.HeightSource U α] (R : MovingRun U n α)

def Unseen : Prop :=
  ∀ r : Fin (slots T m), ∀ x ∈ R.marks (r.val + 1), R.g r ∉ Frame.used r x

theorem before (c : Call T m) (r : Fin (slots T m)) (h : slot c < r.val + 1)
    (v : Fin (slots T m ^ 4)) : ({R with g := update R.g r v}).query c = R.query c := by
  apply Oblivious.replay_query
  · intro j hj
    let g := update R.g r v
    have ha : (R.F.signals g).average (j + 1) = (R.F.signals R.g).average (j + 1) := by
      funext i
      unfold Signals.average
      congr 1
      apply sum_congr rfl
      intro k hk
      obtain ⟨hl,hh⟩ := mem_Ioc.mp hk
      have hh' := hh.trans (Nat.mul_le_mul_left (2 * m) hj)
      have hr := row_val U (j := k) (mem_Icc.mpr
        ⟨by omega, hh'.trans (Nat.mul_le_mul_left _ c.1.isLt.le)⟩)
      have hn : row U k ≠ r := by
        intro he
        rw [he] at hr
        unfold slot at h
        omega
      simp [Frame.signals, g, update_of_ne hn]
    have he : (R.F.movingGame R.w g).test (j + 1) =
        (R.F.movingGame R.w R.g).test (j + 1) := by
      have ha' : (R.F.movingGame R.w g).S (j + 1) =
          (R.F.movingGame R.w R.g).S (j + 1) := ha
      simp only [Experiment.test, ha']
      rfl
    change ((R.F.movingGame R.w g).env.loss j).gradient = _
    simp only [Experiment.env, he]
  · intro _ _ _
    rfl

theorem same_marks (r : Fin (slots T m)) (v : Fin (slots T m ^ 4)) :
    ({R with g := update R.g r v}).marks (r.val + 1) = R.marks (r.val + 1) := by
  ext x
  rw [mem, mem]
  apply exists_congr
  intro c
  apply and_congr_right
  intro hc
  simp only [active, R.before c r hc v]

variable (F : Frame U n (tolerance T m)) (w : Name U → α) (P : Strategy (Space n) m)

def leak (r : Fin (slots T m)) : Finset (Guess (slots T m)) :=
  univ.filter fun g =>
    let s := (MovingRun.mk F w g P).marks (r.val + 1)
    s.card ≤ slots T m ∧ ∃ x ∈ s, g r ∈ Frame.used r x

theorem leak_size (r : Fin (slots T m)) :
    (leak F w P r).card * slots T m ^ 4 ≤
      (slots T m * (4097 * slots T m)) * Fintype.card (Guess (slots T m)) := by
  conv_lhs => rhs; rw [← Fintype.card_fin (slots T m ^ 4)]
  apply resample_count _ r
  intro g
  let R := MovingRun.mk F w g P
  let s := R.marks (r.val + 1)
  have he (v : Fin (slots T m ^ 4)) (hv : update g r v ∈ leak F w P r) :
      s.card ≤ slots T m ∧ v ∈ s.biUnion (Frame.used r) := by
    have hm : (MovingRun.mk F w (update g r v) P).marks (r.val + 1) = s := R.same_marks r v
    simpa only [leak, mem_filter, mem_univ, true_and, hm, update_self, mem_biUnion] using hv
  by_cases hs : s.card ≤ slots T m
  · apply le_trans (b := (s.biUnion (Frame.used r)).card)
    · exact card_le_card fun _ hv => (he _ (mem_filter.mp hv).2).2
    apply card_biUnion_le.trans
    apply (sum_le_sum (s := s) (g := fun _ => 4097 * slots T m) (fun x hx =>
      Frame.used_size r (⟨x, (R.marked _).legal x hx⟩ : Name U))).trans
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hs
  apply le_trans (b := (∅ : Finset (Fin (slots T m ^ 4))).card) _ (by simp)
  exact card_le_card fun _ hv => (hs (he _ (mem_filter.mp hv).2).1).elim

theorem few_leaks (hC : 10000000 ^ 2 ≤ C) :
    ∃ bad : Finset (Guess (slots T m)), bad.card * slots T m ≤
      Fintype.card (Guess (slots T m)) * 4097 ∧ ∀ g ∉ bad,
        (MovingRun.mk F w g P).Safe → F.Gap w g P → (MovingRun.mk F w g P).Unseen := by
  refine ⟨univ.biUnion (leak F w P), ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (pow_pos (slots_pos U.ht U.hm) 3)
    rw [mul_assoc, ← pow_succ']
    apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
    rw [sum_mul]
    apply (sum_le_sum (fun r _ => leak_size F w P r)).trans_eq
    rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
    ring
  intro g hg safe gap r x hx h
  have hh := (MovingRun.mk F w g P).count hC safe gap (r.val + 1) (by omega)
  exact hg (mem_biUnion.mpr ⟨r, mem_univ _, mem_filter.mpr
    ⟨mem_univ _, hh.trans r.isLt, x, hx, h⟩⟩)

end Lemmata.RollingBallRegret.Unknown.Tree.MovingRun
end
