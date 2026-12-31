module

public import Lemmata.RollingBallRegret.Unknown.MovingComparator
public import Mathlib.Tactic

/-! Replay for the smoothed tree. Deleted interactions only need a
valid body and oracle, since deleting the top can change the radius. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown
open MeasureTheory Finset Classical Function
open scoped RealInnerProductSpace
variable {n : ℕ}

theorem UniqueMin.normalize {a : Space n} {D r : ℝ} {C : Body a D r}
    (h : UniqueMin C) (O : Oracle C) (q : Space n) :
    O.answer q = O.answer (unitDirection q) := by
  by_cases hz : q = 0
  · simp [hz, unitDirection]
  have hn := norm_unitDirection hz
  exact h _ (norm_ne_zero_iff.mp (by rw [hn]; norm_num)) _ (O.feasible q) _
    (O.feasible _) (fun z hz => by
      rw [unitDirection, real_inner_smul_left, real_inner_smul_left]
      exact mul_le_mul_of_nonneg_left (O.minimizes q z hz) (by positivity)) (O.minimizes _)

namespace Tree.Frame
open Private LowerUnits
variable {T m : ℕ} {C η : ℝ} {U : LowerUnits T m C}
  (F G : Frame U n η) {α : Type} [HeightSource U α] (w z : Name U → α) (g : Guess (slots T m))
  (P : Strategy (Space n) m) (b : Name U)

def movingCut : Oblivious n T (48 + 2 * U.a) 2 U.a :=
  { (F.game g).env with
    body := (F.moving w).body ((nodup U).filter (keep b)) U.pos.le
    oracle := (F.moving w).oracle ((nodup U).filter (keep b)) U.pos.le
    measurable_oracle := (F.moving w).measurable_oracle ((nodup U).filter (keep b)) U.pos.le }

def replayDir (c : Call T m) := unitDirection ((F.movingCut w g b).query P c.1 c.2)

/-- A score in the deleted list is independent of the height and tag
of the deleted name, even on histories that will subsequently fail. -/
theorem cut_pick (h : F.AgreeOff G b) (hw : ∀ i, i ≠ b → z i = w i) (q : Space n) (u : ℝ) :
    (G.moving z).pick ((order U).filter (keep b)) q u =
      (F.moving w).pick ((order U).filter (keep b)) q u := by
  have he : (G.moving z).e = (F.moving w).e := h.vertical
  rw [MovingNodes.pick, MovingNodes.pick, he]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hk := (List.mem_filter.mp hi).2
  have hn : i ≠ b := by rintro rfl; simp [keep] at hk
  simp only [MovingNodes.node, moving, h.stable i hk, h.vertical, offset, hw i hn]

theorem cut_constant (h : F.AgreeOff G b) (hw : ∀ i, i ≠ b → z i = w i) (c : Call T m) :
    F.replayDir w g P b c = G.replayDir z g P b c := by
  apply congrArg unitDirection
  apply Oblivious.replay_query
  · intro j _
    simp only [movingCut, game, Experiment.env, Signals.experiment, disk, diskFor,
      Frame.signals, Signals.average, Experiment.test, h.vertical, h.signals, h.space]
  intro j l _
  suffices ∀ q, (F.movingCut w g b).oracle.answer q =
      (G.movingCut z g b).oracle.answer q from this _
  intro q
  by_cases hz : q = 0
  · rw [hz, Oracle.at_zero, Oracle.at_zero]
  change ((F.moving w).oracle _ _).answer q = ((G.moving z).oracle _ _).answer q
  rw [MovingNodes.answer _ _ _ hz, MovingNodes.answer _ _ _ hz]
  simp_rw [F.cut_pick G w z b h hw q]

/-- Equality through the query at the first possible disclosure. The
current answer is deliberately absent from the survival hypothesis. -/
theorem moving_deletion (c : Call T m)
    (past : ∀ d : Call T m, slot d < slot c →
      let q := (F.movingGame w g).env.query P d.1 d.2
      q ≠ 0 → ∀ i, (F.moving w).Active (order U) (unitDirection q) i → keep b i = true) :
    unitDirection ((F.movingGame w g).env.query P c.1 c.2) = F.replayDir w g P b c := by
  apply congrArg unitDirection
  apply Oblivious.replay_query
  · intro _ _; rfl
  intro t j ht
  let d : Call T m := (⟨t, by rcases ht with h | ⟨h, _⟩ <;> omega⟩, j)
  have hd : slot d < slot c := slot_lt (by
    rcases ht with h | ⟨h,h'⟩
    · exact .inl h
    · exact .inr ⟨Fin.ext h,h'⟩)
  let q := (F.movingGame w g).env.query P t j
  change ((F.moving w).oracle (nodup U) U.pos.le).answer q =
    ((F.moving w).oracle ((nodup U).filter (keep b)) U.pos.le).answer q
  by_cases hz : q = 0
  · rw [hz, Oracle.at_zero, Oracle.at_zero]
  rw [((F.moving w).unique (nodup U) U.pos.le).normalize _ q,
    ((F.moving w).unique ((nodup U).filter (keep b)) U.pos.le).normalize _ q]
  exact (F.moving w).delete_answer _ _ _ (keep b) rfl (fun _ _ _ _ => rfl)
    (fun _ => past d hd hz)

end Tree.Frame
end Lemmata.RollingBallRegret.Unknown
end
