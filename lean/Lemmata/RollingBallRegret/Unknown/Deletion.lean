module

public import Lemmata.RollingBallRegret.Unknown.TreeGame
public import Mathlib.Tactic

/-! Delete a name and all its dependents, keeping the original tie
order. Within a fiber of coherent assignments, the replay query is
constant even when the changed coordinate would have been disclosed. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree
open Finset Classical LowerUnits Minimax Node
open scoped RealInnerProductSpace
variable {n T m : ℕ} {C η : ℝ} {U : LowerUnits T m C}

namespace Frame
variable (F G : Frame U n η) (b : Name U)

def keep (b i : Name U) : Bool := decide (b.val ∉ i.val.deps)
def cut (g : Guess (slots T m)) (b : Name U) :=
  Signals.experiment (F.diskFor ((order U).filter (keep b))) (F.signals g)

structure AgreeOff (b : Name U) : Prop where
  vertical : G.e = F.e
  signals : G.signal = F.signal
  space : G.space = F.space
  tags : ∀ x, x.Legal U → x ≠ b.val → G.tag x = F.tag x

variable {F G b}

theorem AgreeOff.stable (h : F.AgreeOff G b) (i : Name U) (hi : keep b i = true) :
    G.display i = F.display i := by
  have hn := of_decide_eq_true hi
  have ht (x) (hx : x ∈ i.val.deps) : G.tag x = F.tag x :=
    h.tags x (i.property.dep hx) (fun he => hn (he ▸ hx))
  have hz : G.correction i.val.grid = F.correction i.val.grid := by
    apply sum_congr rfl
    rintro (a | a) ha
    · simp [axis, h.signals]
    have he := ht a (of_ref (mem_refs.mpr (.inr (Multiset.mem_toFinset.mp ha))))
    simp [axis, he]
  have hw : G.penalty i.val.path = F.penalty i.val.path := by
    apply sum_congr rfl
    intro x hx
    rw [ht x (i.val.path_subset hx)]
  simp only [display, point, hz, hw, h.vertical, prediction, h.signals]

theorem AgreeOff.constant (h : F.AgreeOff G b) (g : Guess (slots T m)) (P : Strategy (Space n) m)
    (c : Call T m) :
    (F.cut g b).env.query P c.1 c.2 = (G.cut g b).env.query P c.1 c.2 := by
  apply Oblivious.replay_query
  · intro j _
    simp only [Experiment.env, cut, Signals.experiment, diskFor, Frame.signals, Signals.average,
      Experiment.test, h.vertical, h.signals, h.space]
  · intro j l _
    let is := (order U).filter (keep b)
    have he : is.map G.display = is.map F.display :=
      List.map_congr_left (fun i hi => h.stable i (List.mem_filter.mp hi).2)
    change ((F.diskFor is).oracle U.pos.le).answer _ = ((G.diskFor is).oracle U.pos.le).answer _
    simp only [DiskCore.oracle, Body.parallelOracle, diskFor, he, h.vertical]

end Frame

namespace Run
variable (R : Run U n η)

theorem deletion (c : Call T m) (b : Name U) (hn : b.val ∉ R.marks (slot c)) :
    R.query (slot c) = (R.F.cut R.g b).env.query R.P c.1 c.2 := by
  rw [R.actual]
  apply Oblivious.replay_query
  · intro _ _; rfl
  · intro t j ht
    let d : Call T m := (⟨t, by rcases ht with h | ⟨h, _⟩ <;> omega⟩, j)
    have hd : slot d < slot c := slot_lt (by
      rcases ht with h | ⟨h, h'⟩
      · exact .inl h
      · exact .inr ⟨Fin.ext h, h'⟩)
    apply DiskCore.delete_answer U.pos.le R.F.disk
      (R.F.diskFor ((order U).filter (Frame.keep b))) rfl (order U)
      R.F.display R.F.display (Frame.keep b) rfl rfl (fun _ _ _ => rfl)
    intro hq i hi
    have he : R.hit (slot d) = some i := by
      rw [hit, R.actual, Frame.win, ite_eq_right hq]
      exact hi
    exact decide_eq_true (fun hb => hn (R.marked_iff.mpr ⟨_, hd, i, he, hb⟩))

theorem safe_of_cut
    (h : ∀ (c : Call T m) (b : Name U),
      |⟪-unitDirection ((R.F.cut R.g b).env.query R.P c.1 c.2), R.F.tag b.val⟫| ≤ η) :
    R.Safe := by
  intro k i hi x hx hn
  obtain ⟨c, _, rfl⟩ := mem_image.mp (R.origin hi).2.2
  rw [R.deletion c ⟨x, hx⟩ hn]
  exact h c ⟨x, hx⟩

end Run
end Lemmata.RollingBallRegret.Unknown.Tree
