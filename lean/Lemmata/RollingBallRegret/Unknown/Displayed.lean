module

public import Lemmata.RollingBallRegret.Unknown.Frame
public import Mathlib.Tactic

/-! The game with a fixed order on all legal names. One-based slots
correspond to zero-based rows, with a default outside the time range. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree
open Finset Classical Real LowerUnits Minimax
open scoped RealInnerProductSpace
variable {n T m : ℕ} {C η : ℝ} {U : LowerUnits T m C}

def row (U : LowerUnits T m C) (j : ℕ) : Fin (slots T m) :=
  ⟨(j - 1) % (slots T m), Nat.mod_lt _ (slots_pos U.ht U.hm)⟩

theorem row_val (U : LowerUnits T m C) {j : ℕ} (hj : j ∈ Icc 1 (slots T m)) :
    (row U j).val + 1 = j := by
  obtain ⟨h, h'⟩ := mem_Icc.mp hj
  simp only [row, Nat.mod_eq_of_lt (by omega : j - 1 < (slots T m))]
  omega

def order (U : LowerUnits T m C) := (univ : Finset (Name U)).toList

namespace Frame
variable (F : Frame U n η)

def signals (g : Guess (slots T m)) : Signals U F.e where
  ξ j := F.signal (row U j, g (row U j))
  tag := F.space
  tag_perp := F.space_flat
  flat _ _ := F.signal_flat _
  orth j hj k hk := by
    rw [F.orth]
    by_cases h : j = k
    · simp [h]
    have hn : row U j ≠ row U k := fun he => h (by rw [← row_val U hj, he, row_val U hk])
    simp [hn, h]

def transverseAxis (U : LowerUnits T m C) : Axis (slots T m) :=
  (row U 1, ⟨0, pow_pos (slots_pos U.ht U.hm) _⟩)

def display (i : Name U) := F.point i.val

def diskFor (is : List (Name U)) : DiskCore n where
  e := F.e
  g := F.signal (transverseAxis U)
  vertical := F.unit
  transverse := F.signal_unit _
  perp := F.signal_flat _
  nodes := is.map F.display
  near _ hz := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
    exact F.near i.property

def disk := F.diskFor (order U)
def game (g : Guess (slots T m)) := Signals.experiment F.disk (F.signals g)

theorem point_mem {x : Node (slots T m)} (hx : x.Legal U) : F.point x ∈ F.disk.nodes :=
  List.mem_map.mpr ⟨⟨x, hx⟩, by simp [order], rfl⟩

def win (q : Space n) : Option (Name U) :=
  if q = 0 then none else Ordered.winner q (diskPoint F.e 24 q) F.display (order U)

structure Best (v : Space n) (x : Node (slots T m)) : Prop where
  legal : x.Legal U
  unit : ‖v‖ = 1
  upward : 1 / 2 < ⟪v, F.e⟫
  optimal : ∀ y, y.Legal U → ⟪v, F.point y⟫ ≤ ⟪v, F.point x⟫

theorem selected {q : Space n} {i : Name U} (h : F.win q = some i) :
    (F.disk.oracle U.pos.le).answer q = F.display i + U.a • (-unitDirection q) ∧
      F.Best (-unitDirection q) i.val := by
  rw [win] at h
  split_ifs at h with hq
  have he : Hull.select q (diskPoint F.disk.e 24 q) F.disk.nodes = F.display i := by
    change Hull.select q (diskPoint F.e 24 q) ((order U).map F.display) = _
    rw [Ordered.winner_eq, h]
    rfl
  obtain ⟨ha, hv, _⟩ := F.disk.answer U.pos.le hq
  rw [he] at ha
  have hb (z) (hz : z ∈ F.disk.core) :
      ⟪-unitDirection q, z⟫ ≤ ⟪-unitDirection q, F.display i⟫ := by
    rw [← he, inner_neg_left, inner_neg_left, neg_le_neg_iff, unitDirection,
      real_inner_smul_left, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (hull_min F.unit (by norm_num) F.disk.nodes q z hz) (by positivity)
  refine ⟨ha, i.property, hv, ?_, fun y hy => hb _ (hull_mem _ _ _ (F.point_mem hy))⟩
  rw [real_inner_comm]
  exact F.disk.upward hv (F.point_mem i.property) hb

theorem fallback {q : Space n} (h : F.win q = none) :
    ∃ x v : Space n, (F.disk.oracle U.pos.le).answer q = x + U.a • v ∧
      ‖v‖ ≤ 1 ∧ ‖x‖ ≤ 24 ∧ ⟪F.e, x⟫ = 0 := by
  by_cases hq : q = 0
  · exact ⟨0, 0, by simp [hq, Oracle.at_zero], by simp, by simp, by simp⟩
  rw [win, ite_eq_right hq] at h
  obtain ⟨ha, hv, _⟩ := F.disk.answer U.pos.le hq
  refine ⟨diskPoint F.e 24 q, -unitDirection q, ?_, hv.le, diskPoint_mem F.unit (by norm_num) q⟩
  rw [ha]
  change Hull.select q (diskPoint F.e 24 q) ((order U).map F.display) + _ = _
  rw [Ordered.winner_eq, h]
  rfl

end Frame
end Lemmata.RollingBallRegret.Unknown.Tree
