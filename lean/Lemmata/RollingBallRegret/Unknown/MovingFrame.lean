module

public import Lemmata.RollingBallRegret.Unknown.PrivateHeight
public import Mathlib.Tactic

/-! The averaged oracle on the actual finite tree. The first name and
slopes are fixed before the frame and signal rows are chosen. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree
open Finset Classical LowerUnits Node
open scoped RealInnerProductSpace
variable {n T m : ℕ} {C η : ℝ} {U : LowerUnits T m C}

namespace Private

def top (U : LowerUnits T m C) : Name U :=
  let g : Guess (slots T m) := fun _ => ⟨0, pow_pos (slots_pos U.ht U.hm) _⟩
  ⟨first g 0, first_legal U g 0⟩

def size (U : LowerUnits T m C) := Fintype.card (Name U) * slots T m ^ 5

abbrev Draw (U : LowerUnits T m C) := Name U → Fin (size U)

theorem size_pos (U : LowerUnits T m C) : 0 < size U :=
  Nat.mul_pos (Fintype.card_pos_iff.mpr ⟨top U⟩) (pow_pos (slots_pos U.ht U.hm) _)

def ρ (T m : ℕ) := τ T m ^ 5

theorem rho_bounds (U : LowerUnits T m C) : 0 < ρ T m ∧ ρ T m ≤ 1 / 8 := by
  have hp := Tree.step_pos U
  have ht := (small_step U).2
  have he : τ T m ≤ 1 / 8 := by linarith [show U.d ≤ 1 from min_le_right ..]
  exact ⟨pow_pos hp _, (pow_le_pow_of_le_one hp.le (by linarith) (by decide : 1 ≤ 5)).trans
    (by simpa using he)⟩

def slope (i : Name U) := ε (ρ T m) (size U) * rank i

theorem slope_pos (i : Name U) : 0 < slope i :=
  mul_pos (div_pos (step_pos (rho_bounds U).1 (size_pos U)) (by norm_num)) (rank_pos i)

theorem slope_le (i : Name U) : |slope i| ≤ ε (ρ T m) (size U) := by
  simpa [slope] using (wiggle (rho_bounds U).1 (size_pos U) i (u := 1) (by simp)).1

theorem tilt (i : Name U) {u : ℝ} (hu : |u| ≤ 1) :
    |slope i * u| ≤ ρ T m / 16 := by
  have h := wiggle (rho_bounds U).1 (size_pos U) i hu
  exact h.1.trans h.2

theorem nodup (U : LowerUnits T m C) : (order U).Nodup := Finset.nodup_toList _

/-- The deterministic arguments use only the coordinate range. The
sampling law enters separately in the replay-gap estimate. -/
class HeightSource (U : LowerUnits T m C) (α : Type) where
  value : α → ℝ
  window (x : α) : 0 ≤ value x ∧ value x ≤ ρ T m

instance (U : LowerUnits T m C) : HeightSource U (Fin (size U)) where
  value x := Private.step (ρ T m) (size U) * x.val
  window x := by
    have h := Private.step_pos (rho_bounds U).1 (size_pos U)
    refine ⟨by positivity, ?_⟩
    exact (mul_le_mul_of_nonneg_left (show (x.val : ℝ) ≤ size U by
      exact_mod_cast x.isLt.le) h.le).trans_eq (div_mul_cancel₀ _ (by have := size_pos U; positivity))

variable {α : Type} [HeightSource U α]

def offset (w : Name U → α) (i : Name U) :=
  bonus (ρ T m) (top U) i + HeightSource.value U (w i)

theorem offset_range (w : Name U → α) (i : Name U) :
    bonus (ρ T m) (top U) i ≤ offset w i ∧ offset w i ≤ bonus (ρ T m) (top U) i + ρ T m :=
  ⟨le_add_of_nonneg_right (HeightSource.window (U := U) (w i)).1,
    add_le_add_right (HeightSource.window (U := U) (w i)).2 _⟩

theorem offset_bounds (w : Name U → α) (i : Name U) :
    0 ≤ offset w i ∧ offset w i ≤ 3 * ρ T m := by
  have h := offset_range w i
  unfold bonus at h
  split_ifs at h <;> constructor <;> linarith

end Private

namespace Frame
open Private
variable (F : Frame U n η) {α : Type} [HeightSource U α] (w : Name U → α)

theorem display_norm (i : Name U) : ‖F.display i‖ ≤ 17 :=
  F.disk.node_bound (F.point_mem i.property)

def moving : MovingNodes (Name U) n where
  e := F.e
  unit := F.unit
  x i := F.display i + offset w i • F.e
  slope := slope
  distinct := fun _ _ h => rank_inj (mul_left_cancel₀
    (div_pos (Private.step_pos (rho_bounds U).1 (size_pos U)) (by norm_num : (0 : ℝ) < 16)).ne' h)
  nonzero i := (slope_pos i).ne'
  bounded i u hu := by
    apply (norm_add_le ..).trans
    apply (add_le_add_left (norm_add_le ..) _).trans
    have hh := offset_bounds w i
    rw [norm_smul, norm_smul, F.unit, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hh.1]
    linarith [F.display_norm i, tilt i hu, (rho_bounds U).2]

theorem shifted (i : Name U) (u : ℝ) :
    ⟪F.e,(F.moving w).node u i⟫ =
      12 - i.val.height T m / U.A + offset w i + slope i * u := by
  simp [MovingNodes.node, moving, display, inner_add_right, real_inner_smul_right,
    F.unit, F.vertical]

theorem top_lead : (F.moving w).Lead (order U) (top U) (ρ T m / 2) := by
  intro u hu
  change 1 + _ ≤ ⟪F.e,_⟫ ∧ ∀ j ∈ order U, j ≠ top U → ⟪F.e,_⟫ + _ ≤ ⟪F.e,_⟫
  rw [F.shifted]
  have hρ := (rho_bounds U).1
  have ht := (offset_range w (top U)).1
  simp [bonus] at ht
  have hh := (abs_le.mp (tilt (top U) hu)).1
  constructor
  · linarith [height_le (top U).property]
  intro j _ hj
  rw [F.shifted]
  have h := (offset_range w j).2
  rw [bonus, ite_eq_right hj] at h
  have hmin : (top U).val.height T m ≤ j.val.height T m := by
    have he : (top U).val.height T m = σ T m + τ T m ^ 2 := first_height _ _
    rw [he, Node.height, Node.depth, Nat.cast_add, Nat.cast_one]
    linarith only [Grid.energy_nonneg (τ T m) j.val.grid,
      show 0 ≤ (Node.trail j.val.parent).card * τ T m ^ 2 by positivity]
  linarith [div_le_div_of_nonneg_right hmin U.A_pos.le, (abs_le.mp (tilt j hu)).2]

/-- All geometric data are proved for every draw, including heights
or tags for which a particular learner's hiding test will fail. -/
def movingGame (g : Guess (slots T m)) : Experiment U n :=
  { F.game g with
    body := (F.moving w).body (nodup U) U.pos.le
    oracle := (F.moving w).oracle (nodup U) U.pos.le
    measurable := (F.moving w).measurable_oracle (nodup U) U.pos.le
    diameter := (F.moving w).diameter (nodup U) U.pos.le
      (F.signal_unit (transverseAxis U)) (F.signal_flat _)
    maximum := (F.moving w).maximum (nodup U) U.pos.le
      (F.signal_unit (transverseAxis U)) (F.signal_flat _) (by simp [order])
      (half_pos (rho_bounds U).1) (F.top_lead w) }

theorem moving_exact (g : Guess (slots T m)) :
    (F.movingGame w g).env.Exact ∧ UniqueMin (F.movingGame w g).env.body :=
  ⟨(F.movingGame w g).exact_env, (F.moving w).unique (nodup U) U.pos.le⟩

end Frame
end Lemmata.RollingBallRegret.Unknown.Tree
end
