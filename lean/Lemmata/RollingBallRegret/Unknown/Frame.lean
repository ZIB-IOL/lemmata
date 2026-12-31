module

public import Lemmata.RollingBallRegret.Unknown.Coherence
public import Lemmata.RollingBallRegret.Unknown.NameBound
public import Mathlib.Tactic

/-! The displayed axes. A tag assignment is only constrained on legal
names. Its values elsewhere may be zero. No choice of signals enters the
node list or the assignment. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree
open Finset Classical Real LowerUnits Minimax
open scoped RealInnerProductSpace
variable {n T m : ℕ} {C η : ℝ} {U : LowerUnits T m C}

structure Frame (U : LowerUnits T m C) (n : ℕ) (η : ℝ) where
  e : Space n
  signal : Axis (slots T m) → Space n
  space : Submodule ℝ (Space n)
  tag : Node (slots T m) → Space n
  unit : ‖e‖ = 1
  signal_flat : ∀ a, ⟪e, signal a⟫ = 0
  orth : ∀ a b, ⟪signal a, signal b⟫ = if a = b then 1 else 0
  space_flat : ∀ w ∈ space, ⟪e, w⟫ = 0
  transverse : ∀ a, ∀ w ∈ space, ⟪signal a, w⟫ = 0
  mem : ∀ b, tag b ∈ space
  norm : ∀ b, b.Legal U → ‖tag b‖ = 1
  coherent : ∀ b, b.Legal U → ∀ c, c.Legal U → b ≠ c → |⟪tag b, tag c⟫| ≤ η
  accuracy : Accuracy U η

namespace Frame
variable (F : Frame U n η) {x y : Node (slots T m)}

def axis (a : Coord (slots T m)) := Sum.elim F.signal F.tag a

def Valid (U : LowerUnits T m C) (a : Coord (slots T m)) : Prop :=
  ∀ b, a = .inr b → b.Legal U

theorem valid_grid (hx : x.Legal U) {a : Coord (slots T m)} (ha : a ∈ x.grid.toFinset) :
    Valid U a := by
  rintro b rfl
  exact hx.dep (Node.of_ref (Node.mem_refs.mpr (.inr (Multiset.mem_toFinset.mp ha))))

theorem signal_unit (a : Axis (slots T m)) : ‖F.signal a‖ = 1 := by
  have h := F.orth a a
  rw [real_inner_self_eq_norm_sq, ite_eq_left rfl] at h
  nlinarith [norm_nonneg (F.signal a)]

theorem axis_unit {a : Coord (slots T m)} (ha : Valid U a) : ‖F.axis a‖ = 1 := by
  cases a with
  | inl a => exact F.signal_unit a
  | inr b => exact F.norm b (ha b rfl)

theorem flat (a : Coord (slots T m)) : ⟪F.e, F.axis a⟫ = 0 := by
  cases a with
  | inl a => exact F.signal_flat a
  | inr b => exact F.space_flat _ (F.mem b)

theorem off_diag {a b : Coord (slots T m)} (ha : Valid U a) (hb : Valid U b) (hne : a ≠ b) :
    |⟪F.axis a, F.axis b⟫| ≤ η := by
  have h := F.accuracy.nonneg
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      have hij : i ≠ j := fun he => hne (congrArg Sum.inl he)
      simpa [axis, F.orth, hij] using h
    | inr y => simpa [axis, F.transverse _ _ (F.mem y)] using h
  | inr x =>
    cases b with
    | inl j =>
      rw [real_inner_comm]
      simpa [axis, F.transverse _ _ (F.mem x)] using h
    | inr y => exact F.coherent _ (ha x rfl) _ (hb y rfl) fun he => hne (congrArg Sum.inr he)

def prediction (g : Guess (slots T m)) := ∑ i, σ T m • F.signal (i, g i)
def correction (z : Grid (slots T m)) := ∑ a ∈ z.toFinset, Grid.value (τ T m) z a • F.axis a
def penalty (s : Finset (Node (slots T m))) := ∑ b ∈ s, b.coeff U • F.tag b
def point (x : Node (slots T m)) := (12 - x.height T m / U.A) • F.e +
  F.prediction x.guess + F.correction x.grid - F.penalty x.path

theorem vertical (x : Node (slots T m)) : ⟪F.e, F.point x⟫ = 12 - x.height T m / U.A := by
  simp [point, prediction, correction, penalty, inner_sub_right, inner_add_right, inner_sum,
    real_inner_smul_right, F.unit, F.signal_flat, F.flat, F.space_flat _ (F.mem _)]

theorem sigma_sq : σ T m ^ 2 = 1 / ((slots T m) : ℝ) := by
  rw [σ, div_pow, one_pow, sq_sqrt (by positivity)]

theorem prediction_norm (g : Guess (slots T m)) : ‖F.prediction g‖ ^ 2 ≤ 1 := by
  have hs := σ_pos U.ht U.hm
  have hn := slots_pos U.ht U.hm
  unfold prediction
  apply (norm_sq_bound (fun _ _ => hs.le) le_rfl (fun i _ => F.signal_unit (i, g i))
    (fun i _ j _ hij => by simp [F.orth, hij])).trans
  simp [sigma_sq, show ((slots T m) : ℝ) ≠ 0 by positivity]

theorem grid_size (hx : x.Legal U) : x.grid.toFinset.card ≤ 4096 * (slots T m) :=
  (Multiset.toFinset_card_le _).trans hx.length

theorem path_size (hx : x.Legal U) : x.path.card ≤ 4096 * (slots T m) := by
  have := slots_pos U.ht U.hm
  exact (card_le_card x.path_subset).trans (hx.limit.trans (by omega))

theorem grid_energy (hx : x.Legal U) : Grid.energy (τ T m) x.grid ≤ 1 :=
  hx.energy.trans (by simpa using pow_le_pow_left₀ U.d_pos.le (show U.d ≤ 1 from min_le_right ..) 2)

theorem correction_norm (hx : x.Legal U) : ‖F.correction x.grid‖ ^ 2 ≤ 2 := by
  apply (norm_bound (s := x.grid.toFinset) (w := Grid.value (τ T m) x.grid) (u := F.axis)
    (fun _ _ => Grid.nonneg (step_pos U).le _ _) F.accuracy.nonneg
    (fun _ ha => F.axis_unit (valid_grid hx ha))
    (fun _ ha _ hb => F.off_diag (valid_grid hx ha) (valid_grid hx hb))
    (F.accuracy.support (grid_size hx))).trans
  exact mul_le_of_le_one_right (by norm_num) (grid_energy hx)

theorem penalty_norm (hx : x.Legal U) : ‖F.penalty x.path‖ ^ 2 ≤ 2 := by
  apply (norm_bound (s := x.path) (w := fun b => b.coeff U) (u := F.tag)
    (fun _ _ => sqrt_nonneg _) F.accuracy.nonneg
    (fun _ ha => F.norm _ (hx.dep (x.path_subset ha)))
    (fun _ ha _ hb => F.coherent _ (hx.dep (x.path_subset ha)) _ (hx.dep (x.path_subset hb)))
    (F.accuracy.support (path_size hx))).trans
  exact mul_le_of_le_one_right (by norm_num) hx.tag_energy

theorem height_le (hx : x.Legal U) : x.height T m / U.A ≤ 1 := by
  rw [div_le_iff₀ U.A_pos, one_mul]
  exact hx.here.budget.trans ((by nlinarith [U.d_pos, show U.d ≤ 1 from min_le_right ..] :
    U.d ^ 2 ≤ U.d).trans (min_le_left ..))

theorem near (hx : x.Legal U) : ‖F.point x - (12 : ℝ) • F.e‖ ≤ 5 := by
  have hh : ‖(-(x.height T m / U.A)) • F.e‖ ≤ 1 := by
    rw [norm_smul, F.unit, mul_one, norm_neg, Real.norm_eq_abs,
      abs_of_pos (div_pos (Node.height_pos (U := U) x) U.A_pos)]
    exact height_le hx
  rw [point, sub_smul, show ∀ a b c d e : Space n, a - b + c + d - e - a = -b + c + d - e
    by intros; abel, ← neg_smul]
  apply (norm_sub_le ..).trans
  apply (add_le_add (norm_add_le ..) le_rfl).trans
  apply (add_le_add (add_le_add (norm_add_le ..) le_rfl) le_rfl).trans
  have hp : ‖F.prediction x.guess‖ ≤ 1 := by nlinarith [F.prediction_norm x.guess]
  have hz : ‖F.correction x.grid‖ ≤ 3 / 2 := by nlinarith [F.correction_norm hx]
  have hw : ‖F.penalty x.path‖ ≤ 3 / 2 := by nlinarith [F.penalty_norm hx]
  linarith

end Frame
end Lemmata.RollingBallRegret.Unknown.Tree
