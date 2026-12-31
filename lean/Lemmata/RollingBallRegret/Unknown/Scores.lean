module

public import Lemmata.RollingBallRegret.Unknown.Displayed
public import Mathlib.Tactic

/-! Exact changes to the displayed support score. The comparison
between two nodes sharing their guess cancels all older penalties. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree.Frame
open Finset Classical Real LowerUnits Minimax Node
open scoped RealInnerProductSpace
variable {n T m : ℕ} {C η : ℝ} {U : LowerUnits T m C} (F : Frame U n η)
  {x y : Node (slots T m)} {v : Space n} {s : Finset (Node (slots T m))}

theorem correction_sum {z : Grid (slots T m)} {r : Finset (Coord (slots T m))} (h : ∀ a ∈ z, a ∈ r) :
    F.correction z = ∑ a ∈ r, Grid.value (τ T m) z a • F.axis a :=
  sum_subset (fun a ha => h a (Multiset.mem_toFinset.mp ha)) fun a _ ha => by
    rw [Grid.zero (Multiset.mem_toFinset.not.mp ha), zero_smul]

theorem correction_drop {a : Coord (slots T m)} {z : Grid (slots T m)} (h : a ∈ z) :
    F.correction (Grid.drop z a) + Grid.value (τ T m) z a • F.axis a = F.correction z := by
  have he : ∑ b ∈ z.toFinset, (if b = a then Grid.value (τ T m) z b • F.axis b else 0) =
      Grid.value (τ T m) z a • F.axis a := by simp [h]
  rw [F.correction_sum (r := z.toFinset) (z := Grid.drop z a)
    (fun _ hb => Multiset.mem_toFinset.mpr (Multiset.mem_filter.mp hb).1),
    ← he, ← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  rw [Grid.value_drop]
  split <;> simp

theorem correction_add (a : Coord (slots T m)) (z : Grid (slots T m)) :
    F.correction (a ::ₘ z) = F.correction z + τ T m • F.axis a := by
  let r := (a ::ₘ z).toFinset
  have he : ∑ b ∈ r, (if b = a then τ T m • F.axis b else 0) = τ T m • F.axis a :=
    by simp [r]
  rw [F.correction_sum (r := r) (z := z) (fun b hb => by simp [r, hb]), ← he, ← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  rw [Grid.value_add, add_smul]
  split <;> simp

def price (v : Space n) (x : Node (slots T m)) := x.coeff U * ⟪v, F.tag x⟫

theorem penalty_step (v : Space n) (x : Node (slots T m)) :
    ⟪v, F.penalty x.path⟫ = F.price v x + ⟪v, F.penalty (trail x.parent)⟫ := by
  rw [path_eq, penalty, sum_insert (new_tag x), inner_add_right, real_inner_smul_right]
  rfl

theorem score (v : Space n) (x : Node (slots T m)) :
    ⟪v, F.point x⟫ = (12 - x.height T m / U.A) * ⟪v, F.e⟫ +
      ⟪v, F.prediction x.guess⟫ + ⟪v, F.correction x.grid⟫ -
      (F.price v x + ⟪v, F.penalty (trail x.parent)⟫) := by
  rw [point, inner_sub_right, inner_add_right, inner_add_right, real_inner_smul_right, F.penalty_step]

/-- Every legal but as yet unmarked tag has small projection. -/
def Hidden (v : Space n) (s : Finset (Node (slots T m))) :=
  ∀ x, x.Legal U → x ∉ s → |⟪v, F.tag x⟫| ≤ η

variable {F}

theorem Hidden.price_bound (h : F.Hidden v s) (hx : x.Legal U) (hn : x ∉ s) :
    |F.price v x| ≤ η := by
  rw [price, abs_mul, abs_of_nonneg (show 0 ≤ x.coeff U from sqrt_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) hx.coeff_le).trans (h _ hx hn)

theorem Best.gain (h : F.Best v x) (hh : y.height T m + τ T m ^ 2 ≤ x.height T m) :
    3 * η < ((12 - y.height T m / U.A) - (12 - x.height T m / U.A)) * ⟪v, F.e⟫ := by
  have ht := F.accuracy.strict
  have hv := h.upward
  have ha := U.A_pos
  have hs : 6 * η < (x.height T m - y.height T m) / U.A :=
    (lt_div_iff₀ ha).mpr (by linarith)
  have he := mul_le_mul_of_nonneg_left hv.le (show 0 ≤ (x.height T m - y.height T m) / U.A from
    (by linarith [F.accuracy.nonneg]))
  rw [sub_div] at hs he
  linarith

end Lemmata.RollingBallRegret.Unknown.Tree.Frame
