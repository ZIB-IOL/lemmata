module

public import Lemmata.RollingBallRegret.Unknown.Lineage
public import Mathlib.Tactic

/-! The depth charge pays for a fresh negative tag even when no grid
coordinate changes. Heights telescope on the parent path only. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree.Node
open Finset Classical LowerUnits Real
variable {N T m : ℕ} {C : ℝ} {U : LowerUnits T m C} {x y : Node N}

theorem telescope (T m : ℕ) (x : Node N) :
    ∑ y ∈ x.path, y.delta T m = x.height T m := by
  rw [path_eq, sum_insert (new_tag x), delta, prev]
  cases hp : x.parent with
  | none => simp [trail]
  | some p =>
    change x.height T m - p.height T m + ∑ y ∈ p.path, y.delta T m = _
    rw [telescope T m p, sub_add_cancel]
termination_by sizeOf x
decreasing_by exact smaller (parent_ref hp)

namespace Legal

theorem coeff_sq (hx : x.Legal U) :
    U.J * x.coeff U ^ 2 = x.delta T m / x.height T m := by
  have hh := height_pos (U := U) x
  have hj := zero_lt_one.trans_le U.one_le_J
  have hd := (sq_nonneg _).trans hx.delta_lower
  rw [coeff, sq_sqrt (by positivity)]
  field_simp

theorem log_cost {x : Node N} (hx : x.Legal U) :
    U.J * (∑ y ∈ x.path, y.coeff U ^ 2) ≤ 1 + log (x.height T m / σ T m) := by
  have hs := σ_pos U.ht U.hm
  have hh := height_pos (U := U) x
  rw [path_eq, sum_insert (new_tag x), mul_add, hx.coeff_sq, delta, prev]
  cases hp : x.parent with
  | none =>
    simp only [Option.map_none, Option.getD_none, trail, sum_empty, mul_zero,
      add_zero, sub_zero, div_self hh.ne']
    exact le_add_of_nonneg_right (log_nonneg ((one_le_div hs).mpr x.sigma_le))
  | some p =>
    have ph := height_pos (U := U) p
    have ih := log_cost (x := p) (hx.up hp)
    have h := log_le_sub_one_of_pos (div_pos ph hh)
    rw [log_div ph.ne' hh.ne'] at h
    rw [log_div ph.ne' hs.ne'] at ih
    change (x.height T m - p.height T m) / x.height T m +
      U.J * (∑ y ∈ p.path, y.coeff U ^ 2) ≤ _
    rw [sub_div, div_self hh.ne', log_div hh.ne' hs.ne']
    linarith
termination_by sizeOf x
decreasing_by exact smaller (parent_ref hp)

theorem tag_energy (hx : x.Legal U) : ∑ y ∈ x.path, y.coeff U ^ 2 ≤ 1 := by
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le U.one_le_J)
  rw [mul_one]
  apply hx.log_cost.trans
  exact add_le_add le_rfl (log_le_log (div_pos (height_pos (U := U) _) (σ_pos U.ht U.hm))
    (div_le_div_of_nonneg_right hx.here.budget (σ_pos U.ht U.hm).le))

theorem coeff_le (hx : x.Legal U) : x.coeff U ≤ 1 := by
  have h : x ∈ x.path := by rw [path_eq]; exact mem_insert_self ..
  have he := (single_le_sum (f := fun b => b.coeff U ^ 2) (fun _ _ => sq_nonneg _) h).trans
    hx.tag_energy
  nlinarith

theorem grid_le (hx : x.Legal U) (a : Coord N) : Grid.value (τ T m) x.grid a ≤ 1 := by
  have h := (Grid.le_energy _ _ a).trans hx.energy
  have := pow_le_pow_left₀ U.d_pos.le (show U.d ≤ 1 from min_le_right ..) 2
  nlinarith

end Legal
end Lemmata.RollingBallRegret.Unknown.Tree.Node
