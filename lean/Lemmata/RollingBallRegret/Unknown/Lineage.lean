module

public import Lemmata.RollingBallRegret.Unknown.Coordinates
public import Mathlib.Tactic

/-! Legal records are checked throughout the dependency closure, even
on branches not visited by the parent path. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree.Node
open Finset Classical LowerUnits Real
variable {N T m : ℕ} {C : ℝ} {U : LowerUnits T m C} {x y b : Node N}

def path : Node N → Finset (Node N)
  | .mk none g z c => {Node.mk none g z c}
  | .mk (some p) g z c => insert (Node.mk (some p) g z c) p.path

def trail (p : Option (Node N)) : Finset (Node N) := (p.map path).getD ∅

theorem path_eq (x : Node N) : x.path = insert x (trail x.parent) := by
  cases x with
  | mk p g l c => cases p <;> rfl

theorem parent_ref (h : x.parent = some y) : y ∈ x.refs := mem_refs.mpr (.inl h)

theorem path_subset (x : Node N) : x.path ⊆ x.deps := by
  rw [path_eq, insert_subset_iff]
  refine ⟨self_mem _, ?_⟩
  cases hp : x.parent with
  | none => exact empty_subset _
  | some p => exact Subset.trans (path_subset p) (sub_of_ref (parent_ref hp))
termination_by sizeOf x
decreasing_by exact smaller (parent_ref hp)

theorem earlier (x : Node N) : trail x.parent ⊆ x.deps.erase x := by
  cases hp : x.parent with
  | none => exact empty_subset _
  | some p => exact Subset.trans (path_subset p) (before (parent_ref hp))

theorem new_tag (x : Node N) : x ∉ trail x.parent :=
  fun h => (mem_erase.mp (earlier x h)).1 rfl

theorem depth (x : Node N) : x.path.card = (trail x.parent).card + 1 := by
  rw [path_eq, card_insert_of_notMem (new_tag x)]

def height (T m : ℕ) (x : Node N) :=
  σ T m + Grid.energy (τ T m) x.grid + x.path.card * τ T m ^ 2

def prev (T m : ℕ) (x : Node N) := (x.parent.map (height T m)).getD 0
def delta (T m : ℕ) (x : Node N) := x.height T m - x.prev T m
def coeff (U : LowerUnits T m C) (x : Node N) := √(x.delta T m / (U.J * x.height T m))

structure Fits (U : LowerUnits T m C) (x : Node N) : Prop where
  canonical : x.steps = x.grid.toList
  budget : x.height T m ≤ U.d ^ 2
  inherit_step : ∀ p, x.parent = some p → x.guess = p.guess ∧ p.grid ≤ x.grid

structure Legal (U : LowerUnits T m C) (x : Node N) : Prop where
  fits : ∀ y ∈ x.deps, y.Fits U
  limit : x.deps.card ≤ N + 1

theorem sigma_le (x : Node N) : σ T m ≤ x.height T m :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right (Grid.energy_nonneg ..)) (by positivity)

include U in
theorem height_pos (x : Node N) : 0 < x.height T m := (σ_pos U.ht U.hm).trans_le x.sigma_le

namespace Legal
variable (hx : x.Legal U)
include hx

theorem here : x.Fits U := hx.fits _ (self_mem _)

theorem dep (h : y ∈ x.deps) : y.Legal U :=
  ⟨fun _ ha => hx.fits _ (closed h ha), (card_le_card (closed h)).trans hx.limit⟩

theorem up (h : x.parent = some y) : y.Legal U := hx.dep (of_ref (parent_ref h))

theorem energy : Grid.energy (τ T m) x.grid ≤ U.d ^ 2 := by
  have hb := hx.here.budget
  unfold height at hb
  linarith only [hb, σ_pos U.ht U.hm,
    show (0 : ℝ) ≤ x.path.card * τ T m ^ 2 by positivity]

theorem length : x.steps.length ≤ 4096 * slots T m := by
  have h := (Grid.steps_le (step_pos U).le x.grid).trans hx.energy
  have hh : U.d ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ U.d_pos.le (show U.d ≤ 1 from min_le_right ..) 2
  have hn := slots_pos U.ht U.hm
  have hs := h.trans hh
  rw [step_sq, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul] at hs
  change x.grid.card ≤ _
  exact_mod_cast hs

theorem rise (h : x.parent = some y) :
    y.height T m + τ T m ^ 2 ≤ x.height T m := by
  have hg := Grid.energy_mono (step_pos U).le (hx.here.inherit_step _ h).2
  unfold height
  rw [depth x, h, show trail (some y) = y.path from rfl, Nat.cast_add, Nat.cast_one]
  linarith

theorem delta_lower : τ T m ^ 2 ≤ x.delta T m := by
  unfold delta prev
  cases h : x.parent with
  | none =>
    simp only [Option.map_none, Option.getD_none, sub_zero, height, depth x,
      Nat.cast_add, Nat.cast_one]
    linarith only [σ_pos U.ht U.hm, Grid.energy_nonneg (τ T m) x.grid,
      show (0 : ℝ) ≤ (trail x.parent).card * τ T m ^ 2 by positivity]
  | some y =>
    change τ T m ^ 2 ≤ x.height T m - y.height T m
    linarith [hx.rise h]

end Legal

theorem Legal.on_path {x y : Node N} (hx : x.Legal U) (h : y ∈ x.path) :
    x.guess = y.guess ∧ y.grid ≤ x.grid ∧ y.height T m ≤ x.height T m := by
  rw [path_eq] at h
  rcases mem_insert.mp h with rfl | hy
  · exact ⟨rfl, le_rfl, le_rfl⟩
  cases hp : x.parent with
  | none => simp [hp, trail] at hy
  | some p =>
    rw [hp] at hy
    obtain ⟨hg, hz, hh⟩ := Legal.on_path (x := p) (hx.up hp) hy
    obtain ⟨he, hl⟩ := hx.here.inherit_step _ hp
    exact ⟨he.trans hg, hz.trans hl, hh.trans (by linarith [hx.rise hp, sq_nonneg (τ T m)])⟩
termination_by sizeOf x
decreasing_by exact smaller (parent_ref hp)

end Lemmata.RollingBallRegret.Unknown.Tree.Node
