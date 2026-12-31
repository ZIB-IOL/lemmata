module

public import Lemmata.RollingBallRegret.Unknown.WindowAxes
public import Mathlib.Tactic

/-! The increase of squared correction on any subset is bounded by the
full increase. On a window we can start at the last old ancestor, since
its guess and correction vanish on all recent axes. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree
open Finset Classical LowerUnits Windows Minimax Node Real
variable {n T m : ℕ} {C η : ℝ} {U : LowerUnits T m C}

theorem Grid.restrict {N : ℕ} {z w : Grid N} {t : ℝ} (ht : 0 ≤ t) (hw : w ≤ z)
    (s : Finset (Coord N)) :
    (∑ a ∈ s, Grid.value t z a ^ 2) - (∑ a ∈ s, Grid.value t w a ^ 2) ≤
      Grid.energy t z - Grid.energy t w := by
  let r := s ∪ z.toFinset
  rw [← Grid.sum_eq (s := r) (z := z) (fun _ h => mem_union_right _ (Multiset.mem_toFinset.mpr h)),
    ← Grid.sum_eq (s := r) (z := w) (fun _ h =>
      mem_union_right _ (Multiset.mem_toFinset.mpr (Multiset.mem_of_le hw h))),
    ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun a _ _ =>
    sub_nonneg.mpr (pow_le_pow_left₀ (Grid.nonneg ht w a) (Grid.mono ht hw a) 2)

namespace Ledger
variable (R : Ledger U n η) {x y : Node (slots T m)} {t i k : ℕ}

def tailPath (t i : ℕ) (x : Node (slots T m)) := x.path.filter fun b => 2 * m * t - 2 ^ i < R.time b

theorem delta_nonneg (hx : x.Legal U) : 0 ≤ x.delta T m :=
  (sq_nonneg _).trans hx.delta_lower

theorem tail_bounds (hx : x.Legal U) (t i : ℕ) :
    0 ≤ ∑ y ∈ R.tailPath t i x, y.delta T m ∧
    ∑ y ∈ R.tailPath t i x, y.delta T m ≤ x.height T m := by
  refine ⟨sum_nonneg (fun _ h => delta_nonneg (hx.dep (x.path_subset (mem_filter.mp h).1))), ?_⟩
  rw [← x.telescope T m]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ h _ => delta_nonneg (hx.dep (x.path_subset h)))

variable {R} (ord : R.Ordered) (unseen : R.Unseen)
include ord unseen

theorem old_zero (ht : t ∈ endpoints T m) (hx : x ∈ R.marks k)
    (old : R.time x ≤ 2 * m * t - 2 ^ i) {a : Coord (slots T m)} (ha : a ∈ R.coords t i) :
    Frame.p T m x.guess a = 0 ∧ Grid.value (τ T m) x.grid a = 0 := by
  rcases mem_union.mp ha with h | h <;> obtain ⟨b, hb, rfl⟩ := mem_image.mp h
  · obtain ⟨_, he, hn⟩ := ord.born hx
    obtain ⟨j, hj, hj'⟩ := (R.birth_spec he).1
    have hu := unseen _ _ hj b (Signals.inside ht hb) (old.trans_lt (mem_Ioc.mp hb).1)
    rw [hj', hn] at hu
    exact hu
  · refine ⟨rfl, Grid.zero ?_⟩
    intro h
    have hl := ord.strict hx (y := R.node b) (mem_refs.mpr (.inr h))
    rw [(R.birth_spec (mem_filter.mp hb).1).2] at hl
    exact (mem_Ioc.mp (R.recent_sub t i hb)).1.not_ge (hl.le.trans old)

/-- Simultaneous bounds on prediction and grid, by induction up to the
first pre-window node. The same tail pays for both terms. -/
theorem suffix_energy (ht : t ∈ endpoints T m) (hi : i ∈ U.levels)
    {x : Node (slots T m)} (hx : x ∈ R.marks k) :
    (∑ a ∈ R.coords t i, Frame.p T m x.guess a ^ 2) ≤
      (∑ y ∈ R.tailPath t i x, y.delta T m) ∧
    (∑ a ∈ R.coords t i, Grid.value (τ T m) x.grid a ^ 2) ≤
      ∑ y ∈ R.tailPath t i x, y.delta T m := by
  have hl := (R.marked k).legal x hx
  rcases le_or_gt (R.time x) (2 * m * t - 2 ^ i) with old | new
  · have he {a} (ha : a ∈ R.coords t i) := old_zero ord unseen ht hx old ha
    have hn := (R.tail_bounds hl t i).1
    constructor
    · rw [sum_eq_zero (s := R.coords t i) (fun a ha => by rw [(he ha).1]; norm_num)]
      exact hn
    · rw [sum_eq_zero (s := R.coords t i) (fun a ha => by rw [(he ha).2]; norm_num)]
      exact hn
  rw [tailPath, path_eq, filter_insert, ite_eq_left new,
    sum_insert (fun h => new_tag x (mem_filter.mp h).1)]
  cases hp : x.parent with
  | none =>
    simp only [trail, Option.map_none, Option.getD_none, filter_empty, sum_empty, add_zero,
      delta, prev, hp, sub_zero]
    refine ⟨(R.guess_energy ht hi x).trans x.sigma_le, ?_⟩
    have h := Grid.restrict (step_pos U).le (show (0 : Grid (slots T m)) ≤ x.grid from bot_le) (R.coords t i)
    simp [Grid.energy, Grid.value] at h
    unfold height
    apply h.trans
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (σ_pos U.ht U.hm).le) (by positivity)
  | some p =>
    have hy := (R.marked k).closed x hx (of_ref (parent_ref hp))
    obtain ⟨hg, hz⟩ := suffix_energy (x := p) ht hi hy
    obtain ⟨hguess, hgrid⟩ := hl.here.inherit_step _ hp
    rw [hguess]
    constructor
    · exact le_add_of_nonneg_of_le (delta_nonneg hl) hg
    change _ ≤ x.delta T m + ∑ y ∈ R.tailPath t i p, y.delta T m
    have hh : x.delta T m = Grid.energy (τ T m) x.grid - Grid.energy (τ T m) p.grid +
        τ T m ^ 2 := by
      rw [delta, prev, hp, Option.map_some, Option.getD_some, height, height, depth x,
        hp, show trail (some p) = p.path from rfl, Nat.cast_add, Nat.cast_one]
      ring
    linarith only [hz, hh, sq_nonneg (τ T m), Grid.restrict (step_pos U).le hgrid (R.coords t i)]
termination_by sizeOf x
decreasing_by exact smaller (parent_ref hp)

end Ledger
end Lemmata.RollingBallRegret.Unknown.Tree
