module

public import Lemmata.RollingBallRegret.Unknown.TagEnergy
public import Mathlib.Tactic

/-! Local edits of the last record. In particular skipping a parent
does not discard a reference to its tag made by the final grid. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree.Node
open Finset Classical LowerUnits Real
variable {N T m : ℕ} {C : ℝ} {U : LowerUnits T m C} {x y b : Node N}
  {p : Option (Node N)} {g : Guess N} {z : Grid N} {c : Copy N} {s : Finset (Node N)}

theorem legal_make (hs : Closed s) (hv : ∀ b ∈ s, b.Legal U) (hn : s.card ≤ N)
    (hp : ∀ b, p = some b → b ∈ s ∧ g = b.guess ∧ b.grid ≤ z)
    (hz : ∀ b, Sum.inr b ∈ z → b ∈ s)
    (hh : (make p g z c).height T m ≤ U.d ^ 2) : (make p g z c).Legal U := by
  have href : (make p g z c).refs ⊆ s := by
    intro b hb
    rw [mem_refs, make_parent, make_grid] at hb
    exact hb.elim (fun h => (hp b h).1) (hz b)
  have he := deps_subset hs href
  refine ⟨?_, (card_le_card he).trans ((card_insert_le ..).trans (by omega))⟩
  intro b hb
  rcases mem_insert.mp (he hb) with rfl | h
  · refine ⟨by rw [make_grid]; rfl, hh, fun y hy => ?_⟩
    rw [make_grid, make_guess]
    exact (hp y hy).2
  exact (hv _ h).here

def first (g : Guess N) (c : Copy N) := make none g 0 c

@[simp] theorem first_height (g : Guess N) (c : Copy N) :
    (first g c).height T m = σ T m + τ T m ^ 2 := by
  rw [height, depth]
  simp [first, trail, Grid.energy]

theorem first_legal (U : LowerUnits T m C) (g : Guess N) (c : Copy N) :
    (first g c).Legal U := by
  apply legal_make (s := ∅) (by simp [Closed]) (by simp) (by simp) (by simp) (by simp)
  exact (first_height g c).le.trans (small_step U).1

def skip (x y : Node N) (c : Copy N) := make y.parent x.guess x.grid c
def eraseTag (x b : Node N) (c : Copy N) := make x.parent x.guess (Grid.drop x.grid (.inr b)) c

theorem skip_height (T m : ℕ) (h : x.parent = some y) (c : Copy N) :
    (skip x y c).height T m + τ T m ^ 2 = x.height T m := by
  rw [height, height, depth, depth x, h, show trail (some y) = y.path from rfl, depth y,
    skip, make_parent, make_grid]
  push_cast
  ring

theorem erase_height (T m : ℕ) (h : Sum.inr b ∈ x.grid) (c : Copy N) :
    (eraseTag x b c).height T m + Grid.value (τ T m) x.grid (.inr b) ^ 2 = x.height T m := by
  rw [height, height, depth, depth x, eraseTag, make_parent, make_grid]
  linarith only [Grid.energy_drop (t := τ T m) h]

namespace Legal
variable (hx : x.Legal U)
include hx

theorem room : (x.deps.erase x).card ≤ N := by
  rw [card_erase_of_mem x.self_mem]
  exact Nat.sub_le_iff_le_add.mpr hx.limit

theorem skip_ok (h : x.parent = some y) (c : Copy N) : (skip x y c).Legal U := by
  refine legal_make (closed_erase x) (fun _ hb => hx.dep (mem_erase.mp hb).2) hx.room
    (fun p hp => ?_) (fun b hb => ?_) ?_
  · obtain ⟨hg, hz⟩ := hx.here.inherit_step _ h
    obtain ⟨he, hl⟩ := (hx.up h).here.inherit_step _ hp
    exact ⟨before (parent_ref h) (of_ref (parent_ref hp)), hg.trans he, hl.trans hz⟩
  · exact before (mem_refs.mpr (.inr hb)) b.self_mem
  · exact (le_add_of_nonneg_right (sq_nonneg _)).trans
      ((skip_height T m h c).le.trans hx.here.budget)

theorem erase_ok (h : Sum.inr b ∈ x.grid)
    (absent : ∀ y, x.parent = some y → b ∉ y.deps) (c : Copy N) :
    (eraseTag x b c).Legal U ∧ (eraseTag x b c).height T m + τ T m ^ 2 ≤ x.height T m := by
  constructor
  · refine legal_make (closed_erase x) (fun _ hb => hx.dep (mem_erase.mp hb).2) hx.room
      (fun p hp => ?_) (fun i hi => ?_) ?_
    · obtain ⟨hg, hz⟩ := hx.here.inherit_step _ hp
      refine ⟨before (parent_ref hp) p.self_mem, hg, Multiset.le_iff_count.mpr fun a => ?_⟩
      rw [Grid.drop, Multiset.count_filter]
      split_ifs with ha
      · exact Multiset.le_iff_count.mp hz _
      push Not at ha
      subst a
      exact (Multiset.count_eq_zero.mpr fun he => absent _ hp (of_ref (mem_refs.mpr (.inr he)))).le
    · exact before (mem_refs.mpr (.inr (Multiset.mem_filter.mp hi).1)) i.self_mem
    · exact (le_add_of_nonneg_right (sq_nonneg _)).trans
        ((erase_height T m h c).le.trans hx.here.budget)
  rw [← erase_height T m h c]
  exact add_le_add le_rfl (pow_le_pow_left₀ (step_pos U).le (Grid.lower (step_pos U).le h) 2)

end Legal

def child (x : Node N) (a : Coord N) (c : Copy N) := make (some x) x.guess (a ::ₘ x.grid) c

theorem child_height (T m : ℕ) (x : Node N) (a : Coord N) (c : Copy N) :
    (child x a c).height T m = x.height T m + 2 * τ T m * Grid.value (τ T m) x.grid a +
      2 * τ T m ^ 2 := by
  rw [height, height, depth, child, make_parent, make_grid, Grid.energy_add,
    show trail (some x) = x.path from rfl, Nat.cast_add, Nat.cast_one]
  ring

theorem child_ok (low : x.height T m ≤ U.d ^ 2 / 4)
    (hs : Closed s) (hv : ∀ b ∈ s, b.Legal U) (hn : s.card ≤ N) (hm : x ∈ s)
    (a : Coord N) (ha : ∀ b, a = .inr b → b ∈ s) (c : Copy N) : (child x a c).Legal U := by
  apply legal_make hs hv hn
  · intro b hb
    cases hb
    exact ⟨hm, rfl, Multiset.le_cons_self ..⟩
  · intro b hb
    rcases Multiset.mem_cons.mp hb with he | he
    · exact ha _ he.symm
    exact hs _ hm (of_ref (mem_refs.mpr (.inr he)))
  rw [← child, child_height]
  have ht := step_pos U
  have hd := U.d_pos
  have hl := (small_step U).2
  have hz : Grid.value (τ T m) x.grid a ≤ U.d / 2 := by
    unfold height at low
    nlinarith only [Grid.le_energy (τ T m) x.grid a, low, hd, σ_pos U.ht U.hm,
      show (0 : ℝ) ≤ x.path.card * τ T m ^ 2 by positivity]
  nlinarith only [low, mul_le_mul_of_nonneg_left hz ht.le,
    mul_le_mul_of_nonneg_right hl hd.le, pow_le_pow_left₀ ht.le hl 2, sq_nonneg U.d]

end Lemmata.RollingBallRegret.Unknown.Tree.Node
