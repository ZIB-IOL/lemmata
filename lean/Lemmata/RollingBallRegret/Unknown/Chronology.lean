module

public import Lemmata.RollingBallRegret.Unknown.SlotTrace
public import Mathlib.Tactic

/-! Earliest occurrences in the adaptive transcript. Before a tag is
first disclosed, no winning grid or parent can refer to it. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree.Ledger
open Finset Classical LowerUnits Windows Minimax Node
variable {n T m : ℕ} {C η : ℝ} {U : LowerUnits T m C} (R : Ledger U n η)
  {k l : ℕ} {x y : Node (slots T m)} {i : Name U}

def Occurs (x : Node (slots T m)) (k : ℕ) := ∃ i, R.hit k = some i ∧ i.val = x

def time (x : Node (slots T m)) :=
  if h : ∃ k, R.Occurs x k then Nat.find h else 0

def B : Finset ℕ := (univ.image (slot (T := T) (m := m))).filter fun k =>
  ∃ i, R.hit k = some i ∧ R.time i.val = k

def node (k : ℕ) := ((R.hit k).map Subtype.val).getD (Node.first R.g 0)

theorem birth_spec (hk : k ∈ R.B) :
    (∃ i, R.hit k = some i ∧ i.val = R.node k) ∧ R.time (R.node k) = k := by
  obtain ⟨i, hi, he⟩ := (mem_filter.mp hk).2
  simp [node, hi, he]

theorem birth_legal (hk : k ∈ R.B) : (R.node k).Legal U := by
  obtain ⟨i, _, he⟩ := (R.birth_spec hk).1
  exact he ▸ i.property

theorem birth_call (hk : k ∈ R.B) : CallSlot m k := by
  obtain ⟨i, hi, _⟩ := (R.birth_spec hk).1
  exact (R.origin hi).1

theorem birth_count : R.B.card ≤ m * T := by
  apply (card_filter_le ..).trans
  apply card_image_le.trans
  simp [Call, mul_comm]

theorem node_inj (hk : k ∈ R.B) (hl : l ∈ R.B) (he : R.node k = R.node l) : k = l := by
  rw [← (R.birth_spec hk).2, he, (R.birth_spec hl).2]

theorem at_birth (hx : R.Occurs x k) :
    R.time x ≤ k ∧ R.time x ∈ R.B ∧ R.node (R.time x) = x := by
  have he : ∃ j, R.Occurs x j := ⟨k, hx⟩
  have ha : R.time x = Nat.find he := dite_eq_left he
  obtain ⟨i, hi, rfl⟩ : R.Occurs x (R.time x) := ha.symm ▸ Nat.find_spec he
  exact ⟨ha.le.trans (Nat.find_min' he hx),
    mem_filter.mpr ⟨(R.origin hi).2.2, i, hi, rfl⟩, by simp [node, hi]⟩

theorem after_hit (hi : R.hit k = some i) : i.val ∈ R.marks (k + 1) :=
  R.marked_iff.mpr ⟨k, by omega, i, hi, self_mem _⟩

theorem next (k : ℕ) :
    R.marks (k + 1) = R.marks k ∪ ((R.hit k).map (fun i => i.val.deps)).getD ∅ := by
  rw [marks, range_add_one, biUnion_insert, union_comm]
  rfl

namespace Ordered
variable {R} (ord : R.Ordered)
include ord

theorem earlier (hi : R.hit k = some i) (hy : y ∈ i.val.refs) : y ∈ R.marks k :=
  ord k i hi hy

theorem update (hi : R.hit k = some i) :
    R.marks (k + 1) = insert i.val (R.marks k) := by
  rw [R.next, hi]
  exact Subset.antisymm
    (union_subset (subset_insert ..) (deps_subset (R.marked k).closed (ord k i hi)))
    (insert_subset (mem_union_right _ i.val.self_mem) subset_union_left)

theorem born (hx : x ∈ R.marks k) :
    R.time x < k ∧ R.time x ∈ R.B ∧ R.node (R.time x) = x := by
  induction k with
  | zero => simp [marks] at hx
  | succ k ih =>
    by_cases h : x ∈ R.marks k
    · exact ⟨Nat.lt_succ_of_lt (ih h).1, (ih h).2⟩
    cases he : R.hit k with
    | none => rw [R.next, he] at hx; simp [h] at hx
    | some i =>
      rw [ord.update he] at hx
      have heq := (mem_insert.mp hx).resolve_right h
      obtain ⟨hl, hm⟩ := R.at_birth (x := x) (k := k) ⟨i, he, heq.symm⟩
      exact ⟨Nat.lt_succ_of_le hl, hm⟩

theorem strict (hx : x ∈ R.marks k) (hy : y ∈ x.refs) : R.time y < R.time x := by
  obtain ⟨_, hb, he⟩ := ord.born hx
  obtain ⟨i, hi, he'⟩ := (R.birth_spec hb).1
  rw [← he, ← he'] at hy
  exact (ord.born (ord.earlier hi hy)).1

end Ordered
end Lemmata.RollingBallRegret.Unknown.Tree.Ledger

namespace Lemmata.RollingBallRegret.Unknown.Tree.Run
open Finset Classical LowerUnits Windows Minimax Node
variable {n T m : ℕ} {C η : ℝ} {U : LowerUnits T m C} (R : Run U n η)
  {k : ℕ} {i : Name U}

namespace Safe
variable {R} (safe : R.Safe)
include safe

theorem count (k : ℕ) (hk : 0 < k) : (R.marks k).card < k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [marks, R.ledger.next]
    change (R.marks k ∪ ((R.hit k).map (fun i => i.val.deps)).getD ∅).card < k + 1
    cases he : R.hit k with
    | none =>
      simp only [Option.map_none, Option.getD_none, union_empty]
      by_cases h : k = 0
      · simp [h, marks, Ledger.marks]
      exact Nat.lt_succ_of_lt (ih (by omega))
    | some i =>
      obtain ⟨⟨r, _, h, _⟩, hu, _⟩ := R.origin he
      have hh := ih (by omega)
      have hb := (R.F.selected he).2
      change (R.marks k ∪ i.val.deps).card < k + 1
      rw [(hb.one_birth (safe _ _ he) (R.ledger.marked k) (hh.le.trans hu)).1]
      exact Nat.lt_succ_of_le ((card_insert_le ..).trans hh)

theorem room (hi : R.hit k = some i) : (R.marks k).card < (slots T m) := by
  obtain ⟨⟨_, _, h, _⟩, hu, _⟩ := R.origin hi
  exact (safe.count k (by omega)).trans_le hu

theorem ordered : R.ledger.Ordered :=
  fun k i hi => (R.F.selected hi).2.refs_marked (safe k i hi) (R.ledger.marked k) (safe.room hi).le

theorem rounded (hi : R.hit k = some i)
    (low : i.val.height T m ≤ U.d ^ 2 / 4) :
    R.F.Step i.val ((R.F.disk.oracle U.pos.le).answer (R.query k)) := by
  obtain ⟨ha, hb⟩ := R.F.selected hi
  rw [ha]
  exact hb.grid_step (safe k i hi) (R.ledger.marked k) (safe.room hi) low

end Safe
end Lemmata.RollingBallRegret.Unknown.Tree.Run
