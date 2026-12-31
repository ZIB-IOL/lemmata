module

public import Lemmata.RollingBallRegret.Unknown.Comparator
public import Mathlib.Tactic

/-! Translate the actual adaptive trace into the one-based padded slots.
The learner controls no calls during the first group. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree
open Finset Classical LowerUnits Windows Minimax
open scoped RealInnerProductSpace
variable {n T m : ℕ} {C η : ℝ} {U : LowerUnits T m C}

abbrev Call (T m : ℕ) := Fin T × Fin m
def slot (i : Call T m) := 2 * m * i.1.val + i.2.val + 1

theorem slot_end {t : ℕ} {i : Call T m} (ht : i.1.val < t) : slot i ≤ 2 * m * t := by
  have hh := Nat.mul_le_mul_left (2 * m) ht
  rw [Nat.mul_succ] at hh
  unfold slot
  omega

theorem slot_lt {i j : Call T m} (h : i.1 < j.1 ∨ (i.1 = j.1 ∧ i.2 < j.2)) :
    slot i < slot j := by
  rcases h with h | ⟨he, h⟩
  · have := slot_end (i := i) (t := j.1.val) h
    unfold slot at *
    omega
  unfold slot
  rw [he]
  omega

theorem slot_injective : Function.Injective (slot (T := T) (m := m)) := by
  intro i j h
  rcases lt_trichotomy i.1 j.1 with h' | h' | h'
  · exact False.elim ((slot_lt (i := i) (j := j) (.inl h')).ne h)
  · apply Prod.ext h'
    unfold slot at h
    rw [h'] at h
    omega
  exact False.elim ((slot_lt (i := j) (j := i) (.inl h')).ne h.symm)

structure Run (U : LowerUnits T m C) (n : ℕ) (η : ℝ) where
  F : Frame U n η
  g : Guess (slots T m)
  P : Strategy (Space n) m

namespace Run
variable (R : Run U n η) {k l : ℕ} {x : Node (slots T m)} {i : Name U}

def query (k : ℕ) := Function.extend slot
  (fun j : Call T m => (R.F.game R.g).env.query R.P j.1 j.2) (fun _ => 0) k

theorem actual (j : Call T m) : R.query (slot j) = (R.F.game R.g).env.query R.P j.1 j.2 :=
  slot_injective.extend_apply _ _ _

def hit (k : ℕ) := R.F.win (R.query k)

theorem origin (h : R.hit k = some i) :
    CallSlot m k ∧ k ≤ (slots T m) ∧ k ∈ univ.image (slot (T := T) (m := m)) := by
  have hn : R.query k ≠ 0 := by
    intro he
    simp [hit, Frame.win, he] at h
  by_cases he : ∃ j : Call T m, slot j = k
  · obtain ⟨j, rfl⟩ := he
    have hz : j.1.val ≠ 0 := by
      intro hz
      apply hn
      rw [R.actual]
      simp [Oblivious.query, prefixQuery, hz]
    refine ⟨⟨j.1, by omega, ?_, ?_⟩, slot_end j.1.isLt, mem_image.mpr ⟨j, mem_univ _, rfl⟩⟩ <;>
      unfold slot <;> omega
  exact False.elim (hn (Function.extend_apply' _ _ _ he))

end Run

/-- A list of names indexed by slots, with at most one entry per call.
The disk records every winner. The averaged oracle only needs to record
a name when it is first marked. -/
structure Ledger (U : LowerUnits T m C) (n : ℕ) (η : ℝ) where
  F : Frame U n η
  g : Guess (slots T m)
  hit : ℕ → Option (Name U)
  origin : ∀ {k i}, hit k = some i →
    CallSlot m k ∧ k ≤ slots T m ∧ k ∈ univ.image (slot (T := T) (m := m))

namespace Ledger
variable (R : Ledger U n η) {k l : ℕ} {x : Node (slots T m)}

def marks (k : ℕ) :=
  (range k).biUnion fun j => ((R.hit j).map (fun i => i.val.deps)).getD ∅

theorem marked_iff : x ∈ R.marks k ↔ ∃ j < k, ∃ i, R.hit j = some i ∧ x ∈ i.val.deps := by
  simp only [marks, mem_biUnion, mem_range]
  apply exists_congr
  intro j
  cases h : R.hit j <;> simp

theorem monotone (h : k ≤ l) : R.marks k ⊆ R.marks l :=
  biUnion_subset_biUnion_of_subset_left _ (range_mono h)

theorem marked (k : ℕ) : Frame.Marked U (R.marks k) := by
  constructor
  · intro x hx b hb
    obtain ⟨j, hj, i, hi, he⟩ := R.marked_iff.mp hx
    exact R.marked_iff.mpr ⟨j, hj, i, hi, Node.closed he hb⟩
  · intro x hx
    obtain ⟨_, _, i, _, he⟩ := R.marked_iff.mp hx
    exact i.property.dep he

def Ordered : Prop := ∀ k i, R.hit k = some i → i.val.refs ⊆ R.marks k

def Unseen : Prop := ∀ k i, R.hit k = some i → ∀ j ∈ Icc 1 (slots T m), k < j →
  let a := (Sum.inl (β := Node (slots T m))) (row U j, R.g (row U j))
  Frame.p T m i.val.guess a = 0 ∧ Grid.value (τ T m) i.val.grid a = 0

end Ledger

namespace Run
variable (R : Run U n η) {k : ℕ} {x : Node (slots T m)}

def ledger : Ledger U n η := ⟨R.F, R.g, R.hit, R.origin⟩
abbrev marks := R.ledger.marks

theorem marked_iff : x ∈ R.marks k ↔ ∃ j < k, ∃ i, R.hit j = some i ∧ x ∈ i.val.deps :=
  R.ledger.marked_iff

def Safe : Prop := ∀ k i, R.hit k = some i →
  R.F.Hidden (-unitDirection (R.query k)) (R.marks k)

abbrev Unseen : Prop := R.ledger.Unseen

end Run
end Lemmata.RollingBallRegret.Unknown.Tree
