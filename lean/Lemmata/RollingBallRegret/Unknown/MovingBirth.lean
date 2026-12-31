module

public import Lemmata.RollingBallRegret.Unknown.MovingBest
public import Mathlib.Tactic

/-! Mark the dependencies of all active nodes. Even though a reply can
be a nontrivial average, a slot disclosing any new name returns it alone. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree
open Finset Classical LowerUnits Private
open scoped RealInnerProductSpace
variable {n T m : ℕ} {C : ℝ} {U : LowerUnits T m C}

structure MovingRun (U : LowerUnits T m C) (n : ℕ) (α : Type := Fin (size U)) where
  F : Frame U n (tolerance T m)
  w : Name U → α
  g : Guess (slots T m)
  P : Strategy (Space n) m

namespace MovingRun
variable {α : Type} [Private.HeightSource U α] (R : MovingRun U n α) {k : ℕ} {x : Node (slots T m)}

def query (c : Call T m) := (R.F.movingGame R.w R.g).env.query R.P c.1 c.2

def active (c : Call T m) (i : Name U) :=
  R.query c ≠ 0 ∧ (R.F.moving R.w).Active (order U) (unitDirection (R.query c)) i

def marks (k : ℕ) :=
  (univ.filter fun c : Call T m => slot c < k).biUnion fun c =>
    (univ.filter (R.active c)).biUnion fun i => i.val.deps

theorem mem : x ∈ R.marks k ↔
    ∃ c, slot c < k ∧ ∃ i, R.active c i ∧ x ∈ i.val.deps := by
  simp [marks]

theorem marked (k : ℕ) : Frame.Marked U (R.marks k) := by
  constructor
  · intro x hx b hb
    obtain ⟨c,hc,i,hi,he⟩ := R.mem.mp hx
    exact R.mem.mpr ⟨c,hc,i,hi,Node.closed he hb⟩
  · intro x hx
    obtain ⟨_,_,i,_,he⟩ := R.mem.mp hx
    exact i.property.dep he

def Safe : Prop :=
  ∀ c b, |⟪-R.F.replayDir R.w R.g R.P b c,R.F.tag b.val⟫| ≤ tolerance T m

theorem replay (c : Call T m) (b : Name U) (hb : b.val ∉ R.marks (slot c)) :
    unitDirection (R.query c) = R.F.replayDir R.w R.g R.P b c := by
  apply R.F.moving_deletion
  intro d hd q hq i hi
  exact decide_eq_true fun he => hb (R.mem.mpr ⟨d,hd,i,⟨hq,hi⟩,he⟩)

theorem hidden (safe : R.Safe) (c : Call T m) :
    R.F.Hidden (-unitDirection (R.query c)) (R.marks (slot c)) := by
  intro b hb hnew
  rw [R.replay c ⟨b,hb⟩ hnew]
  exact safe c ⟨b,hb⟩

/-- Either all dependencies were marked already, or just this node
is new and it is the only active name. -/
theorem step (hC : 10000000 ^ 2 ≤ C) (safe : R.Safe) (gap : R.F.Gap R.w R.g R.P)
    (c : Call T m) (room : (R.marks (slot c)).card ≤ slots T m)
    (i : Name U) (hi : R.active c i) (hx : x ∈ i.val.deps) (fresh : x ∉ R.marks (slot c)) :
    x = i.val ∧ (∀ j, R.active c j → j = i) ∧
      (R.F.movingGame R.w R.g).oracle.answer (R.query c) =
        (R.F.moving R.w).x i - U.a • unitDirection (R.query c) := by
  have dep (j : Name U) (hj : R.active c j) :
      j.val.deps ⊆ insert j.val (R.marks (slot c)) := by
    have h := R.F.active_best R.w hC (norm_unitDirection hj.1) hj.2
    rw [← (h.one_birth (R.hidden safe c) (R.marked _) room).1]
    exact subset_union_right
  have he := (mem_insert.mp (dep i hi hx)).resolve_right fresh
  subst x
  have hsurv (j : Name U) (hj : (R.F.moving R.w).Active (order U)
      (unitDirection (R.query c)) j) (hne : j ≠ i) : Frame.keep i j = true := by
    apply decide_eq_true
    intro hb
    exact hne (Subtype.ext ((mem_insert.mp (dep j ⟨hi.1,hj⟩ hb)).resolve_right fresh).symm)
  obtain ⟨only,answer⟩ := R.F.discovery R.w R.g R.P gap c i hi.1 (R.replay c i fresh) hi.2 hsurv
  exact ⟨rfl, fun j hj => only j hj.2, answer⟩

theorem count (hC : 10000000 ^ 2 ≤ C) (safe : R.Safe) (gap : R.F.Gap R.w R.g R.P)
    (k : ℕ) (hk : k ≤ slots T m + 1) : (R.marks k).card ≤ k := by
  induction k with
  | zero => simp [marks]
  | succ k ih =>
    have hh := ih (by omega)
    by_cases sub : R.marks (k + 1) ⊆ R.marks k
    · exact (card_le_card sub).trans (by omega)
    obtain ⟨x,hx,hnew⟩ := Set.not_subset.mp sub
    obtain ⟨c,hc,i,hi,hd⟩ := R.mem.mp hx
    have hslot : slot c = k := by
      have : ¬ slot c < k := fun he => hnew (R.mem.mpr ⟨c,he,i,hi,hd⟩)
      omega
    have hroom : (R.marks (slot c)).card ≤ slots T m := by rw [hslot]; omega
    have hu := R.step hC safe gap c hroom i hi hd (by rwa [hslot])
    apply le_trans _ ((card_insert_le i.val (R.marks k)).trans (Nat.succ_le_succ hh))
    apply card_le_card
    intro y hy
    by_cases old : y ∈ R.marks k
    · exact mem_insert_of_mem old
    obtain ⟨d,hd,j,hj,hyj⟩ := R.mem.mp hy
    have : ¬ slot d < k := fun he => old (R.mem.mpr ⟨d,he,j,hj,hyj⟩)
    have hdc : d = c := slot_injective (by omega)
    subst d
    have he := (R.step hC safe gap c hroom j hj hyj (by rwa [hslot])).1
    exact mem_insert.mpr (.inl (he.trans (congrArg Subtype.val (hu.2.1 j hj))))

theorem one_birth (hC : 10000000 ^ 2 ≤ C) (safe : R.Safe) (gap : R.F.Gap R.w R.g R.P)
    (c : Call T m) (i : Name U) (hi : R.active c i)
    (hx : x ∈ i.val.deps) (fresh : x ∉ R.marks (slot c)) :
    x = i.val ∧ (∀ j, R.active c j → j = i) ∧
      (R.F.movingGame R.w R.g).oracle.answer (R.query c) =
        (R.F.moving R.w).x i - U.a • unitDirection (R.query c) := by
  have hs : slot c ≤ slots T m := slot_end c.1.isLt
  exact R.step hC safe gap c ((R.count hC safe gap _ (by omega)).trans hs) i hi hx fresh

end MovingRun
end Lemmata.RollingBallRegret.Unknown.Tree
end
