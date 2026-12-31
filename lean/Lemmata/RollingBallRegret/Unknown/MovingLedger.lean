module

public import Lemmata.RollingBallRegret.Unknown.MovingLaw
public import Mathlib.Tactic

/-! Record only first marks. On the hiding event this loses no names,
even if many old nodes are active in the same integral. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree.MovingRun
open Finset Classical LowerUnits Windows Node
variable {n T m : ℕ} {C : ℝ} {U : LowerUnits T m C} {α : Type} [Private.HeightSource U α] (R : MovingRun U n α)
  {k : ℕ} {i : Name U} {c : Call T m}

def New (k : ℕ) (i : Name U) :=
  ∃ c, slot c = k ∧ R.active c i ∧ i.val ∉ R.marks k

def entry (k : ℕ) : Option (Name U) :=
  if h : ∃ i, R.New k i then some h.choose else none

theorem entry_new (h : R.entry k = some i) : R.New k i := by
  unfold entry at h
  split at h
  · next he => cases h; exact he.choose_spec
  contradiction

def ledger : Ledger U n (tolerance T m) where
  F := R.F
  g := R.g
  hit := R.entry
  origin := by
    intro k i hi
    obtain ⟨c,rfl,ha,_⟩ := R.entry_new hi
    have hz : c.1.val ≠ 0 := by
      intro hz
      exact ha.1 (by simp [query, Oblivious.query, prefixQuery, hz])
    refine ⟨⟨c.1, by omega, ?_, ?_⟩, slot_end c.1.isLt, mem_image.mpr ⟨c, mem_univ _, rfl⟩⟩ <;>
      unfold slot <;> omega

theorem unseen (hl : R.Unseen) : R.ledger.Unseen := by
  intro k i hi j hj hk
  obtain ⟨c,rfl,ha,_⟩ := R.entry_new hi
  let r := row U j
  have hn : R.g r ∉ Frame.used r i.val :=
    hl r i.val (R.mem.mpr ⟨c, by rwa [row_val U hj], i, ha, self_mem _⟩)
  have hp : i.val.guess r ≠ R.g r := fun eq => hn (mem_insert.mpr (.inl eq.symm))
  have hz : Sum.inl (r, R.g r) ∉ i.val.grid :=
    fun hg => hn (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hg⟩))
  exact ⟨ite_eq_right hp, Grid.zero hz⟩

variable (hC : 10000000 ^ 2 ≤ C) (good : R.Good)
include hC good

theorem entry_eq (hi : R.New k i) : R.ledger.hit k = some i := by
  have he : ∃ i, R.New k i := ⟨i,hi⟩
  change R.entry k = _
  rw [entry, dite_eq_left he]
  obtain ⟨c,hc,ha,hf⟩ := hi
  obtain ⟨d,hd,hb,_⟩ := he.choose_spec
  have : d = c := slot_injective (hd.trans hc.symm)
  subst d k
  exact congrArg some ((R.one_birth hC good.1 good.2.1 c i ha (self_mem _) hf).2.1 _ hb)

theorem marks_eq (k : ℕ) : R.ledger.marks k = R.marks k := by
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj,i,hi,hd⟩ := R.ledger.marked_iff.mp hx
    obtain ⟨c,rfl,ha,_⟩ := R.entry_new hi
    exact R.mem.mpr ⟨c,hj,i,ha,hd⟩
  induction k with
  | zero => simp [marks]
  | succ k ih =>
    intro hx
    by_cases old : x ∈ R.marks k
    · exact R.ledger.monotone (Nat.le_succ _) (ih old)
    obtain ⟨c,hc,i,hi,hd⟩ := R.mem.mp hx
    have hs : slot c = k := by
      have : ¬ slot c < k := fun he => old (R.mem.mpr ⟨c,he,i,hi,hd⟩)
      omega
    subst k
    have he := (R.one_birth hC good.1 good.2.1 c i hi hd old).1
    subst x
    exact R.ledger.after_hit (R.entry_eq hC good ⟨c,rfl,hi,old⟩)

theorem room (c : Call T m) : (R.marks (slot c)).card < slots T m := by
  have hs : slot c < slots T m := by
    have hh := Nat.mul_le_mul_left (2 * m) c.1.isLt
    rw [Nat.mul_succ] at hh
    unfold slots slot
    omega
  exact (R.count hC good.1 good.2.1 _ (by omega)).trans_lt hs

theorem ordered : R.ledger.Ordered := by
  intro k i hi
  obtain ⟨c,rfl,ha,_⟩ := R.entry_new hi
  rw [R.marks_eq hC good]
  have hb := R.F.active_best R.w hC (norm_unitDirection ha.1) ha.2
  exact hb.refs_marked (R.hidden good.1 c) (R.marked _) (R.room hC good c).le

theorem recorded (hi : R.active c i) (hk : slot c < k) : i.val ∈ R.ledger.marks k := by
  rw [R.marks_eq hC good]
  exact R.mem.mpr ⟨c,hk,i,hi,self_mem _⟩

end Lemmata.RollingBallRegret.Unknown.Tree.MovingRun
end
