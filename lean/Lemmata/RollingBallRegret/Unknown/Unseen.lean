module

public import Lemmata.RollingBallRegret.Unknown.Resample
public import Mathlib.Tactic

/-! Probability of a hit on any later signal, uniformly over deterministic
adaptive policies and for each fixed coherent frame. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree.Frame
open Finset Classical LowerUnits Minimax Function
variable {n T m : ℕ} {C η : ℝ} {U : LowerUnits T m C} (F : Frame U n η)
  (P : Strategy (Space n) m)

def leak (c : Call T m) (r : Fin (slots T m)) : Finset (Guess (slots T m)) :=
  univ.filter fun g => slot c < r.val + 1 ∧
    ∃ i, F.outcome P g c = some i ∧ g r ∈ used r i.val

theorem leak_size (c : Call T m) (r : Fin (slots T m)) :
    (F.leak P c r).card * (slots T m) ^ 4 ≤ 4097 * (slots T m) * Fintype.card (Guess (slots T m)) := by
  conv_lhs => rhs; rw [← Fintype.card_fin ((slots T m) ^ 4)]
  apply resample_count _ r
  intro g
  cases h : F.outcome P g c with
  | none =>
    apply le_trans (b := (∅ : Finset (Fin ((slots T m) ^ 4))).card) _ (by simp)
    apply card_le_card
    intro v hv
    obtain ⟨hl, i, hi, _⟩ := (mem_filter.mp (mem_filter.mp hv).2).2
    rw [F.resample P g c r hl, h] at hi
    contradiction
  | some i =>
    apply le_trans _ (used_size r i)
    apply card_le_card
    intro v hv
    obtain ⟨hl, j, hj, he⟩ := (mem_filter.mp (mem_filter.mp hv).2).2
    rw [F.resample P g c r hl, h] at hj
    cases hj
    simpa using he

def leaks := (univ : Finset (Call T m × Fin (slots T m))).biUnion fun p => F.leak P p.1 p.2

theorem leaks_size : (F.leaks P).card * (slots T m) ≤ Fintype.card (Guess (slots T m)) * 4097 := by
  have hn := slots_pos U.ht U.hm
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hn 3)
  rw [mul_assoc, ← pow_succ']
  apply (Nat.mul_le_mul_right _ (card_biUnion_le (t := fun p : Call T m × Fin (slots T m) =>
    F.leak P p.1 p.2))).trans
  rw [sum_mul]
  apply (sum_le_sum (fun p _ => F.leak_size P p.1 p.2)).trans
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_fin]
  have hc : Fintype.card (Call T m) ≤ (slots T m) := by
    simp [Call, slots]
    nlinarith
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)).trans_eq (by ring)

theorem unseen {g : Guess (slots T m)} (h : g ∉ F.leaks P) : (Run.mk F g P).Unseen := by
  intro k i hi j hj hk
  let R := Run.mk F g P
  obtain ⟨c, _, rfl⟩ := mem_image.mp (R.origin hi).2.2
  have he : F.outcome P g c = some i := by
    change R.F.win (R.query (slot c)) = _ at hi
    rw [R.actual] at hi
    exact hi
  let r := row U j
  have hn : g r ∉ used r i.val := by
    intro hu
    apply h
    exact mem_biUnion.mpr ⟨(c, r), mem_univ _, mem_filter.mpr
      ⟨mem_univ _, by simpa [r, row_val U hj] using hk, i, he, hu⟩⟩
  have hp : i.val.guess r ≠ g r := fun eq => hn (mem_insert.mpr (.inl eq.symm))
  have hz : Sum.inl (r, g r) ∉ i.val.grid :=
    fun hg => hn (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hg⟩))
  exact ⟨ite_eq_right hp, Grid.zero hz⟩

end Lemmata.RollingBallRegret.Unknown.Tree.Frame
