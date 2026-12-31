module

public import Lemmata.RollingBallRegret.Unknown.BirthWeights
public import Mathlib.Tactic

/-! A window in coefficient space. Signal axes are distinct by row,
tag axes by first birth. Their images need not be orthogonal. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree.Ledger
open Finset Classical LowerUnits Windows Minimax Node Real
open scoped RealInnerProductSpace
variable {n T m : ℕ} {C η : ℝ} {U : LowerUnits T m C} (R : Ledger U n η)
  {t i b : ℕ} {a : Coord (slots T m)}

def signalAt (j : ℕ) : Coord (slots T m) := .inl (row U j, R.g (row U j))
def tagAt (b : ℕ) : Coord (slots T m) := .inr (R.node b)
def coords (t i : ℕ) :=
  (Signals.window m t i).image R.signalAt ∪ (R.recent t i).image R.tagAt
def factor (t i : ℕ) : Coord (slots T m) → ℝ
  | .inl _ => 1 / 2 ^ i
  | .inr x => R.scale t i (R.time x)

theorem coords_valid (h : a ∈ R.coords t i) : Frame.Valid U a := by
  rintro x rfl
  rcases mem_union.mp h with h | h <;> obtain ⟨j, hj, he⟩ := mem_image.mp h
  · contradiction
  cases Sum.inr.inj he
  exact R.birth_legal (mem_filter.mp hj).1

theorem coords_sum {M : Type} [AddCommMonoid M] (ht : t ∈ endpoints T m) (i : ℕ)
    (f : Coord (slots T m) → M) :
    ∑ a ∈ R.coords t i, f a = (∑ j ∈ Signals.window m t i, f (R.signalAt j)) +
      ∑ b ∈ R.recent t i, f (R.tagAt b) := by
  have hd : Disjoint ((Signals.window m t i).image R.signalAt) ((R.recent t i).image R.tagAt) := by
    refine disjoint_left.mpr ?_
    intro a ha hb
    obtain ⟨_, _, rfl⟩ := mem_image.mp ha
    obtain ⟨_, _, he⟩ := mem_image.mp hb
    contradiction
  rw [coords, sum_union hd, sum_image, sum_image]
  · intro j hj k hk he
    exact R.node_inj (mem_filter.mp hj).1 (mem_filter.mp hk).1 (Sum.inr.inj he)
  · intro j hj k hk he
    have hr : row U j = row U k := congrArg Prod.fst (Sum.inl.inj he)
    rw [← row_val U (Signals.inside ht hj), hr, row_val U (Signals.inside ht hk)]

theorem tag_factor (hb : b ∈ R.recent t i) : R.factor t i (R.tagAt b) = R.scale t i b := by
  rw [tagAt, factor, (R.birth_spec (mem_filter.mp hb).1).2]

theorem factor_nonneg (t i : ℕ) (a : Coord (slots T m)) : 0 ≤ R.factor t i a := by
  cases a with
  | inl a => rw [factor]; positivity
  | inr b => exact R.scale_nonneg ..

theorem factor_energy (ht : t ∈ endpoints T m) (hi : i ∈ U.levels) :
    ∑ a ∈ R.coords t i, R.factor t i a ^ 2 ≤ 2 / 2 ^ i := by
  rw [R.coords_sum ht]
  have he : ∑ b ∈ R.recent t i, R.factor t i (R.tagAt b) ^ 2 =
      ∑ b ∈ R.recent t i, R.scale t i b ^ 2 := sum_congr rfl fun _ h => by rw [R.tag_factor h]
  rw [he]
  apply (add_le_add le_rfl (R.scale_energy t i)).trans
  simp only [signalAt, factor, sum_const, Signals.size ht hi, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  norm_num

theorem factor_sum (ht : t ∈ endpoints T m) (hi : i ∈ U.levels) :
    ∑ a ∈ R.coords t i, R.factor t i a ≤ 2 := by
  have hc : (R.coords t i).card ≤ 2 * 2 ^ i := by
    apply (card_union_le ..).trans
    have hh := (card_le_card (R.recent_sub t i)).trans_eq (Signals.size ht hi)
    rw [two_mul]
    exact Nat.add_le_add (card_image_le.trans_eq (Signals.size ht hi)) (card_image_le.trans hh)
  have hc' : ((R.coords t i).card : ℝ) ≤ 2 * 2 ^ i := by exact_mod_cast hc
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by norm_num)
  apply (l1_sq ..).trans
  apply (mul_le_mul hc' (R.factor_energy ht hi) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans
  field_simp
  norm_num

theorem functional (ht : t ∈ endpoints T m) (i : ℕ) :
    (R.F.game R.g).S t i + R.record.W t i =
      ∑ a ∈ R.coords t i, R.factor t i a • R.F.axis a := by
  rw [R.coords_sum ht]
  congr 1
  · change (R.F.signals R.g).average t i = _
    rw [Signals.average, Finset.smul_sum]
    rfl
  · symm
    apply sum_congr rfl
    intro b hb
    rw [R.tag_factor hb]
    rfl

theorem guess_energy (ht : t ∈ endpoints T m) (hi : i ∈ U.levels) (x : Node (slots T m)) :
    ∑ a ∈ R.coords t i, Frame.p T m x.guess a ^ 2 ≤ σ T m := by
  rw [R.coords_sum ht]
  have he : ∑ b ∈ R.recent t i, Frame.p T m x.guess (R.tagAt b) ^ 2 = 0 := by
    simp [tagAt, Frame.p]
  rw [he, add_zero]
  calc
    _ ≤ ∑ _j ∈ Signals.window m t i, σ T m ^ 2 := by
      apply sum_le_sum
      intro j _
      simp only [signalAt, Frame.p]
      split <;> simp [sq_nonneg]
    _ ≤ _ := by
      rw [sum_const, Signals.size ht hi, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (Nat.le_of_lt_succ (mem_Ico.mp hi).2)).trans (last_le U.ht U.hm)
      apply (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans
      have := slots_pos U.ht U.hm
      unfold σ
      field_simp
      exact le_rfl

end Lemmata.RollingBallRegret.Unknown.Tree.Ledger
