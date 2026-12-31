module

public import Lemmata.RollingBallRegret.Unknown.Suffix
public import Mathlib.Tactic

/-! Reindex the recent part of the parent path by its actual birth
slots. Off-path births pay nothing, even when used in the correction. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree.Ledger
open Finset Classical LowerUnits Windows Minimax Node Real
open scoped RealInnerProductSpace
variable {n T m : ℕ} {C η : ℝ} {U : LowerUnits T m C} (R : Ledger U n η)
  {x : Node (slots T m)} {t i k b : ℕ}

def suffix (t i : ℕ) (x : Node (slots T m)) := (R.recent t i).filter fun b => R.node b ∈ x.path

theorem suffix_birth (h : b ∈ R.suffix t i x) : b ∈ R.B :=
  (mem_filter.mp (mem_filter.mp h).1).1

theorem suffix_bounds (hx : x.Legal U) (h : b ∈ R.suffix t i x) :
    (0 < R.H b ∧ R.H b ≤ x.height T m) ∧ 0 ≤ R.Δ b :=
  ⟨⟨R.H_pos b, (hx.on_path (mem_filter.mp h).2).2.2⟩, delta_nonneg (R.birth_legal (R.suffix_birth h))⟩

theorem suffix_sum (ord : R.Ordered) (hx : x ∈ R.marks (2 * m * t + 1)) (i : ℕ) :
    ∑ b ∈ R.suffix t i x, R.Δ b = ∑ y ∈ R.tailPath t i x, y.delta T m := by
  have he : (R.suffix t i x).image R.node = R.tailPath t i x := by
    ext y
    constructor
    · intro h
      obtain ⟨b, hb, rfl⟩ := mem_image.mp h
      obtain ⟨hr, hp⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨hp, by
        rw [(R.birth_spec (mem_filter.mp hr).1).2]
        exact (mem_Ioc.mp (R.recent_sub t i hr)).1⟩
    intro hy
    obtain ⟨hp, ht⟩ := mem_filter.mp hy
    obtain ⟨hl, hb, hn⟩ := ord.born ((R.marked _).closed _ hx (x.path_subset hp))
    exact mem_image.mpr ⟨R.time y, mem_filter.mpr ⟨mem_filter.mpr ⟨hb, by
      unfold Recent; omega⟩, by rw [hn]; exact hp⟩, hn⟩
  rw [← he, sum_image (fun _ h _ h' => R.node_inj (R.suffix_birth h) (R.suffix_birth h'))]
  rfl

theorem tag_payment (ht : t ∈ endpoints T m) (i : ℕ) (x : Node (slots T m)) :
    ∑ a ∈ R.coords t i, R.factor t i a * Frame.w U x a =
    ∑ b ∈ R.suffix t i x, tagProduct (R.ω t i) U.J (2 ^ i) (R.H b) (R.Δ b) := by
  rw [R.coords_sum ht, sum_eq_zero (s := Signals.window m t i) (by simp [signalAt, Frame.w]),
    zero_add, suffix, sum_filter]
  apply sum_congr rfl
  intro b hb
  rw [R.tag_factor hb, tagAt, Frame.w]
  split
  · rfl
  rw [mul_zero]

theorem pairing {ι : Type} {s : Finset ι} {f z : ι → ℝ} {D k : ℝ}
    (hf : ∑ a ∈ s, f a ^ 2 ≤ 2 / k) (hz : ∑ a ∈ s, z a ^ 2 ≤ D) :
    ∑ a ∈ s, f a * z a ≤ √(2 * D / k) := by
  have hd := (sum_nonneg fun _ _ => sq_nonneg _).trans hz
  apply le_sqrt_of_sq_le
  apply (sum_mul_sq_le_sq_mul_sq s f z).trans
  apply (mul_le_mul_of_nonneg_left hz (sum_nonneg (s := s) fun i _ => sq_nonneg (f i))).trans
  exact (mul_le_mul_of_nonneg_right hf hd).trans_eq (by ring)

theorem weighted (ht : t ∈ endpoints T m) (i : ℕ) {Y : Space n} (h : R.F.Step x Y) :
    ⟪(R.F.game R.g).S t i + R.record.W t i, Y⟫ ≤
      (∑ a ∈ R.coords t i, R.factor t i a * Frame.p T m x.guess a) +
      3 * (∑ a ∈ R.coords t i, R.factor t i a * Grid.value (τ T m) x.grid a) -
      (∑ b ∈ R.suffix t i x, tagProduct (R.ω t i) U.J (2 ^ i) (R.H b) (R.Δ b)) +
      (∑ a ∈ R.coords t i, R.factor t i a) * (4 * τ T m) := by
  rw [R.functional ht, sum_inner, ← R.tag_payment ht, mul_sum, sum_mul, ← sum_add_distrib,
    ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro a ha
  rw [real_inner_smul_left]
  exact (mul_le_mul_of_nonneg_left (h _ (R.coords_valid ha)) (R.factor_nonneg ..)).trans_eq (by ring)

end Lemmata.RollingBallRegret.Unknown.Tree.Ledger
