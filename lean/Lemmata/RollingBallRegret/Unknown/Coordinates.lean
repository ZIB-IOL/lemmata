module

public import Lemmata.RollingBallRegret.Unknown.Names
public import Mathlib.Tactic

/-! Integer corrections and their squared Euclidean energy. A repeated
coordinate is charged quadratically, even on a tag axis. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree
open Finset Classical LowerUnits Real
variable {N T m : ℕ} {C : ℝ} (U : LowerUnits T m C)

def τ (T m : ℕ) := σ T m / 64

include U in
theorem step_pos : 0 < τ T m := by
  have := σ_pos U.ht U.hm
  unfold τ
  positivity

theorem step_sq (T m : ℕ) : τ T m ^ 2 = 1 / (4096 * (slots T m : ℝ)) := by
  rw [τ, σ, div_pow, div_pow, sq_sqrt (by positivity)]
  ring

theorem small_step : σ T m + τ T m ^ 2 ≤ U.d ^ 2 ∧ τ T m ≤ U.d / 8 := by
  have hh := U.floor.trans U.floor_le
  have hr := fourthRoot_pos U.ht (show 0 < 2 * m by have := U.hm; omega)
  have hlo : 9 * σ T m ≤ U.d ^ 2 := by
    rw [σ_eq, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hh 2]
  have hs := σ_pos U.ht U.hm
  have hd := U.d_pos
  have hu : U.d ≤ 1 := min_le_right ..
  have hs1 : σ T m ≤ 1 := by nlinarith
  unfold τ
  constructor <;> nlinarith

namespace Grid
variable {z w : Grid N} {t : ℝ} {a b : Coord N}

def value (t : ℝ) (z : Grid N) (a : Coord N) := t * z.count a
def energy (t : ℝ) (z : Grid N) := ∑ a ∈ z.toFinset, value t z a ^ 2
def drop (z : Grid N) (a : Coord N) := z.filter (· ≠ a)

theorem nonneg (ht : 0 ≤ t) (z : Grid N) (a : Coord N) : 0 ≤ value t z a :=
  mul_nonneg ht (by positivity)

theorem zero (h : a ∉ z) : value t z a = 0 := by
  simp [value, Multiset.count_eq_zero.mpr h]

theorem lower (ht : 0 ≤ t) (h : a ∈ z) : t ≤ value t z a :=
  le_mul_of_one_le_right ht (by exact_mod_cast Multiset.count_pos.mpr h)

theorem mono (ht : 0 ≤ t) (h : w ≤ z) (a : Coord N) : value t w a ≤ value t z a :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Multiset.le_iff_count.mp h a)) ht

theorem sum_eq {s : Finset (Coord N)} (h : ∀ a ∈ z, a ∈ s) :
    ∑ a ∈ s, value t z a ^ 2 = energy t z := by
  symm
  exact sum_subset (fun a ha => h a (Multiset.mem_toFinset.mp ha)) fun a _ ha => by
    rw [zero (Multiset.mem_toFinset.not.mp ha), zero_pow (by decide : 2 ≠ 0)]

theorem energy_nonneg (t : ℝ) (z : Grid N) : 0 ≤ energy t z :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem le_energy (t : ℝ) (z : Grid N) (a : Coord N) : value t z a ^ 2 ≤ energy t z := by
  by_cases h : a ∈ z
  · exact single_le_sum (f := fun b => value t z b ^ 2) (fun _ _ => sq_nonneg _)
      (Multiset.mem_toFinset.mpr h)
  simpa [zero h] using energy_nonneg t z

theorem energy_mono (ht : 0 ≤ t) (h : w ≤ z) : energy t w ≤ energy t z := by
  rw [← sum_eq (s := z.toFinset) (z := w) fun a ha =>
    Multiset.mem_toFinset.mpr (Multiset.mem_of_le h ha)]
  exact sum_le_sum fun a _ => pow_le_pow_left₀ (nonneg ht _ _) (mono ht h a) _

theorem steps_le (ht : 0 ≤ t) (z : Grid N) : z.card * t ^ 2 ≤ energy t z := by
  rw [← Multiset.toFinset_sum_count_eq z, Nat.cast_sum, sum_mul]
  apply sum_le_sum
  intro a ha
  have h := mul_le_mul_of_nonneg_right (lower ht (Multiset.mem_toFinset.mp ha))
    (nonneg ht z a)
  unfold value at *
  linarith

theorem value_drop : value t (drop z a) b = if b = a then 0 else value t z b := by
  simp only [value, drop, Multiset.count_filter]
  split_ifs <;> simp_all

theorem energy_drop (h : a ∈ z) : energy t (drop z a) + value t z a ^ 2 = energy t z := by
  rw [← sum_eq (s := z.toFinset) (z := drop z a) fun _ hb =>
    Multiset.mem_toFinset.mpr (Multiset.mem_filter.mp hb).1,
    ← sum_ite_eq' z.toFinset a (fun b => value t z b ^ 2) |>.trans
      (ite_eq_left (Multiset.mem_toFinset.mpr h)), ← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  rw [value_drop]
  split <;> simp_all

theorem value_add : value t (a ::ₘ z) b = value t z b + if b = a then t else 0 := by
  simp only [value, Multiset.count_cons, Nat.cast_add, mul_add]
  split <;> simp

theorem energy_add (t : ℝ) (z : Grid N) (a : Coord N) :
    energy t (a ::ₘ z) = energy t z + (2 * t * value t z a + t ^ 2) := by
  let s := (a ::ₘ z).toFinset
  have ha : a ∈ s := by simp [s]
  have he : ∑ b ∈ s, (if b = a then 2 * t * value t z b + t ^ 2 else 0) =
      2 * t * value t z a + t ^ 2 := by simp [ha]
  rw [← sum_eq (s := s) (z := z) fun b hb => by simp [s, hb], ← he, ← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  rw [value_add]
  split <;> ring

end Grid
end Lemmata.RollingBallRegret.Unknown.Tree
