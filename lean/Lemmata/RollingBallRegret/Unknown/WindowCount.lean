module

public import Lemmata.RollingBallRegret.Unknown.Decay
public import Mathlib.Tactic

/-! Counting windows containing a given birth. Slot and endpoint numbers
are one-based here. The last m slots in each group are empty. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown.Windows
open Finset
variable {T m b k : ℕ} {J : ℝ} {B E S : Finset ℕ} {H : ℕ → ℝ}

/-- The first group makes no calls. -/
def CallSlot (m b : ℕ) := ∃ r : ℕ, 0 < r ∧ 2 * m * r < b ∧ b ≤ 2 * m * r + m

def Recent (m b k t : ℕ) := b ≤ 2 * m * t ∧ 2 * m * t < b + k

instance (m b k t : ℕ) : Decidable (Recent m b k t) := by unfold Recent; infer_instance

theorem gap (hb : CallSlot m b) {t : ℕ} (ht : b ≤ 2 * m * t) : b + m ≤ 2 * m * t := by
  obtain ⟨r, _, hr, hu⟩ := hb
  have h : r + 1 ≤ t := Nat.lt_of_mul_lt_mul_left (hr.trans_le ht)
  have he := Nat.mul_le_mul_left (2 * m) h
  rw [Nat.mul_succ] at he
  omega

theorem recent_count (E : Finset ℕ) (k : ℕ) (hb : CallSlot m b) (hm : 0 < m) :
    m * (E.filter (Recent m b k)).card ≤ k := by
  let R := E.filter (Recent m b k)
  rcases R.eq_empty_or_nonempty with h | h
  · change m * R.card ≤ k
    simp [h]
  let t₀ := R.min' h
  have hmin (t) (ht : t ∈ R) : t₀ ≤ t := R.min'_le t ht
  have h₀ := gap hb (mem_filter.mp (R.min'_mem h)).2.1
  have hmap (t) (ht : t ∈ R) : t - t₀ ∈ range (k / m) := by
    rw [mem_range, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le hm]
    have he := (mem_filter.mp ht).2.2
    have hh := Nat.mul_le_mul_left m (hmin t ht)
    have hsub : m * (t - t₀) = m * t - m * t₀ := Nat.mul_sub _ _ _
    change b + m ≤ 2 * m * t₀ at h₀
    rw [Nat.mul_assoc] at he h₀
    rw [Nat.mul_comm, Nat.mul_succ]
    omega
  have hi : Set.InjOn (fun t => t - t₀) (R : Set ℕ) := by
    intro i hi j hj he
    dsimp at he
    have := hmin i hi
    have := hmin j hj
    omega
  have hc : R.card ≤ (range (k / m)).card :=
    card_le_card_of_injOn (fun t => t - t₀) hmap hi
  rw [card_range, Nat.le_div_iff_mul_le hm, Nat.mul_comm] at hc
  exact hc

/-- Squared norm of the formal price vector, a sum over orthogonal tags. -/
noncomputable def cost (m : ℕ) (J : ℝ) (B : Finset ℕ) (H : ℕ → ℝ) (t i : ℕ) :=
  ∑ b ∈ B, if Recent m b (2 ^ i) t then J / 2 ^ i * ψ (2 ^ i * H b) else 0

noncomputable def weight (x : ℝ) := 1 / (1 + x)

theorem cost_nonneg (m : ℕ) (hJ : 0 ≤ J) (hH : ∀ b ∈ B, 0 < H b) (t i : ℕ) :
    0 ≤ cost m J B H t i := by
  apply sum_nonneg
  intro b hb
  split_ifs
  · exact mul_nonneg (by positivity) (ψ_pos (mul_pos (by positivity) (hH b hb))).le
  exact le_rfl

theorem weight_mem {x : ℝ} (hx : 0 ≤ x) : weight x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by unfold weight; positivity, (div_le_iff₀ (by positivity : 0 < 1 + x)).mpr (by linarith)⟩

theorem birth_cost (E S : Finset ℕ) (hm : 0 < m) (hb : CallSlot m b)
    (hj : 0 ≤ J) {h : ℝ} (hh : 0 < h) :
    m * (∑ i ∈ S, ∑ t ∈ E, if Recent m b (2 ^ i) t then J / 2 ^ i * ψ (2 ^ i * h) else 0)
      ≤ 11 * J := by
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ S, J * ψ (2 ^ i * h) := by
      apply sum_le_sum
      intro i _
      rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc]
      have hc : (m : ℝ) * (E.filter (Recent m b (2 ^ i))).card ≤ 2 ^ i := by
        exact_mod_cast recent_count E (2 ^ i) hb hm
      apply (mul_le_mul_of_nonneg_right hc (mul_nonneg (by positivity)
        (ψ_pos (by positivity : 0 < 2 ^ i * h)).le : 0 ≤ J / 2 ^ i * ψ (2 ^ i * h))).trans_eq
      field_simp
    _ ≤ _ := by
      rw [← mul_sum, mul_comm 11]
      exact mul_le_mul_of_nonneg_left (dyadic_sum S hh) hj

theorem total_cost (E S : Finset ℕ) (hm : 0 < m) (hj : 0 ≤ J)
    (hb : ∀ b ∈ B, CallSlot m b) (hH : ∀ b ∈ B, 0 < H b) (hc : B.card ≤ m * T) :
    ∑ t ∈ E, ∑ i ∈ S, cost m J B H t i ≤ 11 * (T * J) := by
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < m by positivity)
  have each := sum_le_sum (s := B) fun b h => birth_cost E S hm (hb b h) hj (hH b h)
  rw [← mul_sum, sum_const, nsmul_eq_mul] at each
  unfold cost
  rw [sum_comm]
  simp_rw [sum_comm (s := E) (t := B)]
  rw [sum_comm (s := S) (t := B)]
  exact each.trans (by
    have h : (B.card : ℝ) ≤ m * (T : ℝ) := by exact_mod_cast hc
    linarith only [mul_le_mul_of_nonneg_right h hj])

/-- An affine minorant of the reciprocal. This form of Jensen also
allows extra endpoints and levels beyond the lower bound on their count. -/
theorem reciprocal {x : ℝ} (hx : 0 ≤ x) : 199 - x ≤ 10000 * weight x := by
  rw [weight, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (x - 99)]

theorem total_weight (hm : 0 < m) (hj : 0 ≤ J)
    (hb : ∀ b ∈ B, CallSlot m b) (hH : ∀ b ∈ B, 0 < H b) (hc : B.card ≤ m * T)
    (hw : T * J ≤ 8 * ((E.card : ℝ) * S.card)) :
    T * J / 800 ≤ ∑ t ∈ E, ∑ i ∈ S, weight (cost m J B H t i) := by
  have h := sum_le_sum (s := E) fun t _ => sum_le_sum (s := S) fun i _ =>
    reciprocal (cost_nonneg m hj hH t i)
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h
  linarith only [h, total_cost E S hm hj hb hH hc, hw,
    show 0 ≤ (T : ℝ) * J by positivity]

end Lemmata.RollingBallRegret.Unknown.Windows
