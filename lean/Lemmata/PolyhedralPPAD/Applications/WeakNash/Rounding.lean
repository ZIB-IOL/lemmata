module

public import Lemmata.PolyhedralPPAD.Applications.WeakNash.Regret

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Quantize the four nonnegative entries of each edge game. At scale
Q the gain error per player is at most 3/Q. Using Q ≥ 24/(εδ) keeps the
same εδ/8 budget as rounding the signed affine coefficients. -/

open Finset
open scoped Classical
noncomputable section
namespace Lemmata.PolyhedralPPAD.WeakNash
open Compiler

def ticks (q : ℕ) (u : ℝ) : ℕ := ⌊q*u + 1/2⌋₊

lemma tick_le {q : ℕ} {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) : ticks q u ≤ q := by
  apply Nat.le_of_lt_succ
  rw [ticks,Nat.floor_lt (by have := hu.1; positivity),Nat.cast_succ]
  nlinarith [mul_le_mul_of_nonneg_left hu.2 (Nat.cast_nonneg (α := ℝ) q)]

lemma tick_error (q : ℕ) {u : ℝ} (h : 0 ≤ u) : |q*u - ticks q u| ≤ 1/2 := by
  have ha := Nat.floor_le (show 0 ≤ q*u+1/2 by positivity)
  have hb := Nat.lt_floor_add_one (q*u+1/2)
  unfold ticks
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma tick_iff (q j : ℕ) {u : ℝ} (h : 0 ≤ u) :
    j < ticks q u ↔ (j : ℝ) + 1/2 ≤ q*u := by
  change j+1 ≤ ⌊(q : ℝ)*u+1/2⌋₊ ↔ _
  rw [Nat.le_floor_iff (by positivity),Nat.cast_add,Nat.cast_one]
  constructor <;> intro ha <;> linarith

lemma scale_mix (c x : ℝ) (u : Bool → ℝ) :
    c * mix x u = mix x (fun b => c * u b) := by unfold mix; ring

variable {m : ℕ} (G : Game m) (Q : ℕ)

def rounded (x : Fin m → ℝ) (i : Fin m) (a : Bool) : ℝ :=
  ∑ j : Fin 3, mix (x (G.rev (i,j)).1) (fun b => ticks Q (G.pay (i,j) a b))

def score (x z : Fin m → ℝ) :=
  ∑ i, (mix (z i) (rounded G Q x i) - mix (x i) (rounded G Q x i))

lemma round_pay {x : Fin m → ℝ} (hx : x ∈ cube (Fin m)) (i) (a) :
    |Q * reward G x i a - rounded G Q x i a| ≤ 3 * (1/2) := by
  simp only [reward,rounded,mul_sum,scale_mix]
  exact sum_three fun j => mix_abs (hx _) fun b => tick_error Q (pay_range G (i,j) a b).1

lemma round_score {x z : Fin m → ℝ} (hx : x ∈ cube (Fin m)) (hz : z ∈ cube (Fin m)) :
    |Q * (∑ i, changePay G x i (z i)) - score G Q x z| ≤ m * (3 : ℝ) := by
  rw [score,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (show (∑ _i : Fin m, (3 : ℝ)) ≤ m * (3 : ℝ) by simp)
  apply sum_le_sum
  intro i _
  have h1 := mix_abs (hz i) (round_pay G Q hx i)
  have h2 := mix_abs (hx i) (round_pay G Q hx i)
  rw [changePay,mul_sub,scale_mix,scale_mix]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

theorem regret_bound {x : Fin m → ℝ} (hx : x ∈ cube (Fin m))
    (h : ∀ z ∈ cube (Fin m), score G Q x z ≤ 2*m) :
    Q * (∑ i, regret G x i) ≤ 5 * (m : ℝ) := by
  have h1 := (abs_le.mp (round_score G Q hx (best_box G x))).2
  simp only [best_eq] at h1
  linarith [h _ (best_box G x)]

def grid (q : ℕ) (x : Fin m → ℝ) (i : Fin m) : ℝ := (ticks q (x i) : ℝ) / q

lemma grid_ok {x : Fin m → ℝ} (hx : x ∈ cube (Fin m)) {q : ℕ} (hq : 0 < q) :
    grid q x ∈ cube (Fin m) ∧ ∀ i, |grid q x i - x i| ≤ 1 / (2 * q) := by
  have hp : (0 : ℝ) < q := by positivity
  constructor
  · intro i
    exact ⟨div_nonneg (Nat.cast_nonneg _) hp.le,
      (div_le_one hp).mpr (by exact_mod_cast tick_le (q := q) (hx i))⟩
  intro i
  rw [grid,div_sub' hp.ne',abs_div,abs_of_pos hp,← div_div]
  exact div_le_div_of_nonneg_right (by rw [abs_sub_comm]; exact tick_error _ (hx i).1) hp.le

/-- Only one fixed grid value per player is needed by either decoder. -/
theorem weak_grid {ε δ : ℝ} (hε : 0 < ε) (hQ : 24 ≤ Q * ε * δ) (hp : 0 < Q)
    {q : ℕ} (hq : 0 < q) (hqε : 3 < q * ε) {x : Fin m → ℝ} (hx : x ∈ cube (Fin m))
    (h : ∀ z ∈ cube (Fin m), score G Q x z ≤ 2*m) :
    Weak G ε δ (grid q x) := by
  obtain ⟨hy,he⟩ := grid_ok hx hq
  refine ⟨hy,?_⟩
  let s := univ.filter fun i => ε < regret G (grid q x) i
  have hr : 3 * (1/(2*(q : ℝ))) < ε/2 := by
    field_simp
    linarith
  have hu : (s.card : ℝ) * (ε/2) ≤ ∑ i, regret G x i := by
    rw [← nsmul_eq_mul,← sum_const]
    apply (sum_le_sum (g := regret G x) ?_).trans
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => by
        simpa [changePay] using change_le G x i (hx i)
    intro i hi
    linarith [(mem_filter.mp hi).2,regret_stable G x i hx hy he]
  have hq0 : (0 : ℝ) < Q := by positivity
  apply le_of_mul_le_mul_left _ (mul_pos hq0 hε)
  change Q * ε * (s.card : ℝ) ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hu hq0.le,regret_bound G Q hx h,
    mul_le_mul_of_nonneg_right hQ (Nat.cast_nonneg (α := ℝ) m)]

end Lemmata.PolyhedralPPAD.WeakNash
