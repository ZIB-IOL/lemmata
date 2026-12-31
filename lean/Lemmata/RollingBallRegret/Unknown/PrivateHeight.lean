module

public import Lemmata.RollingBallRegret.Unknown.MovingReplay
public import Lemmata.RollingBallRegret.Unknown.SignSample
public import Mathlib.Tactic

/-! A finite independent height grid. With the averaging interval
narrower than a grid spacing, there is at most one bad value per fiber. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree.Private
open Finset Function Classical
open scoped RealInnerProductSpace
variable {ι J : Type} [Fintype ι] {k n : ℕ} {ρ : ℝ}

def step (ρ : ℝ) (k : ℕ) := ρ / k
def ε (ρ : ℝ) (k : ℕ) := step ρ k / 16

def rank (i : ι) : ℝ := ((Fintype.equivFin ι i).val + 1 : ℝ) / (Fintype.card ι + 1)

theorem rank_pos (i : ι) : 0 < rank i := by unfold rank; positivity

theorem rank_lt (i : ι) : rank i < 1 := by
  rw [rank, div_lt_iff₀ (by positivity), one_mul, add_lt_add_iff_right]
  exact_mod_cast (Fintype.equivFin ι i).isLt

theorem rank_inj : Injective (rank (ι := ι)) := by
  intro i j h
  have hc : (Fintype.card ι : ℝ) + 1 ≠ 0 := by positivity
  have hi := add_right_cancel ((div_left_inj' hc).mp h)
  exact (Fintype.equivFin ι).injective (Fin.ext (by exact_mod_cast hi))

def bonus (ρ : ℝ) (top i : ι) := if i = top then 2 * ρ else 0
def shift (ρ : ℝ) (top : ι) (w : ι → Fin k) (i : ι) :=
  bonus ρ top i + step ρ k * (w i).val

theorem step_pos (hρ : 0 < ρ) (hk : 0 < k) : 0 < step ρ k := by unfold step; positivity

omit [Fintype ι] in
theorem range (hρ : 0 < ρ) (top : ι) (w : ι → Fin k) (i : ι) :
    bonus ρ top i ≤ shift ρ top w i ∧ shift ρ top w i ≤ bonus ρ top i + ρ := by
  have hk := (w i).pos
  have h := step_pos hρ hk
  unfold shift
  refine ⟨le_add_of_nonneg_right (by positivity), add_le_add_right ?_ _⟩
  apply (mul_le_mul_of_nonneg_left (show ((w i).val : ℝ) ≤ k by exact_mod_cast (w i).isLt.le)
    h.le).trans_eq
  exact div_mul_cancel₀ _ (by positivity)

omit [Fintype ι] in
theorem bounds (hρ : 0 < ρ) (top : ι) (w : ι → Fin k) (i : ι) :
    0 ≤ shift ρ top w i ∧ shift ρ top w i ≤ 3 * ρ := by
  have h := range hρ top w i
  unfold bonus at h
  split_ifs at h <;> constructor <;> linarith

theorem wiggle (hρ : 0 < ρ) (hk : 0 < k) (i : ι) {u : ℝ} (hu : |u| ≤ 1) :
    |ε ρ k * rank i * u| ≤ ε ρ k ∧ ε ρ k ≤ ρ / 16 := by
  have h : 0 < ε ρ k := div_pos (step_pos hρ hk) (by norm_num)
  rw [abs_mul, abs_of_pos (mul_pos h (rank_pos i))]
  refine ⟨(mul_le_of_le_one_right (mul_pos h (rank_pos i)).le hu).trans
    (mul_le_of_le_one_right h.le (rank_lt i).le), ?_⟩
  exact div_le_div_of_nonneg_right (div_le_self hρ.le (by exact_mod_cast hk)) (by norm_num)

/-- A score in a fixed deleted direction is affine in just one height. -/
theorem one_value (hρ : 0 < ρ) {c z : ℝ} (hc : 1 / 2 ≤ |c|)
    {i j : Fin k} (hi : |z + c * (step ρ k * i.val)| ≤ 2 * ε ρ k)
    (hj : |z + c * (step ρ k * j.val)| ≤ 2 * ε ρ k) : i = j := by
  have hs := step_pos hρ i.pos
  have h := (abs_sub_le (z + c * (step ρ k * i.val)) 0
    (z + c * (step ρ k * j.val)))
  rw [sub_zero, zero_sub, abs_neg, add_sub_add_left_eq_sub, ← mul_sub, ← mul_sub,
    abs_mul, abs_mul, abs_of_pos hs] at h
  by_contra hn
  have hd : 1 ≤ |(i.val : ℝ) - j.val| := by
    rcases lt_or_gt_of_ne hn with h | h
    · have h' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
      exact le_abs.mpr (.inr (by linarith))
    have h' : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (show j.val + 1 ≤ i.val from h)
    exact le_abs.mpr (.inl (by linarith))
  have hl := mul_le_mul hc (le_mul_of_one_le_right hs.le hd) hs.le (abs_nonneg c)
  unfold ε at hi hj
  linarith only [hl,h,hi,hj,hs]

/-- Every test may choose its own replay direction and threshold.
Only invariance under the resampled coordinate is used. -/
theorem few [DecidableEq ι] [Fintype J] (hρ : 0 < ρ) (hk : 0 < k)
    (c z : J → ι → (ι → Fin k) → ℝ)
    (stable : ∀ t i w v, c t i (update w i v) = c t i w ∧ z t i (update w i v) = z t i w) :
    ∃ bad : Finset (ι → Fin k),
      bad.card * k ≤ Fintype.card J * Fintype.card ι * Fintype.card (ι → Fin k) ∧
      ∀ w ∉ bad, ∀ t i, 1 / 2 ≤ |c t i w| →
        2 * ε ρ k < |z t i w + c t i w * (step ρ k * (w i).val)| := by
  let B (p : J × ι) := univ.filter fun w : ι → Fin k =>
    1 / 2 ≤ |c p.1 p.2 w| ∧
    |z p.1 p.2 w + c p.1 p.2 w * (step ρ k * (w p.2).val)| ≤ 2 * ε ρ k
  have each (p : J × ι) : (B p).card * k ≤ Fintype.card (ι → Fin k) := by
    have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
    apply resample_fraction (B p) p.2
    intro w
    rw [Fintype.card_fin]
    refine (Nat.mul_le_mul_right k ?_).trans (one_mul k).le
    apply card_le_one.mpr
    intro i hi j hj
    have h₁ := (mem_filter.mp (mem_filter.mp hi).2).2
    have h₂ := (mem_filter.mp (mem_filter.mp hj).2).2
    simp only [update_self, (stable p.1 p.2 w i).1, (stable p.1 p.2 w i).2] at h₁
    simp only [update_self, (stable p.1 p.2 w j).1, (stable p.1 p.2 w j).2] at h₂
    exact one_value hρ h₁.1 h₁.2 h₂.2
  refine ⟨univ.biUnion B, ?_, ?_⟩
  · apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
    rw [sum_mul]
    exact (sum_le_sum (fun p _ => each p)).trans_eq (by simp [Fintype.card_prod])
  intro w hw t i hc
  exact lt_of_not_ge (fun h => hw (mem_biUnion.mpr
    ⟨(t,i), mem_univ _, mem_filter.mpr ⟨mem_univ _, hc, h⟩⟩))

end Lemmata.RollingBallRegret.Unknown.Tree.Private
end
