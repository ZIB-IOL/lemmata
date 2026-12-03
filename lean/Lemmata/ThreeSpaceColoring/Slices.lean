module

public import Lemmata.ThreeSpaceColoring.BallDensity

/-! # Selecting a horizontal section

It suffices to sample equally spaced heights. If each meets the exceptional
set, place a ball around one witness per height. These balls have disjoint
interiors and force a lower bound on the volume of the enlarged set.
-/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory Metric Set
open scoped ENNReal

private theorem grid_dist {n : ℕ} {d : ℝ} (hd : 0 < d) {i j : Fin n} (hne : i ≠ j) :
    d ≤ dist ((i.val : ℝ) * d) ((j.val : ℝ) * d) := by
  have aux {a b : ℕ} (h : a < b) : d ≤ dist ((a : ℝ) * d) ((b : ℝ) * d) := by
    have hab : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
    rw [Real.dist_eq, ← sub_mul, abs_mul, abs_of_nonneg hd.le, abs_of_nonpos (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hab hd.le]
  rcases lt_or_gt_of_ne hne with h | h
  · exact aux h
  · rw [dist_comm]
    exact aux h

/-- Among $n$ equally spaced heights there is one avoiding the bad set if its
radius-$r$ enlargement has volume smaller than $n$ radius-$r$ balls. -/
theorem exists_height_avoiding {n : ℕ} {d r : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hsep : 2 * r ≤ d) {bad enlarged : Set Space}
    (henlarge : ∀ x ∈ bad, ball x r ⊆ enlarged) (hfinite : volume enlarged ≠ ⊤)
    (hsmall : volume.real enlarged < n * r ^ 3 * volume.real (ball (0 : Space) 1)) :
    ∃ j : Fin n, ∀ x ∈ bad, x 2 ≠ (j.val : ℝ) * d := by
  classical
  by_contra! h
  choose x hbad hx using h
  have hdis : Pairwise (Function.onFun Disjoint (fun j => ball (x j) r)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro w hi hj
    have hgap := grid_dist hd hij
    rw [← hx i, ← hx j] at hgap
    have hcoord := PiLp.dist_apply_le (x i) (x j) (2 : Fin 3)
    have htri := dist_triangle_left (x i) (x j) w
    change dist w (x i) < r at hi
    change dist w (x j) < r at hj
    linarith
  have hvol (j : Fin n) : volume.real (ball (x j) r) = r ^ 3 * volume.real (ball (0 : Space) 1) := by
    simp only [measureReal_def, Measure.addHaar_ball_of_pos volume (x j) hr,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
    simp [Space]
  have hsub : (⋃ j, ball (x j) r) ⊆ enlarged := iUnion_subset fun j => henlarge _ (hbad j)
  have hle := measureReal_mono hsub hfinite
  rw [measureReal_iUnion_fintype hdis (fun _ => measurableSet_ball)
    (fun _ => measure_ball_lt_top.ne)] at hle
  simp_rw [hvol] at hle
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  linarith only [hle, hsmall, mul_assoc (n : ℝ) (r ^ 3) (volume.real (ball (0 : Space) 1))]

end Lemmata.ThreeSpaceColoring
