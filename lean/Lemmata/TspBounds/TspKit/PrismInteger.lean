module

public import Lemmata.TspBounds.TspKit.PrismScaled

@[expose] public section

namespace Lemmata.TspBounds

/-! The integer seed table controls the exact normalized tensor
from both sides. -/
noncomputable section
namespace Prism.Tensor
open Real Finset TspCount LocalTest
open scoped BigOperators
open Typical (Bits spin)
open Weave (Color)
set_option maxHeartbeats 1300000

lemma covered (q j : Word) (p : Mask) (s : Short)
    (h : candidate (center q j) (reading q j) (face clear p) s ≠ 0) :
    insideBits q p (free (takeFirst s)) = s := by
  rw [candidate] at h
  split at h
  next ha =>
    have hh := weight_ne q j p s h
    have he := recover_bits q (takeFirst s) p (by rw [hh];exact ha)
    rw [insideBits,he,hh]
  exact (h rfl).elim

lemma win_bound (q j : Word) (p : Mask) :
    encloses (best (center q j) (reading q j) (face clear p)) (win q j p) := by
  constructor
  · obtain ⟨s,_,he⟩ := exists_mem_eq_sup' (univ_nonempty (α := Short))
      (candidate (center q j) (reading q j) (face clear p))
    rw [best,he]
    by_cases h : candidate (center q j) (reading q j) (face clear p) s = 0
    · simp [h]
    have hh := (take_bound q j p (free (takeFirst s))).1
    rw [covered q j p s h] at hh
    exact hh.trans (Nat.cast_le.mpr (le_sup' (take q j p) (mem_univ _)))
  obtain ⟨c,_,he⟩ := exists_mem_eq_sup' (univ_nonempty (α := Bits)) (take q j p)
  rw [win,he]
  refine (take_bound q j p c).2.trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (dominates _ _ _ _) scale_pos.le)
    excess_pos.le

def tag (q j : Word) (p : Mask) := stamp (center q j) (face clear p)
def value (q j : Word) (d : Signs) (p : Mask) := if tag q j p = d then win q j p else 0
def integer (q : Word) (d : Signs) (p : Mask) := ∑ j : Word, value q j d p
def realTable (q : Word) (d : Signs) (p : Mask) := (integer q d p : ℝ) / units

lemma value_bound (q j : Word) (d : Signs) (p : Mask) :
    encloses (base (center q j) (reading q j) d p) (value q j d p) := by
  unfold base value tag
  split
  · exact win_bound _ _ _
  simp [encloses]

lemma sum_bounds {I : Type} [Fintype I] (x : I → ℝ) (z : I → ℕ)
    (h : ∀ i, encloses (x i) (z i)) : encloses (∑ i, x i) (∑ i, z i) := by
  simp only [encloses,Nat.cast_sum,sum_mul,mul_sum]
  exact ⟨sum_le_sum fun i _ => (h i).1,sum_le_sum fun i _ => (h i).2⟩

lemma seed_bound (q : Word) (d : Signs) (p : Mask) :
    seed q d p ≤ realTable q d p ∧ realTable q d p ≤ excess * seed q d p := by
  rw [realTable,le_div_iff₀ scale_pos,div_le_iff₀ scale_pos,mul_assoc]
  exact sum_bounds _ _ (fun j => value_bound q j d p)

theorem integer_bound {y} (h : ∀ i, 0 ≤ y i) (d : Signs) (p : Mask) :
    entry y d p ≤ 16/denominator y * recover realTable y d p ∧
    16/denominator y * recover realTable y d p ≤ excess * entry y d p := by
  have hh : 0 ≤ 16/denominator y := div_nonneg (by norm_num) (denominator_pos _).le
  rw [recover_seed,mul_left_comm excess]
  constructor
  · exact mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (seed_bound _ _ _).1 (mono_nn h q k)) hh
  refine mul_le_mul_of_nonneg_left ?_ hh
  simp only [recover,mul_sum]
  exact sum_le_sum fun q _ => sum_le_sum fun k _ => by
    rw [mul_left_comm excess]
    exact mul_le_mul_of_nonneg_left (seed_bound _ _ _).2 (mono_nn h q k)

end Prism.Tensor
