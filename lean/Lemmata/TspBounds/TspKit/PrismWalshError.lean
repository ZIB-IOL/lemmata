module

public import Lemmata.TspBounds.TspKit.PrismWalshCells

@[expose] public section

namespace Lemmata.TspBounds

/-! A signed transform incurs at most the relative product error
times the unsigned transform. This does not require the signed
coefficient to be large or even positive. -/
noncomputable section
namespace Prism.Strata.Walsh
open Tensor TspKit Finset
open scoped BigOperators
set_option maxHeartbeats 1300000

def block (k : Word) (d : Signs) :=
  ∑ q, if below q k then ∑ p, seed q d p else 0

lemma block_bounds (k : Word) (d : Signs) :
    encloses (block k d) (cell k d) := by
  rw [block,cell_eq]
  refine sum_bounds _ _ (fun q => ?_)
  split
  · exact sum_bounds _ _ (fun p => sum_bounds _ _ fun j => value_bound q j d p)
  simp [encloses]

lemma transform_eq (k : Word) (s : Signs) :
    (transform k s:ℝ) = ∑ d, character s d * (cell k d:ℝ) := by
  rw [transform,sum5_eq,Int.cast_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [spin_eq]
  cases odd s d <;> simp [Typical.spin]

lemma error (k : Word) (s d : Signs) :
    |100000000 * (character s d * (block k d * units)) -
      100000000 * (character s d * cell k d)| ≤ cell k d := by
  obtain ⟨hl,hu⟩ := block_bounds k d
  have he : excess ≤ (1.00000001:ℝ) := by norm_num [excess,extra]
  have hn : 0 ≤ block k d * units := nonneg_of_mul_nonneg_right
    ((Nat.cast_nonneg _).trans hu) excess_pos
  have hh := hu.trans (mul_le_mul_of_nonneg_right he hn)
  rcases sign s d with hs|hs <;> rw [hs,abs_le] <;> constructor <;> linarith only [hl,hh,hn]

theorem approximation (k : Word) (s : Signs) :
    |100000000 * (32 * units * hat (block k) s) -
      100000000 * (transform k s:ℝ)| ≤ (transform k zero:ℝ) := by
  have he := (abs_sum_le_sum_abs _ univ).trans
    (sum_le_sum (s := univ) (fun d _ => error k s d))
  rw [transform_eq,transform_eq,hat,Fintype.expect_eq_sum_div_card,size]
  simp only [trivial,one_mul]
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at he
  simp only [← mul_assoc,← sum_mul] at he
  push_cast
  convert he using 2
  ring

end Prism.Strata.Walsh
