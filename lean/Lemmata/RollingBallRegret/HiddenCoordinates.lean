module

public import Lemmata.RollingBallRegret.Statement
public import Mathlib.Tactic

/-! A finite hidden orthogonal frame. With one as-yet-unseen coordinate
chosen uniformly within a disjoint block, an adaptively chosen unit vector
can put substantial mass on only a small fraction of the choices. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Minimax
open Finset
open scoped Classical
variable {J K : Type*} [DecidableEq J] [Fintype J] [Fintype K]

/-- Exchange a fresh independent coordinate with the coordinate already in
the frame. This permutation proves the exact product-law averaging identity. -/
def swapEntry (j : J) : ((J → K) × K) ≃ ((J → K) × K) where
  toFun p := (Function.update p.1 j p.2,p.1 j)
  invFun p := (Function.update p.1 j p.2,p.1 j)
  left_inv p := by simp
  right_inv p := by simp

theorem fresh_sum (j : J) (f : (J → K) → K → ℝ)
    (fresh : ∀ F z y, f (Function.update F j z) y = f F y) :
    (Fintype.card K:ℝ)*(∑ F, f F (F j)) = ∑ F, ∑ z, f F z := by
  let g (p : (J → K) × K) := f p.1 p.2
  have eq := (swapEntry (K := K) j).sum_comp g
  simp only [swapEntry,Equiv.coe_fn_mk,g,fresh,Fintype.sum_prod_type] at eq
  simpa only [sum_const,card_univ,nsmul_eq_mul,← mul_sum] using eq

theorem block_energy {n : ℕ} (ix : K ↪ Fin n) (x : Space n) :
    (∑ z, (x (ix z))^2) ≤ ‖x‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc _ = ∑ i ∈ (univ.map ix), (x i)^2 := (sum_map ..).symm
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

/-- The count is unnormalized, so there is no conditional probability on
zero-mass histories and no division by the norm of a query. -/
theorem hidden_coordinate_count {n : ℕ} (j : J) (ix : K ↪ Fin n)
    (q : (J → K) → Space n) (fresh : ∀ F z, q (Function.update F j z) = q F)
    (unit : ∀ F, ‖q F‖ ≤ 1) {η : ℝ} (hη : 0 ≤ η) :
    (Fintype.card K:ℝ)*η^2*(∑ F, if η < |q F (ix (F j))| then (1:ℝ) else 0) ≤
      Fintype.card (J → K) := by
  let bad (F : J → K) (z : K) : ℝ := if η < |q F (ix z)| then 1 else 0
  have he := fresh_sum j bad (by intro F z y; simp [bad,fresh])
  have each (F : J → K) : η^2*(∑ z, bad F z) ≤ 1 := by
    rw [mul_sum]
    calc _ ≤ ∑ z, (q F (ix z))^2 := by
           apply sum_le_sum
           intro z _
           dsimp only [bad]; split_ifs with h
           · simpa only [mul_one,sq_abs] using pow_le_pow_left₀ hη h.le 2
           · simpa using sq_nonneg _
         _ ≤ ‖q F‖^2 := block_energy ix (q F)
         _ ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) (unit F) 2
  have tot := sum_le_sum (s := (univ : Finset (J → K))) (fun F _ => each F)
  rw [← mul_sum,← he] at tot
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at tot
  change _*η^2*(∑ F, bad F (F j)) ≤ _
  linarith

end Lemmata.RollingBallRegret.Minimax
