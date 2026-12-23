module

public import Lemmata.TspBounds.TspKit.PrismWarpFold

@[expose] public section

namespace Lemmata.TspBounds

/-! Read any three neighboring degrees in the active coordinate.
Averaging with one resampled digit recovers the endpoint values. -/
noncomputable section
namespace Prism.Warp.Basis
open TspKit Tensor Finset Radix
open Tensor.Cube (Index rank B)
open scoped BigOperators
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 400
variable {y : Core ℝ}

def read (v : ℕ) (s : Index) := Nat.mod (Nat.shiftRight v (400*Pack.place s)) B
def tower (d : Signs) := join seed d
def side (i : Fin 6) (y : Core ℝ) (s : Index) := ∏ j ∈ univ.erase i, atom (y j) (s j)
def line (v : ℕ) (i : Fin 6) (s : Index) (x : ℝ) :=
  ∑ j : Fin 3, (read v (Function.update s i j):ℝ)*atom x j

lemma read_eq (v s) : read v s = digit B (rank s) v := by
  change (v >>> (400*Pack.place s)) % B = _
  rw [Pack.place_eq,Nat.shiftRight_eq_div_pow,digit,Cube.B,Cube.width,pow_mul]

lemma readout (y d) : (∑ s, (read (tower d) s:ℝ)*value y s) = folded y d := by
  obtain ⟨c,hc,he,hv⟩ := encoded_fold y d
  have ht : ∑ s, c s < B := by
    refine (sum_le_sum (s := univ) (fun s _ => hc s)).trans_lt ?_
    rw [sum_const,card_univ,show Fintype.card Index = 729 by simp [Index,Core],smul_eq_mul]
    decide +kernel
  have hh (s) : read (tower d) s = c s := by
    rw [read_eq,tower,← he,unpack (by decide : 0 < B) _ _ _ ht]
    simp only [Cube.distinct.eq_iff,sum_ite_eq',mem_univ,ite_true]
  simp only [hh,hv]

lemma side_nn (hy : ∀ j, kept (y j)) (i s) : 0 ≤ side i y s :=
  prod_nonneg fun j _ => atom_nn (hy j) _

lemma value_update (i : Fin 6) (y : Core ℝ) (s : Index) (x : ℝ) (j : Fin 3) :
    value (Function.update y i x) (Function.update s i j) = atom x j * side i y s := by
  rw [value,← mul_prod_erase _ _ (mem_univ i),Function.update_self,Function.update_self]
  exact congrArg (atom x j * ·) (prod_congr rfl fun k hk => by
    rw [Function.update_of_ne (mem_erase.mp hk).1,Function.update_of_ne (mem_erase.mp hk).1])

lemma triple (i : Fin 6) (g : Index → ℝ) :
    (∑ s : Index, ∑ j : Fin 3, g (Function.update s i j)) = 3*∑ s, g s := by
  let f := fun t : Index × Fin 3 => g t.1
  have hh := Equiv.sum_comp (Law.swap (A := Fin 3) i) f
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hh
  exact hh.trans (by simp [f,mul_sum])

lemma slice (i y d x) :
    (∑ s, line (tower d) i s x * side i y s) = 3 * folded (Function.update y i x) d := by
  rw [← readout,← triple i]
  simp only [value_update,line,sum_mul,mul_assoc]

lemma line_zero (v i s) : 27 * line v i s 0 =
    (read v (Function.update s i 0):ℝ) - read v (Function.update s i 1) := by
  rw [line,Fin.sum_univ_three]
  norm_num [atom]
  ring

lemma line_one (v i s) : 27 * line v i s 1 =
    (read v (Function.update s i 0):ℝ) + 25*read v (Function.update s i 1) +
      read v (Function.update s i 2) := by
  rw [line,Fin.sum_univ_three]
  norm_num [atom]
  ring

end Prism.Warp.Basis
