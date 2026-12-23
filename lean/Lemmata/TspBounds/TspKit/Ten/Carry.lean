module

public import Lemmata.TspBounds.TspKit.Ten.Contract
public import Lemmata.TspBounds.TspKit.Ten.Price

@[expose] public section

namespace Lemmata.TspBounds

/-! No carries in the radix contraction. The proof uses only the masks
on the three input tables and counts of summands. -/
namespace Prism.Tensor.Pack.Ten
open TspKit Finset FiniteCheck Bernstein
open scoped BigOperators
set_option maxHeartbeats 1500000
def space : ℕ := 2^136
def cell (i j : ℕ) :=
  add 6 fun t =>
    let q := xe6.lower i t
    let a := xe6.letter i t
    add 5 fun s =>
      let b := xe5.letter q s
      let x := xe5.lower q s
      add 5 fun k => Nat.mul (lx x k) (rim k a b j)

lemma mask_bound (k z : ℕ) : Nat.land z (2^k-1) ≤ 2^k := by
  change z &&& (2^k-1) ≤ 2^k
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact (Nat.mod_lt _ (pow_pos (by decide : 0 < (2:ℕ)) k)).le
lemma block_small (c i j) : block c i j ≤ 2^60 := by
  unfold block blocks
  apply mask_bound 60
lemma lx_small (i j) : lx i j ≤ 2^29 := by
  unfold lx wl
  apply mask_bound 29
lemma ry_small (i j) : ry i j ≤ 2^29 := by
  unfold ry wr
  apply mask_bound 29
lemma entry_small (k l a b u v) : entry k l a b u v ≤ 2^62 := by
  change _ ≤ (2^60+2^60)+(2^60+2^60)
  unfold entry
  exact Nat.add_le_add (Nat.add_le_add (block_small ..) (block_small ..))
    (Nat.add_le_add (block_small ..) (block_small ..))
lemma add_bound {n : ℕ} (a : ℕ) (f : ℕ → ℕ) (h : ∀ i, f i ≤ a) : add n f ≤ n*a := by
  rw [add_eq]
  exact (sum_le_sum (fun i _ => h i.val)).trans_eq (by simp)

lemma rim_small (k a b j) : rim k a b j ≤ 3*(2*(2*(2^29*2^62))) :=
  add_bound _ _ fun _ => add_bound _ _ fun _ => add_bound _ _ fun _ =>
    Nat.mul_le_mul (ry_small ..) (entry_small ..)
lemma cell_small (i j) : cell i j ≤ 6*(5*(5*(2^29*(3*(2*(2*(2^29*2^62))))))) :=
  add_bound _ _ fun _ => add_bound _ _ fun _ => add_bound _ _ fun _ =>
    Nat.mul_le_mul (lx_small ..) (rim_small ..)
lemma total_small (i) : ∑ j : J, cell i j.val < space := by
  apply lt_of_le_of_lt (sum_le_sum fun j _ => cell_small i j.val)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  decide

lemma cell_real (i : I) (j : J) : (cell i.val j.val : ℝ) = raised core i j := by
  simp only [cell,rim,add_eq,Nat.mul_eq,Nat.cast_sum,Nat.cast_mul,raised,core,
    raiseT,raiseC,Edge.atLetter,Edge.atRow,mul_sum]
  refine sum_congr rfl fun t _ => sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

end Prism.Tensor.Pack.Ten
