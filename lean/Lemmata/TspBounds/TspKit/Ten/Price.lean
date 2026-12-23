module

public import Lemmata.TspBounds.TspKit.Ten.Model

@[expose] public section

namespace Lemmata.TspBounds

/-! Convex selection of a quadratic model conditional on the remaining
histograms. The two rows can be arbitrary nonnegative integer partitions. -/
noncomputable section
namespace Prism.Tensor.Pack.Ten
open TspKit FiniteCheck Bernstein Conditional Finset
open scoped BigOperators
set_option maxHeartbeats 2200000

def core : Kernel := fun x y z w =>
  ∑ k : K, (lx x.val k.val : ℝ) *
    ∑ l : L, (ry y.val l.val : ℝ) * (entry k.val l.val z.1.val w.1.val z.2.val w.2.val : ℝ)

lemma mass_left (x : X) : (∑ k : K, (lx x.val k.val : ℝ)) = 268435456 := by
  have hh := Nat.beq_eq.mp (atFin left_ok x)
  rw [add_eq] at hh
  exact_mod_cast hh
lemma mass_right (y : Y) : (∑ l : L, (ry y.val l.val : ℝ)) = 268435456 := by
  have hh := Nat.beq_eq.mp (atFin right_ok y)
  rw [add_eq] at hh
  exact_mod_cast hh

lemma core_le (d : Phase) (p : LawZ) (x : X) (y : Y) :
    four p (core x y) ≤ 268435456 * (268435456 *
      (1152921504606846976 + 262144 * p.integrate (bill d))) := by
  unfold core
  simp only [four_sum,four_mul]
  conv_rhs => lhs; rw [← mass_left x]
  rw [← mass_right y,sum_mul]
  refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [sum_mul]
  exact sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_left (entry_bound d k l p) (Nat.cast_nonneg _)

def CoversFees : Prop :=
  ∀ (i : I) (j : J),
    180 * 1152921504606846976 * 268435456^2 * (fee i.val j.val : ℝ) ≤
      (gamma:ℝ) * raised core i j

def rate (d : Phase) (z : Z) := (1/4398046511104) * bill d z + gap

lemma table_bound {W} (h : Aligned W) (hc : CoversFees) (d : Phase) (p : LawZ) :
    tablePoly p.left p.right ≤ (1/4398046511104) * p.integrate (bill d) := by
  have hf (i : I) (j : J) :
      180 * 1152921504606846976 * 268435456^2 *
        (decode (fee i.val j.val) + 1) ≤ raised core i j := by
    have hh := hc i j
    norm_num [decode,gamma] at hh ⊢
    linarith only [hh]
  have he := (Bernstein.mean_le x6 y3 p.left p.right hf).trans
    (bound h p core _ (core_le d p))
  rw [mean_mul,mean_add,(h.normal p.left p.right).const] at he
  unfold tablePoly
  linarith only [he]

theorem polynomial_bound {W} (h : Aligned W) (hc : CoversFees) (d : Phase) (p : LawZ) :
    2/15*polynomial T U p.left p.right ≤ p.integrate (rate d) := by
  apply (h.bound p.left p.right).trans
  unfold rate
  rw [Law.integrate_add,Law.integrate_mul,Law.const_integrate]
  exact add_le_add (table_bound h hc d p) le_rfl

end Prism.Tensor.Pack.Ten
