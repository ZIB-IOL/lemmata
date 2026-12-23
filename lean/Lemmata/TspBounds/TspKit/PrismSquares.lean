module

public import Lemmata.TspBounds.TspKit.PrismDigits

@[expose] public section

namespace Lemmata.TspBounds

/-! A sparse certificate is a list of weighted AM-GM inequalities.
The exponents of the middle monomial are the coordinatewise
midpoint of the two outer exponents. -/
noncomputable section
namespace Prism.Tensor.Cube
open TspKit Finset Radix
open scoped BigOperators
set_option maxHeartbeats 1300000
structure Square where
  l : Index
  c : Index
  r : Index
  a : ℕ
  z : ℕ
  b : ℕ

namespace Square
def Check (s : Square) :=
  s.z^2 ≤ 4*s.a*s.b ∧ ∀ i, (s.l i).val+(s.r i).val = (s.c i).val+(s.c i).val

instance (s : Square) : Decidable s.Check := by unfold Check;infer_instance

def outer (s : Square) := s.a*B^rank s.l+s.b*B^rank s.r
def inner (s : Square) := s.z*B^rank s.c
def fee (s : Square) := s.a+s.b+s.z
def high (s : Square) (y : Core ℝ) := s.a*basis y s.l + s.b*basis y s.r
def low (s : Square) (y : Core ℝ) := s.z*basis y s.c

lemma atom_eq (a b c : Fin 3) (x : ℝ) (h : a.val+b.val = c.val+c.val) :
    atom x a * atom x b = atom x c ^ 2 := by
  unfold atom
  rw [mul_mul_mul_comm,← pow_add,← pow_add,h,show 2-a.val+(2-b.val) = 2-c.val+(2-c.val) by omega]
  ring

lemma square_eq {s : Square} (h : s.Check) (y) : basis y s.l * basis y s.r = basis y s.c ^ 2 := by
  rw [basis,basis,basis,← prod_mul_distrib,← prod_pow]
  exact prod_congr rfl fun i _ => atom_eq _ _ _ _ (h.2 i)

lemma good {s : Square} (h : s.Check) {y} (hy : ∀ i, allowed (y i)) :
    s.low y ≤ s.high y := by
  have he : (s.z:ℝ)^2 ≤ 4*s.a*s.b := by exact_mod_cast h.1
  have ht := mul_le_mul_of_nonneg_right he (sq_nonneg (basis y s.c))
  have hg : (s.low y)^2 ≤ (s.high y)^2 := by
    conv_rhs at ht => rw [← square_eq h]
    unfold low high
    linear_combination ht + sq_nonneg (s.a*basis y s.l-s.b*basis y s.r)
  have hn : 0 ≤ s.high y := add_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (basis_nn hy _)) (mul_nonneg (Nat.cast_nonneg _) (basis_nn hy _))
  nlinarith only [hg,hn]

lemma upper (s : Square) (y) : Enc y s.fee s.outer (s.high y) := by
  exact ((Rep.term s.l s.a).add (Rep.term s.r s.b)).bound (Nat.le_add_right _ _)
lemma lower (s : Square) (y) : Enc y s.fee s.inner (s.low y) :=
  (Rep.term s.c s.z).bound (Nat.le_add_left _ _)

end Square

end Prism.Tensor.Cube
