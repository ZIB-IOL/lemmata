module

public import Lemmata.TspBounds.TspKit.PrismFair

@[expose] public section

namespace Lemmata.TspBounds

/-! The eight internal and five exterior knots of the joint certificate.
Integer contractions use upward rounding, at 32 and 23 bits. -/
noncomputable section
namespace Prism.Tensor.Pack
open Real Finset
open scoped BigOperators
open Typical (spin)
set_option maxHeartbeats 1300000
abbrev A := Fin 8
abbrev C := Fin 5
def yy : A → ℕ := ![100000, 57205, 41332, 31821, 23216, 17147, 11768, 4115]
def bb : C → ℕ := ![0, 47791, 69891, 79552, 87166]
def T (i : A) := (yy i:ℝ)/100000
def U (i : C) := (bb i:ℝ)/100000
def inner : ℕ := 2^32
def outer : ℕ := 2^23
def scale : ℕ := 2^38
def times (j : Fin 3) (y : ℝ) := y^j.val/(1+y^2)
def part (j : Fin 3) (x : ℕ) := x^j.val*100000^(2-j.val)
def ceilDiv (n d : ℕ) := (n+d-1)/d
def factor (i : A) (j : Fin 3) :=
  ceilDiv (inner * part j (yy i)) (100000^2+(yy i)^2)
def weight (i : C) (b : Bool) :=
  ceilDiv (outer * (if b then 100000-bb i else 100000+bb i)) 100000

lemma yy_le : ∀ i, yy i ≤ 100000 := by decide +kernel
lemma bb_le : ∀ i, bb i < 100000 := by decide +kernel
lemma T_ok (i) : allowed (T i) := by
  refine ⟨by unfold T;positivity,?_⟩
  rw [T,div_le_iff₀ (by norm_num),one_mul]
  exact_mod_cast yy_le i
lemma U_ok (i) : bounded (U i) := by
  have hh : (bb i:ℝ) < 100000 := by exact_mod_cast bb_le i
  rw [bounded,U]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (bb i)]

lemma factor_sum : ∀ i, (factor i 0+factor i 1+factor i 2) ≤ 2*inner := by decide +kernel
lemma weight_sum : ∀ i, weight i false+weight i true ≤ 3*outer := by decide +kernel

lemma part_eq (i : A) (j : Fin 3) : times j (T i) =
    (part j (yy i):ℝ)/(100000^2+(yy i:ℝ)^2) := by
  unfold times T part
  fin_cases j <;> norm_num <;> field_simp <;> ring

lemma factor_bound (i : A) (j : Fin 3) : (inner:ℝ)*times j (T i) ≤ factor i j := by
  have he : ∀ i j, inner*part j (yy i) ≤ factor i j*(100000^2+yy i^2) := by decide +kernel
  rw [part_eq,← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact_mod_cast he i j

lemma weight_bound (i : C) (b : Bool) :
    (outer:ℝ)*(1+spin b*U i) ≤ weight i b := by
  have ha : ∀ i, outer*(100000+bb i) ≤ weight i false * 100000 := by decide +kernel
  have hb : ∀ i, outer*(100000-bb i) ≤ weight i true * 100000 := by decide +kernel
  cases b
  · have hh : (outer:ℝ)*(100000+bb i) ≤ weight i false * 100000 := by exact_mod_cast ha i
    norm_num [spin,U]
    linarith
  have hh := (Nat.cast_le (α := ℝ)).mpr (hb i)
  rw [Nat.cast_mul,Nat.cast_sub (bb_le i).le,Nat.cast_mul] at hh
  norm_num [spin,U] at *
  linarith

end Prism.Tensor.Pack
