module

public import Lemmata.MatmulRank23.Ternary.Statement
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring

/-!
# Trace formulas and the tensor rank
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

abbrev Axis := Fin 3
abbrev M (K : Type) := Matrix Axis Axis K
abbrev V (K : Type) := Axis → K

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T L : Submodule K (M K)} {P Q : Submodule K (V K)} {p q r : V K}
    {s t u : Set I} {i j : I}

/-- The three input matrices are X, Y, Z in the order of the trace.
Each coefficient matrix is dual to its input under the trace pairing. -/
def Formula (a b c : I → M K) : Prop :=
  ∀ X Y Z : M K, trace (X * Y * Z) =
    ∑ i, trace (a i * X) * trace (b i * Y) * trace (c i * Z)

def Entries (a b c : I → M K) : Prop :=
  ∀ (i j k l m n : Axis),
    ∑ t, a t j i * b t l k * c t n m = if j = k ∧ l = m ∧ n = i then 1 else 0

theorem single_trace (i j k l m n : Axis) (s t u : K) :
    trace (single i j s * single k l t * single m n u) =
      if j = k ∧ l = m ∧ n = i then s*t*u else 0 := by
  by_cases hj : j = k
  · subst k
    rw [single_mul_single_same]
    by_cases hl : l = m
    · subst m
      rw [single_mul_single_same]
      by_cases hn : n = i
      · subst n;simp
      simp [hn,trace_single_eq_of_ne i n _ (Ne.symm hn)]
    rw [single_mul_single_of_ne _ _ _ _ hl]
    simp [hl]
  rw [single_mul_single_of_ne _ _ _ _ hj]
  simp [hj]

theorem formula_iff : Formula a b c ↔ Entries a b c := by
  constructor
  · intro h i j k l m n
    have hh := h (single i j 1) (single k l 1) (single m n 1)
    rw [single_trace] at hh
    simpa [trace_mul_single] using hh.symm
  intro h X Y Z
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X X' hx hx' =>
    simp only [Matrix.mul_add,trace_add,add_mul,sum_add_distrib,hx,hx']
  | h_std_basis i j s =>
    induction Y using Matrix.induction_on' with
    | h_zero => simp
    | h_add Y Y' hy hy' =>
      simp only [trace_add,mul_add,add_mul,sum_add_distrib,hy,hy']
    | h_std_basis k l t =>
      induction Z using Matrix.induction_on' with
      | h_zero => simp
      | h_add Z Z' hz hz' =>
        simp only [trace_add,mul_add,sum_add_distrib,hz,hz']
      | h_std_basis m n u =>
        rw [single_trace]
        refine Eq.trans (b := (∑ e, a e j i * b e l k * c e n m) * (s*t*u)) ?_ ?_
        · rw [h];split <;> simp
        rw [sum_mul]
        apply sum_congr rfl
        intro e _
        simp [trace_mul_single]
        ring

open Lemmata.TensorRank

abbrev coeff {n : ℕ} (a : Fin n → Axis × Axis → F₃) (i : Fin n) : M F₃ :=
  Matrix.of fun j k => a i (k,j)

theorem coordinates_iff {n : ℕ} {a b c : Fin n → Axis × Axis → F₃} :
    Decomposes 3 n a b c ↔ Formula (coeff a) (coeff b) (coeff c) := by
  rw [formula_iff]
  exact ⟨fun h i j k l m n => h (i,j) (k,l) (m,n),fun h i j k =>
    h i.1 i.2 j.1 j.2 k.1 k.2⟩

theorem rank_iff_formula (n : ℕ) :
    Tensor.rank (matmulTensor 3) ≤ n ↔ ∃ a b c : Fin n → M F₃, Formula a b c := by
  rw [Tensor.rank_le_iff,rankLE_iff_decomposes]
  constructor
  · rintro ⟨a,b,c,h⟩
    exact ⟨_,_,_,coordinates_iff.mp h⟩
  rintro ⟨a,b,c,h⟩
  exact ⟨fun i j => a i j.2 j.1,fun i j => b i j.2 j.1,fun i j => c i j.2 j.1,coordinates_iff.mpr h⟩

end

end Lemmata.MatmulRank23.Ternary

namespace Lemmata.MatmulRank23.Ternary.Scalar

/-- Elementary scalar identities used in the arguments over the ternary field. -/
theorem square {r : F₃} (hr : r ≠ 0) : r * r = 1 :=
  (by decide : ∀ t : F₃, t ≠ 0 → t * t = 1) r hr

theorem signs : ∀ a b : F₃, a ≠ 0 → b ≠ 0 → b = a ∨ b = -a := by decide

theorem opposite {r t : F₃} (hr : r ≠ 0) (ht : t ≠ 0) (hne : r ≠ t) : r = -t :=
  (signs _ _ ht hr).resolve_left hne

theorem triple {E : Type} [AddCommGroup E] [Module F₃ E] (x : E) : x + x + x = 0 := by
  simpa only [add_smul,one_smul,zero_smul] using
    congrArg (· • x) (show (1 : F₃)+1+1=0 by decide)

end Lemmata.MatmulRank23.Ternary.Scalar
