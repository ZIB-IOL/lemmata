module

public import Lemmata.SparseEquilibria.FullInput

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Polynomial sizes and accuracy on every family of full instances with
inverse-polynomial source slack, measured in the binary input code. -/

open Real Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax
open Asm Size
open Superstring.BitCode Superstring.BitCode.Poly Ranked Enum NumE
open Complexity PaperMembership
open OutF PDDec AllowE

open Polynomial

theorem FullBound.binary {f : PositiveFull → ℝ} (hf : FullBound f) (R : Polynomial ℕ) :
    ∃ P : Polynomial ℕ, ∀ {A : FullInstance} {c : PDBin.BCode}, PDBin.BAgree c A →
      ∀ hn : 0 < A.n, (A.ζ : ℝ)⁻¹ ≤ (R.eval (bitSize c) : ℕ) →
        f ⟨A,hn⟩ ≤ (P.eval (bitSize c) : ℕ) := by
  obtain ⟨Q,hQ⟩ := hf
  refine ⟨Q.comp (X + C 4 * R),fun {A c} hc hn hz => (hQ _).trans ?_⟩
  rw [Nat.cast_le,eval_comp]
  apply eval_mono_nat
  simp only [fullSize,eval_add,eval_X,eval_mul,eval_C]
  apply Nat.add_le_add
  · have hs : c.2.1.length = A.sets.length := by
      simpa only [PDBin.expand,List.length_map] using congrArg List.length hc.sets
    have hd : c.1 = A.n := hc.n
    obtain ⟨n,l,t⟩ := c
    have hl := length_le_bitSize l
    simp only [bitSize_prod,bitSize_nat] at *
    omega
  · apply Nat.ceil_le.mpr
    rw [inv_div,div_eq_mul_inv,Nat.cast_mul]
    push_cast
    exact mul_le_mul_of_nonneg_left hz (by norm_num)

/-- A single polynomial bounds the visible length and both reciprocal margins. -/
theorem full_accuracy (H lam : ℕ) (R : Polynomial ℕ) :
    ∃ P : Polynomial ℕ, ∀ {A : FullInstance} {c : PDBin.BCode}, PDBin.BAgree c A →
      0 < A.n → (A.ζ : ℝ)⁻¹ ≤ (R.eval (bitSize c) : ℕ) →
      let B : ℝ := (P.eval (bitSize c) : ℕ)
      mBar A H ≤ B ∧ (finδ A H)⁻¹ ≤ B ∧ (finTol A H lam : ℝ)⁻¹ ≤ B := by
  obtain ⟨P,hP⟩ := (poly_mBar H).binary R
  obtain ⟨Q,hQ⟩ := (poly_finδ_inv H).binary R
  obtain ⟨S,hS⟩ := (full_finTol_inv H lam).binary R
  refine ⟨P + Q + S,fun {A c} hc hn hz => ?_⟩
  simp only [eval_add,Nat.cast_add]
  have hp := Nat.cast_nonneg (α := ℝ) (P.eval (bitSize c))
  have hq := Nat.cast_nonneg (α := ℝ) (Q.eval (bitSize c))
  have hs := Nat.cast_nonneg (α := ℝ) (S.eval (bitSize c))
  exact ⟨(hP hc hn hz).trans (by linarith), (hQ hc hn hz).trans (by linarith),
    (hS hc hn hz).trans (by linarith)⟩

end Lemmata.SparseEquilibria.Exchange
