module

public import Lemmata.TspBounds.TspKit.PrismWalshError
public import Lemmata.TspBounds.TspKit.PrismWalshChecked

@[expose] public section

namespace Lemmata.TspBounds

/-! Translate the kernel tests to real normalized Fourier coefficients.
The upper test reserves one unit at the last decimal for the regularizer. -/
noncomputable section
namespace Prism.Strata.Walsh
open Tensor Finset
open scoped BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

lemma andTwo_iff (f) : andTwo f = true ↔ ∀ b, f b = true := by
  simp [andTwo,Bool.forall_bool,and_comm]
lemma allSigns {f} (h : everySigns f = true) (d : Signs) : f d = true := by
  simp only [everySigns,andTwo_iff] at h
  have he : ![d 0,d 1,d 2,d 3,d 4] = d := by funext i;fin_cases i <;> rfl
  exact he ▸ h (d 0) (d 1) (d 2) (d 3) (d 4)
lemma allWord {f} (h : everyWord f = true) (d : Word) : f d = true := by
  simp only [everyWord,andTwo_iff] at h
  have he : ![d 0,d 1,d 2,d 3,d 4,d 5] = d := by funext i;fin_cases i <;> rfl
  exact he ▸ h (d 0) (d 1) (d 2) (d 3) (d 4) (d 5)

def mass (i : Fin 6) (k : Word) := (denominator i k:ℝ)/10^12

lemma cornerUpper (i : Fin 6) (s : Signs) (h : Word) (hs : cross i s = false) :
    |hat (block (corner i s h)) s| ≤ (high i s - 0.000001) * mass i (corner i s h) := by
  have he := allWord (allSigns (Bool.and_eq_true_iff.mp (checked i)).1 s) h
  simp only [testD,hs,Bool.false_or,den] at he
  obtain ⟨hl,hr⟩ := of_decide_eq_true he
  have hl' := Int.cast_le (R := ℝ) |>.mpr hl
  have hr' := Int.cast_le (R := ℝ) |>.mpr hr
  push_cast at hl' hr'
  have ⟨h₁,h₂⟩ := abs_le.mp (approximation (corner i s h) s)
  unfold high mass
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ scale_pos <;> linarith only [h₁,h₂,hl',hr']

lemma cornerLower (i : Fin 6) (j : Bool) (h : Word) :
    low i j * mass i (corner i (endpoint i j) h) ≤
      hat (block (corner i (endpoint i j) h)) (endpoint i j) := by
  have he := allWord ((andTwo_iff _).mp (Bool.and_eq_true_iff.mp (checked i)).2 j) h
  simp only [testA,den] at he
  have he' := Int.cast_le (R := ℝ) |>.mpr (of_decide_eq_true he)
  push_cast at he'
  have h₁ := (abs_le.mp (approximation (corner i (endpoint i j) h) (endpoint i j))).1
  unfold low mass
  apply le_of_mul_le_mul_left _ scale_pos
  linarith only [h₁,he']

end Prism.Strata.Walsh
