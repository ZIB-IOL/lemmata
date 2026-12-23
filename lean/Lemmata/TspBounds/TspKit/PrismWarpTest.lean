module

public import Lemmata.TspBounds.TspKit.PrismWarpSlices
public import Lemmata.TspBounds.TspKit.PrismWarpCache

@[expose] public section

namespace Lemmata.TspBounds

/-! Check the two inequalities with natural numbers. The opposite sign
is read separately, so no relation between rounded seeds is presumed. -/
noncomputable section
namespace Prism.Warp.Basis
open TspKit Tensor Finset
open Tensor.Cube (Index)
open scoped BigOperators
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 400

def three (f : Fin 3 → Bool) := f 0 && f 1 && f 2
def all (f : Index → Bool) :=
  three fun a => three fun b => three fun c => three fun d => three fun e => three fun z =>
    f ![a,b,c,d,e,z]
def measure (A B C D E : ℕ) :=
  Nat.ble (1001*D+21000*B) (21000*A+1001*E) &&
  Nat.ble (1001*(A+25*B+C)+1000*(9*B+E)) (1000*(9*A+D))
def test (v w : ℕ) (i : Fin 6) := all fun s =>
  if s i = 0 then
    measure (read v s) (read v (Function.update s i 1)) (read v (Function.update s i 2))
      (read w s) (read w (Function.update s i 1))
  else true
def run (d : Signs) (i : Fin 6) :=
  test (join cache d) (join cache (shift (delta i) d)) i

lemma three_spec {f} (h : three f = true) (j) : f j = true := by
  simp only [three,Bool.and_eq_true] at h
  fin_cases j <;> tauto
lemma all_spec {f} (h : all f = true) (s) : f s = true := by
  rw [show s = ![s 0,s 1,s 2,s 3,s 4,s 5] by funext j;fin_cases j <;> rfl]
  exact three_spec (three_spec (three_spec (three_spec (three_spec (three_spec h _) _) _) _) _) _

lemma measure_spec {a b c d e} (h : measure a b c d e = true) :
    1001*((d:ℝ)-e) ≤ 21000*((a:ℝ)-b) ∧
    1001*((a:ℝ)+25*b+c) ≤ 1000*(9*((a:ℝ)-b)+((d:ℝ)-e)) := by
  simp only [measure,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨hl,hu⟩ := h
  have he := (Nat.cast_le (α := ℝ)).mpr hl
  have hg := (Nat.cast_le (α := ℝ)).mpr hu
  push_cast at he hg
  constructor <;> linarith only [he,hg]

lemma run_spec {d i} (h : run d i = true) (s : Index) :
    1001*line (tower (shift (delta i) d)) i s 0 ≤ 21000*line (tower d) i s 0 ∧
    1001*line (tower d) i s 1 ≤
      1000*(9*line (tower d) i s 0 + line (tower (shift (delta i) d)) i s 0) := by
  have hh : test (tower d) (tower (shift (delta i) d)) i = true := by
    simpa only [run,tower,show seed = cache from funext seed_cache] using h
  have hi := all_spec hh (Function.update s i 0)
  simp only [Function.update_self,Function.update_idem,ite_true] at hi
  obtain ⟨hl,hu⟩ := measure_spec hi
  rw [← line_zero,← line_zero] at hl
  rw [← line_one,← line_zero,← line_zero] at hu
  constructor <;> linarith only [hl,hu]

lemma folded_spec {d i} (h : run d i = true) {y : Core ℝ} (hy : ∀ j, kept (y j)) :
    1001*folded (Function.update y i 0) (shift (delta i) d) ≤
      21000*folded (Function.update y i 0) d ∧
    1001*folded (Function.update y i 1) d ≤
      1000*(9*folded (Function.update y i 0) d + folded (Function.update y i 0) (shift (delta i) d)) := by
  have hh := sum_le_sum (s := univ) (fun s _ =>
    mul_le_mul_of_nonneg_right (run_spec h s).1 (side_nn hy i s))
  have hg := sum_le_sum (s := univ) (fun s _ =>
    mul_le_mul_of_nonneg_right (run_spec h s).2 (side_nn hy i s))
  simp only [add_mul,mul_assoc,← mul_sum,sum_add_distrib,slice] at hh hg
  constructor <;> linarith only [hh,hg]

end Prism.Warp.Basis
