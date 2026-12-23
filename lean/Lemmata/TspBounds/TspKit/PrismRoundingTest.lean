module

public import Lemmata.TspBounds.TspKit.PrismCoefficient

@[expose] public section

namespace Lemmata.TspBounds

/-! A verified conversion from the local toll scale to 38 binary
places. Leave one unit in every field for the positive regularizer. -/
namespace Prism.Tensor.Pack
open TspKit Finset Radix
open scoped BigOperators
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 400
abbrev SixTris := Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3
def tris : SixTris ≃ Powers where
  toFun p := ![p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2]
  invFun x := (x 0,x 1,x 2,x 3,x 4,x 5)
  left_inv _ := rfl
  right_inv x := by funext i;fin_cases i <;> rfl

def three (f : Fin 3 → ℕ) := f 0 + f 1 + f 2
def sumP (f : Powers → ℕ) :=
  three fun a => three fun b => three fun c => three fun d => three fun e => three fun g =>
    f ![a,b,c,d,e,g]
def extract (v : ℕ) (s : Powers) :=
  Nat.mod (Nat.shiftRight v (42 * place s)) (2^42)
def stretch (v : ℕ) := sumP fun s => Nat.shiftLeft (extract v s) (336 * place s)
def fits (d : Signs) (v : ℕ) :=
  Radix.test (2^320 * ones base 729) (4*units * stretch v)
    (scale * raw d + (4*units)*ones base 729)

lemma sumP_eq (f) : sumP f = ∑ s, f s := by
  rw [← Equiv.sum_comp tris]
  simp only [sumP,three,Fintype.sum_prod_type,Fin.sum_univ_three]
  rfl
lemma stretch_eq (v) : stretch v = collect base place (extract v) := by
  rw [stretch,sumP_eq,collect]
  refine sum_congr rfl fun s _ => ?_
  exact (Nat.shiftLeft_eq _ _).trans (by rw [pow_mul];rfl)
lemma extract_le (v s) : extract v s ≤ cap 6 := (Nat.mod_lt _ (by decide : 0 < 2^42)).le

lemma check_spec (d v) (h : fits d v = true) (s) :
    scale * coeff d s + 4*units ≤ 4*units*extract v s := by
  let a := fun s => 4*units*extract v s
  let b := fun s => scale * coeff d s + 4*units
  have ha (s) : a s ≤ 2^320 :=
    (Nat.mul_le_mul_left _ (extract_le v s)).trans (by decide)
  have hb (s) : b s ≤ 2^320 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (coeff_le d s)) _).trans (by decide)
  have hc : Fintype.card Powers * (2^320+2^320) < 2^336 := by
    rw [place_full.full];decide
  have he : Radix.test (control place 320 336) (collect base place a) (collect base place b) = true := by
    change Radix.test (collect base place (fun _ => 2^320))
      (collect base place (fun s => 4*units*extract v s))
      (collect base place (fun s => scale*coeff d s+4*units)) = true
    rw [full_const place_full (by decide : 1 < base),← collect_mul,← collect_add,← collect_mul,
      full_const place_full (by decide : 1 < base),← stretch_eq,← raw_eq]
    exact h
  exact compare (by decide : 320 < 336) place_full.inj hc ha hb he s

def seed (v : Signs → ℕ) (z : Cell 6) := extract (v z.2) z.1
lemma seed_raw (v) : Raw (seed v) := fun _ => extract_le _ _

end Prism.Tensor.Pack
