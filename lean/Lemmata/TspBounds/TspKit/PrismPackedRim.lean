module

public import Lemmata.TspBounds.TspKit.PrismSwap
public import Lemmata.TspBounds.TspKit.PrismSpinTest

@[expose] public section

namespace Lemmata.TspBounds

/-! Three packed binary contractions. The exact coefficient action
uses a sum over all eight shifted masks. -/
namespace Prism.Tensor.Pack
open TspKit Finset Radix
open scoped BigOperators
open Weave (Color)
set_option maxHeartbeats 1300000
abbrev WordC := Rim C
def out (i : Color) (c : C) (v : ℕ) :=
  Nat.add (Nat.mul (weight c false) v) (Nat.mul (weight c true) (swap i v))
def blend (i : Color) (c : C) (g : Signs → ℕ) (d : Signs) :=
  weight c false * g d + weight c true * g (flip i d)
def passes (x : WordC) (v : ℕ) :=
  out 2 (x 2) (out 1 (x 1) (out 0 (x 0) v))
def value (x : WordC) (g : Signs → ℕ) :=
  blend 2 (x 2) (blend 1 (x 1) (blend 0 (x 0) g))
def ext (x : WordC) (h : Mask) := ∏ i, weight (x i) (h i)
def act (i : Color) (b : Bool) (d : Signs) := if b then flip i d else d

lemma out_eq (i c g) (h : ∀ d, g d < 2^122) :
    out i c (lane g) = lane (blend i c g) := by
  change weight c false * lane g + weight c true * swap i (lane g) = _
  rw [swap_eq _ _ h,lane,lane,lane,collect_mul,collect_mul,collect_add]
  rfl
lemma step_bound {g : Signs → ℕ} {m : ℕ} (h : ∀ d, g d ≤ m) (i c d) :
    blend i c g d ≤ 3*outer*m := by
  refine (Nat.add_le_add (Nat.mul_le_mul_left (weight c false) (h d))
    (Nat.mul_le_mul_left (weight c true) (h (flip i d)))).trans ?_
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (weight_sum c)

lemma passes_eq (x : WordC) (g : Signs → ℕ) (h : ∀ d, g d ≤ 2^48) :
    passes x (lane g) = lane (value x g) ∧ (∀ d, value x g d < 2^122) := by
  have hh := step_bound h 0 (x 0)
  have he := step_bound hh 1 (x 1)
  have ht := step_bound he 2 (x 2)
  refine ⟨?_,fun d => (ht d).trans_lt (by decide)⟩
  rw [passes,out_eq _ _ _ (fun d => (h d).trans_lt (by decide)),
    out_eq _ _ _ (fun d => (hh d).trans_lt (by decide)),
    out_eq _ _ _ (fun d => (he d).trans_lt (by decide))]
  rfl

lemma blend_eq (i c g d) : blend i c g d =
    ∑ b : Bool, weight c b * g (act i b d) := by
  rw [Fintype.sum_bool,add_comm]
  rfl
lemma act_eq (i j k : Bool) (d) :
    act 0 i (act 1 j (act 2 k d)) = shift (offset ![i,j,k]) d := by
  funext l
  fin_cases l <;> cases i <;> cases j <;> cases k <;>
    simp [act,flip,changeSign,shift,offset,unit]

lemma value_eq (x : WordC) (g : Signs → ℕ) (d) :
    value x g d = ∑ h : Mask, ext x h * g (shift (offset h) d) := by
  rw [← Equiv.sum_comp Cube.masks, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,value,blend_eq,mul_sum,act_eq]
  rw [sum_comm]
  conv_lhs => arg 2; ext;rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [ext,Fin.prod_univ_three]
  change _ = weight (x 0) i * weight (x 1) j * weight (x 2) k *
    g (shift (offset ![i,j,k]) d)
  ring

end Prism.Tensor.Pack
