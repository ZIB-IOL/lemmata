module

public import Lemmata.TspBounds.TspKit.PrismSide

@[expose] public section

namespace Lemmata.TspBounds

/-! A Boolean verification condition for one signed spin inequality.
The last theorem uses all six conditions at the 32 sign vectors. -/
noncomputable section
namespace Prism.Tensor.Cube
open TspKit Finset Radix
open scoped BigOperators
open Weave (Color)
set_option maxHeartbeats 1300000
abbrev Three := Bool × Bool × Bool
def masks : Three ≃ Mask where
  toFun p := ![p.1,p.2.1,p.2.2]
  invFun x := (x 0,x 1,x 2)
  left_inv _ := rfl
  right_inv x := by funext i;fin_cases i <;> rfl

def half (d : Signs) (i : Color) (b : Bool) :=
  both fun x => both fun y => both fun z =>
    let p : Mask := ![x,y,z]
    if p i = b then fast d p else 0
def factorA (i : Color) (b : Bool) := 100000001 * adverse i b
def factorB (i : Color) (b : Bool) := 100000000 * favorable i b
def check (d : Signs) (i : Color) (b : Bool) (L : Witness) :=
  test L (200000000000 * (8*volume)) (factorA i b * half d i (!b)) (factorB i b * half d i b)

lemma half_eq (d : Signs) (i : Color) (b : Bool) : half d i b = side (column d) i b := by
  rw [side,← Equiv.sum_comp masks]
  simp only [half,both,Fintype.sum_prod_type,Fintype.sum_bool,fast_eq]
  rfl

lemma side_bound (d : Signs) (i : Color) (b : Bool) (y) :
    Enc y (8*volume) (half d i b) (side (expanded y d) i b) := by
  have he (p : Mask) : Enc y volume (if p i = b then column d p else 0)
      (if p i = b then expanded y d p else 0) := by
    split
    · exact encoded_column _ _ _
    exact Rep.nil _
  have hh := Rep.sum he
  rw [sum_const,card_univ,show Fintype.card Mask = 8 by simp [Mask,Rim,Color],smul_eq_mul] at hh
  rw [half_eq]
  exact hh

lemma verified {y} (hy : ∀ i, allowed (y i)) (d : Signs) (i : Color) (b : Bool)
    (L : Witness) (h : check d i b L = true) : Better (entry y d) i b := by
  have ha : factorA i b ≤ 200000000000 := by unfold factorA adverse limit; split_ifs <;> decide +kernel
  have hb : factorB i b ≤ 200000000000 := by unfold factorB favorable limit; split_ifs <;> decide +kernel
  have hg := deduct hy ((Rep.mul _ (side_bound d i (!b) y)).bound (Nat.mul_le_mul_right _ ha))
    ((Rep.mul _ (side_bound d i b y)).bound (Nat.mul_le_mul_right _ hb)) L h
  refine enough hy d i b ?_
  simpa only [factorA,factorB,Nat.cast_mul,Nat.cast_ofNat] using hg

def Ready (d : Signs) : Prop := ∀ i b, ∃ L, check d i b L = true

theorem of_checks (h : ∀ d, Ready d) : Boundary := by
  intro y hy d
  refine balanced_of _ fun i b => ?_
  obtain ⟨L,hL⟩ := h d i b
  exact verified hy d i b L hL

end Prism.Tensor.Cube
