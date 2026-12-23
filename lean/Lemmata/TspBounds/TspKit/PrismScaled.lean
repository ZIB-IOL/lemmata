module

public import Lemmata.TspBounds.TspKit.PrismPhysical

@[expose] public section

namespace Lemmata.TspBounds

/-! Six local rational enclosures and the arbitrary integer maximum. -/
noncomputable section
namespace Prism.Tensor
open Real Finset TspCount LocalTest
open scoped BigOperators
open Typical (Bits spin)
open Weave (Color)
set_option maxHeartbeats 1300000

def step (q j z e : Bool) : ℕ :=
  if q then
    if j then (if z then 76382627303 else 55133376617)
    else if z then 7491396878 else if e then 94420223197 else 151071808837
  else if j ^^ z then 49588317861 else 1000000000000

def localWeight (q j z e : Bool) :=
  weight (inner e) (first q j) (read (bit q j) (z,z ^^ !q))

lemma one_step (q j z e : Bool) :
    localWeight q j z e * base10 ≤ step q j z e ∧
    (step q j z e:ℝ) ≤ extra * (localWeight q j z e * base10) := by
  have ha := (agrees q j (z,z ^^ !q)).mpr rfl
  simp only [localWeight,weight,ha,ite_true]
  change close _ _
  cases q <;> cases j <;> cases z <;> cases e <;>
    first | exact toll_0 | exact toll_3004 | exact toll_1890 | exact toll_2360 |
      exact toll_4894 | exact toll_2572 | exact toll_2898

def units : ℕ := base10^6
def excess : ℝ := extra^6
def encloses (w : ℝ) (n : ℕ) := w * units ≤ n ∧ (n:ℝ) ≤ excess * (w * units)
def pointRate (q j : Word) (p : Mask) (X : Word) (i : Fin 6) :=
  step (q i) (j i) (X i) (flag (complete q X) (face clear p) i)
def multi (q j : Word) (p : Mask) (X : Word) := ∏ i, pointRate q j p X i

lemma bounds (q j : Word) (p : Mask) (X : Word) :
    encloses (weightAt (center q j) (reading q j) (face clear p) (complete q X)) (multi q j p X) := by
  let f (i) := weight (inner (flag (complete q X) (face clear p) i)) (first (q i) (j i))
    (read (bit (q i) (j i)) (X i,X i ^^ !(q i)))
  have hh (i) : f i * base10 ≤ pointRate q j p X i ∧ (pointRate q j p X i:ℝ) ≤ extra * (f i * base10) :=
    one_step _ _ _ _
  have hx (i) (_ : i ∈ univ) : 0 ≤ f i * base10 := mul_nonneg (weight_nn _ _ _) (by positivity)
  have he := prod_le_prod₀ hx (fun i _ => (hh i).1)
  have hg := prod_le_prod₀ (s := univ) (fun i _ => Nat.cast_nonneg (α := ℝ) (pointRate q j p X i))
    (fun i _ => (hh i).2)
  simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at he hg
  rw [encloses,multi,units,excess,Nat.cast_prod,Nat.cast_pow]
  exact ⟨he,hg⟩

def take (q j : Word) (p : Mask) (c : Bits) : ℕ :=
  if passes q p c then multi q j p (build q p c) else 0
def win (q j : Word) (p : Mask) : ℕ := univ.sup' univ_nonempty (take q j p)

lemma take_bound (q j : Word) (p : Mask) (c : Bits) :
    encloses (candidate (center q j) (reading q j) (face clear p) (insideBits q p c)) (take q j p c) := by
  rw [candidate,matching,take]
  split
  · exact bounds _ _ _ _
  simp [encloses]

lemma scale_pos : 0 < (units:ℝ) := by norm_num [units,base10]
lemma excess_pos : 0 < excess := by norm_num [excess,extra]

end Prism.Tensor
