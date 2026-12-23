module

public import Lemmata.TspBounds.TspKit.PrismScore

@[expose] public section

namespace Lemmata.TspBounds

/-! A cheap oriented record either violates the simultaneous test
or contributes at least one to the normalized weighted sum. -/
noncomputable section
namespace Prism
open TspKit Finset TspCount Real LocalTest
open scoped BigOperators Classical
open Typical (Row Switch Twists Route Short Shorts Longs Bits Node Arc Seat pass decode lift)
open TspWeighted (valid)
open Weave (Color Name)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
variable {l n : ℕ}

def columns (z : Kinds l n) :=
  univ.filter fun v : Words l n => ∀ i, (z i).2 = Histogram.idx (v i)
def pools (z : Kinds l n) :=
  univ.filter fun x : Shorts (5*l) n => (∀ i, low (x i)) ∧ ∀ i, (z i).1 = level (x i)
def raise (f : Question (Kind l)) (z : Kinds l n) :=
  exp ((mass (5*l) n:ℝ)*τ + (4*(l:ℝ)*n)*(Test.center f z + RowTest.tol))
def subtotal (D : Draw l n) (f : Question (Kind l)) (z : Kinds l n)
    (σ : Route (5*l) n) (y : Twists (5*l) n) :=
  ∑ v ∈ columns z, ∑ x ∈ pools z, raw D f z σ y x v
def count (D : Draw l n) (f : Question (Kind l))
    (σ : Route (5*l) n) (y : Twists (5*l) n) :=
  ∑ z : Kinds l n, raise f z * subtotal D f z σ y

lemma raise_pos (f : Question (Kind l)) (z : Kinds l n) : 0 < raise f z := exp_pos _
lemma subtotal_nn (D : Draw l n) (f z σ y) : 0 ≤ subtotal D f z σ y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => raw_nn _ _ _ _ _ _ _
lemma count_nn (D : Draw l n) (f σ y) : 0 ≤ count D f σ y :=
  sum_nonneg fun _ _ => mul_nonneg (raise_pos _ _).le (subtotal_nn _ _ _ _ _)

lemma in_total (D : Draw l n) (f : Question (Kind l))
    (σ : Route (5*l) n) (y : Twists (5*l) n) (x : Shorts (5*l) n) (v : Words l n)
    (h : ∀ i, low (x i)) :
    raise f (kindOf x v) * raw D f (kindOf x v) σ y x v ≤ count D f σ y := by
  let z := kindOf x v
  have hx : x ∈ pools z := mem_filter.mpr ⟨mem_univ _,h,fun _ => rfl⟩
  have hv : v ∈ columns z := mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩
  have hh : raw D f z σ y x v ≤ subtotal D f z σ y :=
    (single_le_sum (f := fun s => raw D f z σ y s v)
      (fun _ _ => raw_nn _ _ _ _ _ _ _) hx).trans
      (single_le_sum (f := fun u => ∑ s ∈ pools z, raw D f z σ y s u)
        (fun _ _ => sum_nonneg fun _ _ => raw_nn _ _ _ _ _ _ _) hv)
  exact (mul_le_mul_of_nonneg_left hh (raise_pos f z).le).trans
    (single_le_sum (f := fun a => raise f a*subtotal D f a σ y)
      (fun _ _ => mul_nonneg (raise_pos _ _).le (subtotal_nn _ _ _ _ _)) (mem_univ z))

lemma witness {D : Draw l n} {f : Question (Kind l)}
    {σ : Route (5*l) n} {y : Twists (5*l) n}
    (ht : Test.standard f D y) (hc : Cheap D σ y) : 1 ≤ count D f σ y := by
  obtain ⟨x,p,hl,hp,hv,hb⟩ := hc
  let v := emitted D y p
  let z := kindOf x v
  refine le_trans ?_ (in_total D f σ y x v hl)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (raw_lower D f z σ y x p hp hv) (raise_pos f z).le)
  rw [raise,← exp_add]
  apply one_le_exp_iff.mpr
  linarith only [ht z,hb]

lemma detector (D : Draw l n) (f : Question (Kind l)) :
    (𝔼 σ, 𝔼 y, bad D σ y) ≤ 2^(3*n)*((𝔼 y, Test.alarm f D y)+(𝔼 σ, 𝔼 y, count D f σ y)) := by
  have he (σ y) : 0 ≤ Test.alarm f D y + count D f σ y :=
    add_nonneg (Test.alarm_nn _ _ _) (count_nn _ _ _ _)
  have hg (σ y) (h : Typical.Connected (wire D)) (hc : Cheap D σ y) :
      1 ≤ Test.alarm f D y + count D f σ y := by
    rcases lt_or_ge (Test.alarm f D y) 1 with ha|ha
    · exact le_add_of_nonneg_of_le (Test.alarm_nn _ _ _) (witness (Test.below f h ha) hc)
    exact le_add_of_le_of_nonneg ha (count_nn _ _ _ _)
  have H := bad_up D _ he hg
  simp only [expect_add_distrib,Fintype.expect_const] at H
  exact H

end Prism
