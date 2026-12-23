module

public import Lemmata.TspBounds.TspKit.PrismReciprocal

@[expose] public section

namespace Lemmata.TspBounds

/-! Fair exterior physical bits give two independent sign pairings.
The packet is regularized uniformly at zero. -/
noncomputable section
namespace Prism.Tensor
open TspKit Real Finset TspCount LocalTest LogChord
open scoped BigOperators
open Typical (Bits spin)
open Weave (Color)
set_option maxHeartbeats 1300000
variable {y : Core ℝ} {B : Rim ℝ}

def allowed (y : ℝ) := 0 ≤ y ∧ y ≤ 1
def bounded (b : ℝ) := -1 ≤ b ∧ b ≤ 1
def total (y : Core ℝ) (d : Signs) := ∑ p, entry y d p
def density (b : ℝ) (h : Bool) := (1+spin h*b)/4
def lawH (B : Rim ℝ) (h : Mask) := ∏ i, density (B i) (h i)
def fair (y : Core ℝ) (B : Rim ℝ) (d : Signs) :=
  ∑ h : Mask, lawH B h * total y (shift (offset h) d)
def sample (y : Core ℝ) (B : Rim ℝ) (d : Signs) := tiny + fair y B d
def score (y : Core ℝ) (B : Rim ℝ) := 𝔼 d, log (sample y B d)

lemma total_nn (hy : ∀ i, allowed (y i)) (d) : 0 ≤ total y d :=
  sum_nonneg fun _ _ => entry_nn (fun j => (hy j).1) _ _
lemma density_nn {b : ℝ} (hb : bounded b) (h) : 0 ≤ density b h := by
  unfold bounded at hb
  cases h <;> norm_num [density,spin] <;> linarith
lemma lawH_nn (hb : ∀ i, bounded (B i)) (h) : 0 ≤ lawH B h :=
  prod_nonneg fun _ _ => density_nn (hb _) _
lemma sample_pos (hy : ∀ i, allowed (y i)) (hb : ∀ i, bounded (B i)) (d) :
    0 < sample y B d := add_pos_of_pos_of_nonneg tiny_pos (sum_nonneg fun _ _ =>
      mul_nonneg (lawH_nn hb _) (total_nn hy _))

lemma paired_internal (hy : ∀ i, allowed (y i)) (hb : ∀ i, bounded (B i)) (i : Fin 6) :
    Paired LogChord.inside (fun x => sample (Function.update y i x) B) := by
  apply paired_in (changeSign (delta i))
  intro d
  change Reciprocal (fun x => sample (Function.update y i x) B d)
    (fun x => sample (Function.update y i x) B (shift (delta i) d))
  refine Reciprocal.add (Reciprocal.const tiny_pos.le) ?_
  unfold fair
  apply Reciprocal.sum
  intro h
  simp only [shift_comm (offset h) (delta i)]
  refine Reciprocal.mul (lawH_nn hb h) ?_
  unfold total
  apply Reciprocal.sum
  exact fun p => entry_pair (fun j => (hy j).1) i _ p

def unit (i : Color) : Mask := fun j => decide (i = j)
def swapH (i : Color) : Equiv.Perm Mask :=
  Function.Involutive.toPerm (fun h : Mask => fun j => unit i j ^^ h j)
    (by intro h;funext j;simp)

lemma offset_swap (i : Color) (h : Mask) :
    offset (swapH i h) = shift (offset (unit i)) (offset h) := by
  funext j
  fin_cases j <;> rfl

lemma twice (i : Color) (h : Mask) (d : Signs) :
    shift (offset (swapH i h)) (shift (offset (unit i)) d) = shift (offset h) d := by
  rw [offset_swap]
  funext j
  simp only [shift]
  cases offset (unit i) j <;> cases offset h j <;> cases d j <;> rfl

lemma H_pair (i : Color) (h : Mask) (hb : ∀ i, bounded (B i)) :
    Opposite (fun x => lawH (Function.update B i x) h)
      (fun x => lawH (Function.update B i x) (swapH i h)) := by
  let c := ∏ j ∈ univ.erase i, density (B j) (h j)
  have hc : 0 ≤ c := prod_nonneg fun _ _ => density_nn (hb _) _
  have split (p : Mask) (x) (hp : ∀ j, j ≠ i → p j = h j) :
      lawH (Function.update B i x) p = c*density x (p i) := by
    rw [lawH,← prod_erase_mul _ _ (mem_univ i),Function.update_self]
    exact congrArg (· * density x (p i)) (prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (mem_erase.mp hj).1,hp j (mem_erase.mp hj).1])
  have he (j) (hj : j ≠ i) : swapH i h j = h j := by
    change (decide (i = j) ^^ h j) = _
    simp [Ne.symm hj]
  have hi : swapH i h i = !(h i) := by
    change (decide (i = i) ^^ h i) = _
    simp
  simp only [split h _ (fun _ _ => rfl),split _ _ he,hi]
  apply Opposite.mul hc
  refine ⟨1/4,spin (h i)/4,?_,?_,fun x => ?_⟩ <;> cases h i <;>
    norm_num [density,spin] <;> constructor <;> ring



lemma paired_external (hy : ∀ i, allowed (y i)) (hb : ∀ i, bounded (B i)) (i : Color) :
    Paired LogChord.outside (fun x => sample y (Function.update B i x)) := by
  apply paired_out (changeSign (offset (unit i)))
  intro d
  change Opposite (fun x => sample y (Function.update B i x) d)
    (fun x => sample y (Function.update B i x) (shift (offset (unit i)) d))
  refine Opposite.add (Opposite.const tiny_pos.le) ?_
  have he (x) : fair y (Function.update B i x) (shift (offset (unit i)) d) =
      ∑ h : Mask, total y (shift (offset h) d) * lawH (Function.update B i x) (swapH i h) := by
    rw [fair,← Equiv.sum_comp (swapH i)]
    exact sum_congr rfl fun h _ => by rw [twice,mul_comm]
  have hl (x) : fair y (Function.update B i x) d =
      ∑ h : Mask, total y (shift (offset h) d) * lawH (Function.update B i x) h :=
    sum_congr rfl fun _ _ => mul_comm _ _
  simp only [he,hl]
  apply Opposite.sum
  exact fun h => Opposite.mul (total_nn hy _) (H_pair i h hb)

end Prism.Tensor
