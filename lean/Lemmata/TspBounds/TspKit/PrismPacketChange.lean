module

public import Lemmata.TspBounds.TspKit.PrismPacketTaylor

@[expose] public section

namespace Lemmata.TspBounds

/-! Tilting by a short reading is exactly a change of the internal
parameters. Reciprocal sign flips return all enlarged prices to the
domain of the two exterior bounds, keeping each physical mask fixed. -/
noncomputable section
namespace Prism.Strata.Tilt
open Tensor Real Finset
open Typical (Bits spin halfspin)
open Scalar (Label)
open scoped BigOperators
set_option maxHeartbeats 1300000

def move (y r : Core ℝ) : Core ℝ := fun i => y i*exp (r i)
def rate (y r : ℝ) := exp (-r) * (1+(y*exp r)^2)/(1+y^2)
def prefactor (y r : Core ℝ) := ∏ i, rate (y i) (r i)
lemma rate_pos (y r) : 0 < rate y r := by unfold rate;positivity
lemma prefactor_pos (y r) : 0 < prefactor y r := prod_pos fun _ _ => rate_pos _ _

lemma rate_eq (y r) (s : Bits) :
    Tensor.factor y s * exp (-(r*halfspin s)) = rate y r * Tensor.factor (y*exp r) s := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [Tensor.factor,halfspin,spin,rate,exp_neg] <;> field_simp

lemma moved (y r u) :
    Tensor.scale y u * multiplier r u = prefactor y r * Tensor.scale (move y r) u := by
  simp only [Tensor.scale,multiplier,tax,← sum_neg_distrib,exp_sum,prefactor,move,← prod_mul_distrib]
  exact prod_congr rfl fun _ _ => rate_eq _ _ _

variable {y : Core ℝ} {a : ℝ}

lemma reciprocal_entry (hy : ∀ j, 0 ≤ y j) (i) (hi : 1 < y i) (d p) :
    entry y d p = entry (Function.update y i (y i)⁻¹) (shift (delta i) d) p := by
  obtain ⟨u,v,w,_,_,_,he⟩ := entry_pair hy i d p
  have hh := (he (y i)).1
  have hr := (he (y i)⁻¹).2
  simp only [Function.update_eq_self] at hh
  dsimp only at hr
  rw [hh,hr]
  have hp := zero_lt_one.trans hi
  field_simp
  ring

lemma absorb_unbounded (ha : 0 ≤ a) (h : Mask) (v : Rim Label)
    (S : Finset (Fin 6)) (hy : ∀ j, 0 ≤ y j) (hu : ∀ j ∉ S, y j ≤ 1) (d : Signs) :
    (∑ p : Mask, (∏ i, law v i (h i,p i)) * entry y d p) ≤
      Joint.charges a v * (lawH (Joint.newBias a v) h * total y d) := by
  induction S using Finset.induction_on generalizing y d with
  | empty => exact Joint.absorb_entry ha (fun i => ⟨hy i,hu _ (notMem_empty _)⟩) h v d
  | @insert i S _ ih =>
    rcases le_or_gt (y i) 1 with hi|hi
    · exact ih hy (fun j hj => by
        by_cases he : j = i
        · exact he.symm ▸ hi
        exact hu j (by simp [he,hj])) d
    have hp : 0 < y i := zero_lt_one.trans hi
    have hn (j) : 0 ≤ Function.update y i (y i)⁻¹ j := by
      by_cases hj : j = i
      · subst j;rw [Function.update_self];positivity
      rw [Function.update_of_ne hj]
      exact hy j
    have hs (j) (hj : j ∉ S) : Function.update y i (y i)⁻¹ j ≤ 1 := by
      by_cases he : j = i
      · subst j;rw [Function.update_self];exact inv_le_one_of_one_le₀ hi.le
      rw [Function.update_of_ne he]
      exact hu j (by simp [he,hj])
    simp only [total,reciprocal_entry hy i hi d]
    exact ih hn hs (shift (delta i) d)

theorem absorb (ha : 0 ≤ a) (hy : ∀ i, 0 ≤ y i) (v : Rim Label) (d : Signs) :
    Tensor.raw y (law v) d ≤ Joint.charges a v * fair y (Joint.newBias a v) d := by
  rw [fair,mul_sum]
  exact sum_le_sum fun h _ => absorb_unbounded ha h v univ hy (by simp) _



lemma scale_spin (i : Fin 6) (y : Core ℝ) (u : Tensor.Short) :
    Tensor.scale y u * halfspin (u i) =
      (Tensor.scale (Function.update y i 0) u -
        Tensor.scale (Function.update y i 0) (Tensor.flip i u)*y i^2)/(1+y i^2) := by
  have he : Tensor.flip i u i = mirror (u i) := by
    change (if i = i then _ else _) = _
    rw [ite_eq_left rfl]
  have hs : Tensor.scale y u = Tensor.factor (y i) (u i) * rest i y u := by
    simpa only [Function.update_eq_self] using remove i y u (y i)
  rw [hs,remove,remove,rest_flip,he]
  rcases hu : u i with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [Tensor.factor,halfspin,spin,mirror] <;> ring

end Prism.Strata.Tilt
