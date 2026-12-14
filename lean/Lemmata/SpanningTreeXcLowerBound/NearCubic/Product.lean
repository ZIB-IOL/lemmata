module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Finite product measures and their one-coordinate recursion. -/

namespace BranchingSpread
open Finset
noncomputable section
variable {V : Type} [DecidableEq V] {G E : Finset V} {p : ℝ}

def weight (G : Finset V) (p : ℝ) (W : Finset V) :=
  p ^ W.card * (1-p) ^ (G \ W).card

def ber (G : Finset V) (p : ℝ) (f : Finset V → ℝ) :=
  ∑ W ∈ G.powerset, weight G p W * f W

lemma weight_nonneg (h : 0 ≤ p) (h' : p ≤ 1) (W : Finset V) :
    0 ≤ weight G p W :=
  mul_nonneg (pow_nonneg h _) (pow_nonneg (sub_nonneg.mpr h') _)

lemma ber_mono {f g : Finset V → ℝ} (h : 0 ≤ p) (h' : p ≤ 1)
    (hle : ∀ W ⊆ G, f W ≤ g W) : ber G p f ≤ ber G p g :=
  sum_le_sum (fun W hW => mul_le_mul_of_nonneg_left (hle W (mem_powerset.mp hW))
    (weight_nonneg h h' W))

lemma ber_const (G : Finset V) (p c : ℝ) : ber G p (fun _ => c) = c := by
  have mass : ∑ W ∈ G.powerset, weight G p W = 1 := by
    simpa [weight, prod_const] using
        (Finset.prod_add (fun _ => p) (fun _ => 1-p) G).symm
  rw [ber, ← sum_mul, mass, one_mul]

lemma ber_nonneg {f : Finset V → ℝ} (h : 0 ≤ p) (h' : p ≤ 1)
    (hf : ∀ W ⊆ G, 0 ≤ f W) : 0 ≤ ber G p f :=
  (ber_const G p 0).ge.trans (ber_mono h h' hf)

lemma ber_insert {v : V} (hv : v ∉ G) (p : ℝ) (f : Finset V → ℝ) :
    ber (insert v G) p f = (1-p) * ber G p f +
      p * ber G p (fun W => f (insert v W)) := by
  unfold ber
  rw [sum_powerset_insert hv, mul_sum, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro W hW
    have hn : v ∉ W := fun h => hv ((mem_powerset.mp hW) h)
    have hdiff : insert v G \ W = insert v (G \ W) := by
      ext w
      by_cases he : w = v <;> simp [he, hn]
    simp only [weight, hdiff, card_insert_of_notMem (show v ∉ G \ W by simp [hv]), pow_succ]
    ring
  · apply sum_congr rfl
    intro W hW
    have hn : v ∉ W := fun h => hv ((mem_powerset.mp hW) h)
    have hdiff : insert v G \ insert v W = G \ W := by
      ext w
      by_cases he : w = v <;> simp [he, hv]
    simp only [weight, hdiff, card_insert_of_notMem hn, pow_succ]
    ring

/-- Explicit interchange of the trial average with a finite sum. -/
lemma ber_sum {ι : Type} (T : Finset ι) (f : ι → Finset V → ℝ) :
    ber G p (fun W => ∑ i ∈ T, f i W) = ∑ i ∈ T, ber G p (f i) := by
  unfold ber
  simp_rw [mul_sum]
  rw [sum_comm]

lemma ber_lin (p a b : ℝ) (f g : Finset V → ℝ) :
    ber G p (fun W => a * f W + b * g W) = a * ber G p f + b * ber G p g := by
  unfold ber
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

lemma ber_scale (p a : ℝ) (f : Finset V → ℝ) :
    ber G p (fun W => a * f W) = a * ber G p f := by
  unfold ber
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

end
end BranchingSpread

end Lemmata.SpanningTreeXcLowerBound
