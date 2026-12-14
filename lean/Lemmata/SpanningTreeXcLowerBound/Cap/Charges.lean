module

public import Lemmata.SpanningTreeXcLowerBound.Cap.ExceptionalCover
-- As in `SpanningTreeSymmetricEF.GraphBridge`: supplemental import that permits kernel-checked
-- unfolding of `subtourSlack`/`edgeValue`; the public dependencies are the modules above.
import all Lemmata.SpanningTreeMinSplit.Trees

@[expose] public section
namespace Lemmata.SpanningTreeXcLowerBound.Cap
open Lemmata.SpanningTreeMinSplit Lemmata.SpanningTreeXcLowerBound Finset
open Lemmata.ExtendedFormulations (NonnegativeFactorization nonnegativeRank nonnegativeRank_le le_nonnegativeRank)
open scoped Classical
noncomputable section

variable {n : ℕ}
theorem exception_nonneg {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1/16) (A : Set (Subtour n)) (s : Spine n) (x : Fin n → Bool) :
    0 ≤ exceptionMass p A s x := by
  apply sum_nonneg; intro g _; split_ifs; exacts [le_rfl,captured_nonneg hp h1 ..]

def legalPool (A : Set (Subtour n)) (x : Fin n → Bool) := univ.filter fun u : Triple n => legal A (spine u) x

theorem pool_sum (A : Set (Subtour n)) (x : Fin n → Bool) (f : Triple n → ℝ) :
    (∑ b ∈ onSet x, ∑ u ∈ legalTriples A x b, f u) = ∑ u ∈ legalPool A x, f u := by
  simp_rw [legalTriples,sum_filter]; rw [sum_comm,legalPool,sum_filter]; apply sum_congr rfl; intro u _
  by_cases h : legal A (spine u) x
  · have hb : (spine u).b ∈ onSet x := by simp [onSet,h.1 _ (by simp [tags] : (spine u).b ∈ tags (spine u))]
    simp [h,hb]
  · simp [h]

def admissible (s : Spine n) (x : Fin n → Bool) := ∀ i ∈ tags s, x i = true

def rareTerm (n : ℕ) (u : Triple n) (x : Fin n → Bool) : ℝ :=
  if admissible (spine u) x then (1/2)^(n-3) * (1/(n:ℝ)^7) else 0

def endpointCost (p : ℝ) (n : ℕ) := 2*threshold p n * ((1/2:ℝ)^(n-3)/(2*(2*p)) + 16*(1/2:ℝ)^(n-1)/(2*q p))

theorem exceptional_ground {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1/16) (hn : 1 ≤ n) (A : Set (Subtour n)) (x : Fin n → Bool) :
    (∑ u ∈ legalPool A x, exceptionMass p A (spine u) x) ≤ (∑ u, rareTerm n u x) + endpointCost p n := by
  let f (u : Triple n) := exceptionMass p A (spine u) x
  have F (u) : 0 ≤ f u := exception_nonneg hp h1 ..
  have R (u) : 0 ≤ rareTerm n u x := by unfold rareTerm; split_ifs <;> positivity
  have q₀ := q_bounds hp h1; have T : 0 ≤ threshold p n := by unfold threshold; positivity [Real.log_nonneg (by exact_mod_cast hn : 1 ≤ (n:ℝ))]
  have qpos : 0 ≤ q p := by linarith
  rcases ground_dichotomy hp h1 hn A x with rare | ⟨C,sz,cut⟩
  · calc
      _ ≤ ∑ u ∈ legalPool A x, rareTerm n u x := by
        apply sum_le_sum; intro u hu; have l := (mem_filter.mp hu).2
        simpa [rareTerm,show admissible (spine u) x from l.1] using rare u l
      _ ≤ ∑ u, rareTerm n u x := sum_le_univ_sum_of_nonneg R
      _ ≤ _ := le_add_of_nonneg_right (by unfold endpointCost; positivity)
  · have coverSum : (∑ u ∈ legalPool A x, f u) ≤ ∑ c ∈ C, ((∑ u ∈ legalTriples A x c, f u) + ∑ u ∈ firstPool A x c, f u) := by
      simp_rw [legalTriples,firstPool,sum_filter,← sum_add_distrib]; rw [sum_comm,legalPool,sum_filter]
      apply sum_le_sum; intro u _; by_cases h : legal A (spine u) x
      · simp only [h,ite_true,and_true]
        rcases cut u h with ha | hb | hz
        · apply le_trans _ (single_le_sum (f := fun c => (if (spine u).b = c then f u else 0)+(if (spine u).a = c then f u else 0))
            (fun c _ => by split_ifs <;> positivity [F u]) ha); simp [(spine u).ab.symm]
        · apply le_trans _ (single_le_sum (f := fun c => (if (spine u).b = c then f u else 0)+(if (spine u).a = c then f u else 0))
            (fun c _ => by split_ifs <;> positivity [F u]) hb); simp [(spine u).ab]
        · simp [show f u = 0 from hz]
      · simp [h]
    apply le_trans coverSum; apply le_add_of_nonneg_left (sum_nonneg fun u _ => R u) |>.trans' ?_
    unfold endpointCost; calc
      _ ≤ ∑ _c ∈ C, ((1/2:ℝ)^(n-3)/(2*(2*p))+16*(1/2:ℝ)^(n-1)/(2*q p)) := by
        apply sum_le_sum; intro c _; exact add_le_add (second_charge hp h1 A x c) (first_charge hp h1 A x c)
      _ = _ := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right sz (by positivity)

end
end Lemmata.SpanningTreeXcLowerBound.Cap
