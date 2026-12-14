module

public import Lemmata.SpanningTreeXcLowerBound.Cap.GroundLaw

@[expose] public section
/-! Exact pushforward from three independent bits (mark, first mask, second mask)
to the five-state alphabet. Ignoring the two unobserved mask bits at a marked
vertex really sums their probabilities, rather than conditioning them to be zero. -/
namespace Lemmata.SpanningTreeXcLowerBound.Cap
open scoped Classical
noncomputable section

abbrev Bits := Bool × Bool × Bool
def classify (c : Bits) : Fin 5 :=
  if c.1 then 0 else if c.2.1 then (if c.2.2 then 1 else 2) else (if c.2.2 then 3 else 4)

def bitsWeight (p : ℝ) (c : Bits) := bern p c.1 * bern (theta p) c.2.1 * bern (theta p) c.2.2

theorem classify_one (p : ℝ) (l : Fin 5) :
    (∑ c : Bits, if classify c = l then bitsWeight p c else 0) = weight p l := by
  fin_cases l <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool, classify, bitsWeight, bern, weight, mixed] <;> ring

theorem classify_fiber {ι : Type*} [Fintype ι] (p : ℝ) (z : ι → Fin 5) :
    (∑ c : ι → Bits, if classify ∘ c = z then ∏ i, bitsWeight p (c i) else 0) = ∏ i, weight p (z i) :=
  fiber _ _ _ (classify_one p) z

/-- Allows arbitrary nonlocal downstream capture and link tests. -/
theorem pushExpectation {D O : Type*} [Fintype D] [Fintype O] [DecidableEq O]
    (obs : D → O) (w : D → ℝ) (v : O → ℝ)
    (law : ∀ o, (∑ d, if obs d = o then w d else 0) = v o) (f : O → ℝ) :
    (∑ d, w d * f (obs d)) = ∑ o, v o * f o := by
  classical
  simp_rw [← law, Finset.sum_mul]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro d _; simp [ite_mul]

theorem classify_observable {ι : Type*} [Fintype ι] (p : ℝ) (f : (ι → Fin 5) → ℝ) :
    (∑ c : ι → Bits, (∏ i, bitsWeight p (c i)) * f (classify ∘ c)) =
      ∑ z : ι → Fin 5, (∏ i, weight p (z i)) * f z := by
  classical
  apply pushExpectation (fun c => classify ∘ c) _ _ _ f
  intro z; convert classify_fiber p z using 1

end
end Lemmata.SpanningTreeXcLowerBound.Cap
