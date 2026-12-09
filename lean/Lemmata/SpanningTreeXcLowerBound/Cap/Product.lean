module

public import Mathlib

@[expose] public section
/-! Atom and fiber calculations for finite independent label experiments. -/
namespace Lemmata.SpanningTreeXcLowerBound.Cap
open scoped BigOperators Classical
noncomputable section

variable {ι L : Type*} [Fintype ι] [Fintype L]

/-- Independent labels; the allowed event is specified separately at each coordinate. -/
theorem cylinder (w : ι → L → ℝ) (P : ι → L → Prop) :
    (∑ z : ι → L, if ∀ i, P i (z i) then ∏ i, w i (z i) else 0) =
      ∏ i, ∑ l, if P i l then w i l else 0 := by
  classical
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro z _
  split_ifs with h
  · simp [h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

/-- A local observation law lifts to equality of actual fibers, not just expectations. -/
theorem fiber {O : Type*} [DecidableEq O] (w : L → ℝ) (obs : L → O) (f : O → ℝ)
    (law : ∀ o, (∑ l, if obs l = o then w l else 0) = f o) (o : ι → O) :
    (∑ z : ι → L, if obs ∘ z = o then ∏ i, w (z i) else 0) = ∏ i, f (o i) := by
  classical
  conv_rhs => enter [2,i]; rw [← law (o i)]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro z _
  split_ifs with h
  · have eq : ∀ i, obs (z i) = o i := congrFun h
    simp [eq]
  · have bad : ¬ ∀ i, obs (z i) = o i := fun e => h (funext e)
    obtain ⟨i,hi⟩ := not_forall.mp bad
    symm; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

end
end Lemmata.SpanningTreeXcLowerBound.Cap
