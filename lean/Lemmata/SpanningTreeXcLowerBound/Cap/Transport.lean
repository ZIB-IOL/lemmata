module

public import Lemmata.SpanningTreeXcLowerBound.Cap.MaskMap

@[expose] public section
namespace Lemmata.SpanningTreeXcLowerBound.Cap
open scoped Classical
noncomputable section

private theorem pushCoords {V S O : Type*} [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O] [Fintype S]
    (W : V → S → ℝ) (obs : V → S → O) (f : (V → O) → ℝ) :
    (∑ z : V → S, (∏ i, W i (z i)) * f (fun i => obs i (z i))) =
      ∑ o : V → O, (∏ i, ∑ l, if obs i l = o i then W i l else 0) * f o := by
  apply pushExpectation (fun (z : V → S) i => obs i (z i)) (fun z => ∏ i, W i (z i)) _ _ f
  intro o
  calc
    _ = ∑ z : V → S, if ∀ i, obs i (z i) = o i then ∏ i, W i (z i) else 0 := by
      apply Finset.sum_congr rfl; intro z _; simp only [funext_iff]
    _ = _ := by
      convert cylinder W (fun i l => obs i l = o i) using 1
      · apply Finset.sum_congr (Finset.ext fun i => by simp); intro z _; split_ifs <;> rfl
      · apply Finset.prod_congr rfl; intro i _; apply Finset.sum_congr rfl; intro l _; split_ifs <;> rfl

/-- Transport product measures when one-coordinate observable fibers agree up to constants. -/
theorem coordinate_transport {V L B O : Type*} [Fintype V] [DecidableEq V] [Fintype L] [Fintype B] [Fintype O] [DecidableEq O]
    (w : V → L → ℝ) (v : V → B → ℝ) (k : V → ℝ) (left : V → L → O) (right : V → B → O)
    (law : ∀ i o, (∑ l, if left i l = o then w i l else 0) = k i * ∑ b, if right i b = o then v i b else 0)
    (f : (V → O) → ℝ) :
    (∑ z : V → L, (∏ i, w i (z i)) * f (fun i => left i (z i))) =
      (∏ i, k i) * ∑ z : V → B, (∏ i, v i (z i)) * f (fun i => right i (z i)) := by
  rw [pushCoords w left f,pushCoords v right f,Finset.mul_sum]; apply Finset.sum_congr rfl; intro o _
  simp only [law,Finset.prod_mul_distrib,mul_assoc]

end
end Lemmata.SpanningTreeXcLowerBound.Cap
