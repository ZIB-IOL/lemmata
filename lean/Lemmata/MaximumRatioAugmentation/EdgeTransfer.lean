module

public import Lemmata.MaximumRatioAugmentation.Upper

@[expose] public section

namespace Lemmata.MaximumRatioAugmentation
/-- External geometric input, NOT proved here: whenever a positive move is
possible, a globally maximum-ratio destination belongs to the neighbor set.
For polytope edges this is the cited edge-attainment result. -/
def EdgeAttains {n} (S : Finset (Vertex n)) (c : Fin n → ℝ) (N : Vertex n → Finset (Vertex n)) :=
  ∀ x∈S, (∃ y∈S, value c x<value c y) → ∃ w∈N x, RealStep S c x w

private lemma edge_to_global {n} {S : Finset (Vertex n)} {c : Fin n → ℝ} {N : Vertex n → Finset (Vertex n)}
    (sub : ∀ x∈S, N x⊆S) (att : EdgeAttains S c N) {x y} (hx:x∈S) (hs : RealStep (N x) c x y) : RealStep S c x y := by
  have hy := sub x hx hs.1
  obtain ⟨w,hn,hw⟩ := att x hx ⟨y,hy,hs.2.1⟩
  have hd : (0:ℝ)<hamming x w := by exact_mod_cast hamming_pos (fun e => hw.2.1.ne (congrArg (value c) e))
  have h := hs.2.2 w hn
  refine ⟨hy,hs.2.1,?_⟩; intro z hz
  have p := mul_le_mul_of_nonneg_right (hw.2.2 z hz) (show 0≤(hamming x y:ℝ) by positivity)
  have q := mul_le_mul_of_nonneg_right h (show 0≤(hamming x z:ℝ) by positivity)
  apply le_of_mul_le_mul_right (a:=(hamming x w:ℝ)) _ hd
  nlinarith only [p,q]

/-- Conditional reduction, NOT a formal simplex implementation. The published
pivot/edge identification supplies `steps` for nondegenerate True Steepest-Edge
pivots; the published 0/1 edge-attainment lemma supplies `att`. -/
theorem edge_walk_upper_of_attainment {n T} (hn:2≤n) (S : Finset (Vertex n)) (c : Fin n → ℝ) (N : Vertex n → Finset (Vertex n))
    (sub : ∀ x∈S, N x⊆S) (att : EdgeAttains S c N) (x : ℕ → Vertex n) (start:x 0∈S)
    (steps : ∀ i<T, RealStep (N (x i)) c (x i) (x (i+1))) : (T:ℝ)≤3*(n:ℝ)^2*Real.log n/2 := by
  have mem (i) (hi:i≤T) : x i∈S := by
    induction i with
    | zero => exact start
    | succ i ih => exact sub _ (ih (by omega)) (steps i (by omega)).1
  exact upper_all_ties hn S c x T start (fun i hi => edge_to_global sub att (mem i hi.le) (steps i hi))
end Lemmata.MaximumRatioAugmentation
