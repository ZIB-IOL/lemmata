module

public import Lemmata.SpanningTreeXcLowerBound.Cap.GroundLaw

@[expose] public section
namespace Lemmata.SpanningTreeXcLowerBound.Cap
open scoped Classical
noncomputable section

/-- Cylinder calculation for the d ≥ 2 case of the regular estimate: D and E
here consist only of the remaining *ordinary* forced/forbidden labels. -/
theorem forced_mass {V : Type*} [Fintype V] {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1/16)
    (x : V → Bool) (D E : Finset V) (hd : ∀ i ∈ D, x i = true) (he : ∀ i ∈ E, x i = true)
    (hne : Disjoint D E) :
    (∑ z : V → Fin 5, if ∀ i, obsX (z i) = x i ∧ (i ∈ D → marked (z i) = true) ∧
          (i ∈ E → marked (z i) = false) then ∏ i, weight p (z i) else 0) =
      (1/2 : ℝ)^Fintype.card V * (2*p)^D.card * (1-2*p)^E.card := by
  classical
  let P (i : V) (l : Fin 5) := obsX l = x i ∧ (i ∈ D → marked l = true) ∧ (i ∈ E → marked l = false)
  have localLaw (i : V) : (∑ l, if P i l then weight p l else 0) =
      (1/2 : ℝ) * (if i ∈ D then 2*p else 1) * (if i ∈ E then 1-2*p else 1) := by
    by_cases hD : i ∈ D
    · have hE := Finset.disjoint_left.mp hne hD
      simpa [P,hD,hE,hd i hD,Prod.mk.injEq,bern] using xmark_atom hp h1 (true,true)
    · by_cases hE : i ∈ E
      · simpa [P,hD,hE,he i hE,Prod.mk.injEq,bern] using xmark_atom hp h1 (true,false)
      · simpa [P,hD,hE] using x_atom hp h1 (x i)
  calc
    _ = ∏ i, ∑ l, if P i l then weight p l else 0 := by
      convert cylinder (fun _ => weight p) P using 1
      · apply Finset.sum_congr rfl; intro z _; split_ifs <;> simp_all [P]
      · apply Finset.prod_congr rfl; intro i _; apply Finset.sum_congr rfl; intro l _; split_ifs <;> rfl
    _ = _ := by
      simp_rw [localLaw]; simp only [Finset.prod_mul_distrib, Fintype.prod_ite_mem, Finset.prod_const, Finset.card_univ, mul_pow]

end
end Lemmata.SpanningTreeXcLowerBound.Cap
