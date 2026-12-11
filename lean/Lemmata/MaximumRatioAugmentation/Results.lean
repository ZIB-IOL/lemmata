module

public import Lemmata.MaximumRatioAugmentation.Printed
public import Lemmata.MaximumRatioAugmentation.WeakUpper

@[expose] public section

namespace Lemmata.MaximumRatioAugmentation

/-- The upper theorem's real oracle and the lower theorem's integer oracle use
exactly the same maximizing ties on an integral objective. -/
lemma real_step_int_iff {n} {S : Finset (Vertex n)} {d : Fin n → ℤ} {x y : Vertex n} :
    RealStep S (fun j => (d j:ℝ)) x y ↔ RatioMax S d x y := by
  refine ⟨?_,Approx.int_real⟩; rintro ⟨mem,hp,hb⟩
  refine ⟨mem,sub_pos.mpr (by simpa using hp),?_⟩
  intro z hz; have h := hb z hz; simp only [value_int] at h; unfold gain; exact_mod_cast h

/-- Same-start lower bound against all real-arithmetic maximizing choices, in
exactly the `RealStep` used by `upper_all_ties`. There is a complete, uniquely
maximizing witness run, not just a universal conditional on an empty set of runs. -/
theorem lower_all_ties_real (n : ℕ) (hn:1≤n) :
    ∃ (S : Finset (Vertex n)) (d : Fin n → ℤ) (x : ℕ → Vertex n) (T : ℕ),
      ForcedRatioRun S d x T ∧ ∀ (y : ℕ → Vertex n) (N : ℕ), y 0=x 0 →
        (∀ i<N, RealStep S (fun j => (d j:ℝ)) (y i) (y (i+1))) →
        (∀ z∈S, value (fun j => (d j:ℝ)) z ≤ value (fun j => (d j:ℝ)) (y N)) → (n:ℝ)*Real.sqrt n/86≤N := by
  obtain ⟨S,d,x,T,forced,lower⟩ := Arithmetic.lower_all_ties n hn
  refine ⟨S,d,x,T,forced,?_⟩; intro y N start steps stop
  apply lower y N start; refine ⟨start ▸ forced.1 0 (Nat.zero_le _),fun i hi => real_step_int_iff.mp (steps i hi),?_⟩
  simpa using stop

end Lemmata.MaximumRatioAugmentation
