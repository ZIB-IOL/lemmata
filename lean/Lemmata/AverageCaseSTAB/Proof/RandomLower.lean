module

public import Lemmata.AverageCaseSTAB.Proof.AverageDegree
public import Lemmata.AverageCaseSTAB.Proof.Extras
public import Lemmata.AverageCaseSTAB.Proof.InducedCopies
public import Lemmata.AverageCaseSTAB.Proof.TrivialBound

@[expose] public section

/-!
# The lower bound for the random graph, for a given gadget

The combination of the three lemmas: the gadget of `K_t` has `t + (ℓ + 1) t (t - 1)` vertices
and all its induced subgraphs have average degree at most `2 + 1 / (ℓ + 1)`, so it is an induced
subgraph of the random graph with probability at least `1 - g² e ^ g / 2`, and then the
formulation complexity of the stable set problem is at least `(3/2) ^ t - 2`.
-/

namespace Lemmata.AverageCaseSTAB

open Finset Lemmata.ExtendedFormulations

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- A graph whose formulation complexity is below the ceiling of a real number violates a lower
bound by this number. -/
theorem not_forall_of_lt_ceil {G : SimpleGraph V} {b : ℝ}
    (h : fcIndependentSet G 1 < (⌈b⌉₊ : ℕ∞))
    (hb : ∀ k : ℕ, (k : ℝ) < b → (k : ℕ∞) < fcIndependentSet G 1) : False := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt h)
  rw [← hm] at h
  have hmb : (m : ℝ) < b := Nat.lt_ceil.mp (by exact_mod_cast h)
  have h1 := hb m hmb
  rw [← hm] at h1
  exact lt_irrefl _ h1

namespace Proof

/-- **The lower bound for the random graph, for a given gadget.** For an even `ℓ`, the
probability that the formulation complexity of the stable set problem of the binomial random
graph is below `(3/2) ^ t - 2` is at most `g² e ^ g / 2`, where `g` is the ratio of the second
moment lemma for the number of vertices and the average degree of the gadget of `K_t`. -/
theorem gadget_random (t ℓ : ℕ) (p : unitInterval) (hℓ : Even ℓ) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (hn : 0 < Fintype.card V) :
    (SimpleGraph.binomialRandom V p).real
        {G | fcIndependentSet G 1 < (⌈(3 / 2 : ℝ) ^ t - 2⌉₊ : ℕ∞)} ≤
      existenceRatio (Fintype.card V) (t + (ℓ + 1) * (t * (t - 1)))
          (2 + 1 / ((ℓ : ℝ) + 1)) p ^ 2 *
        Real.exp (existenceRatio (Fintype.card V) (t + (ℓ + 1) * (t * (t - 1)))
          (2 + 1 / ((ℓ : ℝ) + 1)) p) / 2 := by
  have h := Proof.second_moment (V := V) (gadget t ℓ) (2 + 1 / ((ℓ : ℝ) + 1)) p
    (Proof.gadget_avgDegree t ℓ) hp0 hp1 hn
  rw [Proof.gadget_card] at h
  refine le_trans (MeasureTheory.measureReal_mono (fun G hG => ?_)) h
  rw [Set.mem_ofPred_eq] at hG ⊢
  by_contra hne
  rw [not_isEmpty_iff] at hne
  exact not_forall_of_lt_ceil hG (Proof.gadget_lower_bound G t ℓ hℓ hne)

end Proof

end Lemmata.AverageCaseSTAB
