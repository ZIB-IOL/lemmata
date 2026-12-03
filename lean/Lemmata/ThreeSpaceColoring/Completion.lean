module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.Topology.Order.MonotoneContinuity

/-! # Completion of a finite palette with prescribed labels -/

public section

namespace Lemmata.ThreeSpaceColoring

open Set MeasureTheory

private theorem closed_forall {Y : Type*} {I : Sort*} [TopologicalSpace Y] {P : I → Y → Prop}
    (h : ∀ i, IsClosed {y | P i y}) : IsClosed {y | ∀ i, P i y} := by
  simpa only [ofPred_forall] using isClosed_iInter h

/-- Finite satisfiability of the edge and prescription constraints suffices even
when infinitely many vertices have prescribed colors. -/
theorem complete_prescribed_coloring {X : Type*} {k : ℕ} (edge : X → X → Prop)
    (fixed : Set X) (label : X → Fin k)
    (localColor : ∀ s : Finset X, ∃ c : X → Fin k,
      (∀ x ∈ s, x ∈ fixed → c x = label x) ∧
      (∀ x ∈ s, ∀ y ∈ s, edge x y → c x ≠ c y)) :
    ∃ c : X → Fin k, (∀ x ∈ fixed, c x = label x) ∧
      ∀ x y, edge x y → c x ≠ c y := by
  classical
  let allowed (s : Finset X) : Set (X → Fin k) :=
    {c | (∀ x ∈ s, x ∈ fixed → c x = label x) ∧
      ∀ x ∈ s, ∀ y ∈ s, edge x y → c x ≠ c y}
  have closed (s : Finset X) : IsClosed (allowed s) := by
    apply IsClosed.inter
    · apply closed_forall
      intro x
      by_cases hx : x ∈ s ∧ x ∈ fixed
      · simpa [hx.1, hx.2] using
          (isClosed_eq (continuous_apply x) (continuous_const (y := label x)))
      · simp only [← and_imp, hx, false_implies, ofPred_true, isClosed_univ]
    · apply closed_forall
      intro x
      by_cases hx : x ∈ s
      · simp only [hx, true_implies]
        apply closed_forall
        intro y
        by_cases hy : y ∈ s ∧ edge x y
        · simp only [hy.1, hy.2, true_implies]
          change IsClosed ((fun c : X → Fin k => (c x, c y)) ⁻¹'
            {p : Fin k × Fin k | p.1 ≠ p.2})
          exact (isClosed_discrete {p : Fin k × Fin k | p.1 ≠ p.2}).preimage
            ((continuous_apply x).prodMk (continuous_apply y))
        · by_cases hys : y ∈ s
          · simp [hys, show ¬ edge x y from fun e => hy ⟨hys, e⟩]
          · simp [hys]
      · simp [hx]
  have mono {s t : Finset X} (h : s ⊆ t) : allowed t ⊆ allowed s :=
    fun _ hc => ⟨fun x hx => hc.1 x (h hx), fun x hx y hy => hc.2 x (h hx) y (h hy)⟩
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    allowed (fun s t => ⟨s ∪ t, mono Finset.subset_union_left, mono Finset.subset_union_right⟩)
    localColor (fun s => (closed s).isCompact) closed
  have hall (s : Finset X) := mem_iInter.mp hc s
  exact ⟨c, fun x hx => (hall {x}).1 x (by simp) hx,
    fun x y h => (hall {x, y}).2 x (by simp) y (by simp) h⟩

/-- Prescribing labels on a conull set preserves completed measurability of
all color classes, including labels assigned on the exceptional set. -/
theorem nullMeasurable_classes_of_agreement {X C : Type*} [MeasurableSpace X]
    {μ : Measure X} {c d : X → C} (h : ∀ᵐ x ∂μ, c x = d x)
    (hd : ∀ i, NullMeasurableSet {x | d x = i} μ) :
    ∀ i, NullMeasurableSet {x | c x = i} μ := by
  intro i
  apply (hd i).congr
  filter_upwards [h] with x hx
  simp [hx]

end Lemmata.ThreeSpaceColoring
