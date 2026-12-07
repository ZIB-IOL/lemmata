module

public import Lemmata.ThreeSpaceColoring.Main
public import Mathlib.Topology.MetricSpace.Thickening

/-! # Finite witnesses, color closures and the volume gap in open shells -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Shell
open Lemmata.ThreeSpaceColoring Set Metric MeasureTheory
open scoped ENNReal Classical

/-- An open epsilon-neighborhood of a set. Using distance to a compact sphere
also handles spheres with arbitrary center and radius. -/
def shell (S : Set Space) (ε : ℝ) : Set Space := thickening ε S

/-- A finite unit-distance obstruction among the elements of a domain. -/
def Witness (k : ℕ) {D : Set Space} (V : Finset D) : Prop :=
  ∀ c : D → Fin k, ∃ x ∈ V, ∃ y ∈ V, dist x y = 1 ∧ c x = c y

/-- Noncolorability on the whole domain is equivalent to a finite obstruction
with the same number of forbidden colors. -/
theorem finite_witness_iff {k : ℕ} [NeZero k] (D : Set Space) :
    (¬ ∃ c : D → Fin k, Proper c) ↔ ∃ V : Finset D, Witness k V := by
  constructor
  · intro hn
    by_contra! h
    apply hn
    have H := complete_prescribed_coloring (X := D) (k := k) (fun x y => dist x y = 1)
      ∅ (fun _ => 0) (fun s => by
        have hs := h s
        unfold Witness at hs
        push Not at hs
        obtain ⟨c,hc⟩ := hs
        exact ⟨c, by simp, hc⟩)
    obtain ⟨c,_,hc⟩ := H
    exact ⟨c,hc⟩
  · rintro ⟨V,hV⟩ ⟨c,hc⟩
    obtain ⟨x,_,y,_,hd,he⟩ := hV c
    exact hc x y hd he

/-- In a compact neighborhood obstruction, the closures of any given k labels
cannot be the only color closures meeting the compact set. -/
theorem extra_closure {S : Set Space} (hS : IsCompact S) {k n : ℕ} [NeZero k]
    (hshell : ∀ ε > 0, ¬ ∃ d : shell S ε → Fin k, Proper d)
    (c : Space → Fin n) (hc : Proper c) (p : Finset (Fin n)) (hp : p.card = k) :
    ∃ i ∉ p, (S ∩ closure {x | c x = i}).Nonempty := by
  by_contra! hn
  let U := (⋃ i ∈ (↑(Finset.univ \ p) : Set (Fin n)), closure {x | c x = i})ᶜ
  have hU : IsOpen U := by
    exact ((Finset.univ \ p).finite_toSet.isClosed_biUnion (fun _ _ => isClosed_closure)).isOpen_compl
  have hSU : S ⊆ U := by
    intro x hx hh
    obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp hh
    exact (Set.nonempty_iff_ne_empty.mp (show (S ∩ closure {z | c z = i}).Nonempty from ⟨x,hx,hy⟩)) (hn i (Finset.mem_sdiff.mp hi).2)
  obtain ⟨ε,hε,hsub⟩ := hS.exists_thickening_subset_open hU hSU
  have memp (x : shell S ε) : c x.val ∈ p := by
    by_contra h
    apply hsub x.property
    exact mem_iUnion₂.mpr ⟨c x.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩,
      subset_closure (show x.val ∈ {y | c y = c x.val} from rfl)⟩
  let e : p ≃ Fin k := Fintype.equivOfCardEq (by simpa using hp)
  apply hshell ε hε
  refine ⟨fun x => e ⟨c x.val,memp x⟩, fun x y hxy he => hc _ _ hxy ?_⟩
  exact congrArg Subtype.val (e.injective he)

/-- A finite obstruction that stays in D under every translation in B gives a
quantitative lower bound for the part missed by k measurable independent sets. -/
theorem witness_volume_gap {k : ℕ} [NeZero k] {D B E : Set Space} (V : Finset E)
    (hV : Witness k V) (inside : ∀ x ∈ V, ∀ b ∈ B, b + (x : Space) ∈ D)
    (hD : MeasurableSet D) (hvol : volume D ≠ ⊤)
    (A : Fin k → Set Space) (hA : ∀ i, MeasurableSet (A i))
    (hind : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1) :
    volume.real B ≤ V.card * volume.real (D \ ⋃ i, A i) := by
  classical
  let M := D \ ⋃ i, A i
  have hm : MeasurableSet M := hD.diff (MeasurableSet.iUnion hA)
  have hfin : volume M ≠ ⊤ := measure_ne_top_of_subset sdiff_subset hvol
  let T (x : E) := (fun b : Space => b + (x : Space)) ⁻¹' M
  have mass (x : E) : volume (T x) = volume M :=
    (measurePreserving_add_right volume (x : Space)).measure_preimage hm.nullMeasurableSet
  have cover : B ⊆ ⋃ x ∈ V, T x := by
    intro b hb
    by_contra h
    have all (x : E) (hx : x ∈ V) : ∃ i, b + (x : Space) ∈ A i := by
      by_contra! ha
      apply h
      exact mem_iUnion₂.mpr ⟨x,hx,inside x hx b hb,fun hh => (mem_iUnion.mp hh).elim (fun i hi => ha i hi)⟩
    let color (x : E) : Fin k := if hx : x ∈ V then (all x hx).choose else 0
    have mem (x : E) (hx : x ∈ V) : b + (x : Space) ∈ A (color x) := by
      simpa [color,hx] using (all x hx).choose_spec
    obtain ⟨x,hx,y,hy,hd,he⟩ := hV color
    exact hind (color x) _ (mem x hx) _ (he ▸ mem y hy) (by rw [dist_add_left]; exact hd)
  have H := (measure_mono cover).trans (measure_biUnion_finset_le (μ := (volume : Measure Space)) V T)
  simp_rw [mass] at H
  simp only [Finset.sum_const] at H
  have H' := ENNReal.toReal_mono (by rw [nsmul_eq_mul]; exact ENNReal.mul_ne_top (by simp) hfin : V.card • volume M ≠ ⊤) H
  simpa [measureReal_def, ENNReal.toReal_nsmul] using H'

end Lemmata.ThreeSpaceColorBounds.Shell
