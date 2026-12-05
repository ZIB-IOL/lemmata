module

public import Lemmata.ThreeSpaceNine.SquareStripGeometry

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Metric Filter Set MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ENNReal RealInnerProductSpace Topology

/-- The two pairs of opposite vertices and their oriented patterns in edge order. -/
def squareDiagonal (second : Bool) : Finset (Fin 5) := if second then {1,3} else {0,2}

def diagonalState (second : Bool) : Fin 3 := if second then 1 else 0

def splitPattern (second reverse : Bool) (j : Fin 4) : Bool :=
  xor reverse (if second then decide (j = 2 ∨ j = 3) else decide (j = 1 ∨ j = 2))

def splitRegion (azimuth : Fin 4 → AngularCircle) (second reverse : Bool) : Set AngularCircle :=
  {t | ∀ j, signSide (azimuth j) t (splitPattern second reverse j)}

private theorem classify_pattern : ∀ (d : Bool) (s : Fin 4 → Bool),
    (∀ a : Bool, ∃ i ∈ squareDiagonal d, ∀ j, s j = a → i ∉ squareEdge j) →
      ∃ r : Bool, ∀ j, s j = splitPattern d r j := by decide +kernel

theorem SquareTraces.diagonal_iff {C V} (D : SquareTraces C V) (d : Bool) :
    ∀ᵐ t ∂angleLaw, D.state t = diagonalState d ↔ angularPalette D.trace t = squareDiagonal d := by
  cases d
  · exact D.states.mono fun _ h => h.1
  · exact D.states.mono fun _ h => h.2.1

theorem ae_cos_sub_ne_zero (a : AngularCircle) : ∀ᵐ (t : AngularCircle) ∂angleLaw, Angle.cos (t-a) ≠ 0 := by
  have H := quasiMeasurePreserving_cos_angle.ae (ae_ne (μ := (volume : Measure ℝ)) 0)
  simpa only [sub_eq_add_neg] using (measurePreserving_add_right angleLaw (-a)).quasiMeasurePreserving.ae H

theorem SquareStrips.side_options {C V} (L : SquareStrips C V) (D : SquareTraces C V) :
    ∀ᵐ t ∂angleLaw, ∀ s : Bool, ∃ i ∈ angularPalette D.trace t,
      ∀ j, signSide (L.azimuth j) t s → i ∉ squareEdge j := by
  have hz (s j i) : ∀ᵐ t ∂angleLaw, signSide (L.azimuth j) t s →
        i ∈ squareEdge j → (D.trace (.inr s)).mass i t = 0 := by
    by_cases hi : i ∈ squareEdge j
    · have h := (D.side s).zero_of_strip i (measurable_signSide _ s) (fun t ht =>
        (L.excludes j s t ht).mono fun u hu h => hu h i hi)
      exact h.mono fun t ht he _ => ht he
    · exact .of_forall fun _ _ he => (hi he).elim
  have hpos (s : Bool) := (D.trace (.inr s)).positive_outside (s := ∅) (by simp)
  filter_upwards [ae_all_iff.mpr (fun s => ae_all_iff.mpr fun j => ae_all_iff.mpr (hz s j)),
    ae_all_iff.mpr hpos] with t ht he s
  obtain ⟨i,_,hi⟩ := he s
  exact ⟨i,(mem_angularPalette ..).mpr ⟨.inr s,hi⟩,fun j hj he => hi.ne' (ht s j i hj he)⟩

/-- Almost every occurrence of either diagonal lies in one of two opposite
oriented regions. Both signs are forced by the two fixed-axis traces. -/
theorem SquareStrips.diagonal_regions {C V} (L : SquareStrips C V) (D : SquareTraces C V) (d : Bool) :
    ∀ᵐ t ∂angleLaw, D.state t = diagonalState d → ∃ r, t ∈ splitRegion L.azimuth d r := by
  classical
  filter_upwards [L.side_options D,D.diagonal_iff d,ae_all_iff.mpr (fun j => ae_cos_sub_ne_zero (L.azimuth j))] with t ho hd hn hstate
  let s (j : Fin 4) := decide (Angle.cos (t-L.azimuth j) < 0)
  have he (j) : signSide (L.azimuth j) t (s j) := by
    by_cases h : Angle.cos (t-L.azimuth j) < 0
    · simp [signSide,s,h]
    · simpa [signSide,s,h] using lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (hn j))
  obtain ⟨r,hr⟩ := classify_pattern d s (fun a => by
    obtain ⟨i,hi,hj⟩ := ho a
    refine ⟨i,hd.mp hstate ▸ hi,fun j h => hj j (h ▸ he j)⟩)
  exact ⟨r,fun j => hr j ▸ he j⟩

end Lemmata.ThreeSpaceNine
