module

public import Lemmata.ThreeSpaceNine.AngularTraceSpace
public import Lemmata.ThreeSpaceNine.FrameSelection
public import Lemmata.ThreeSpaceNine.PersistentPairs

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter TopologicalSpace
open scoped ENNReal RealInnerProductSpace Topology

theorem PersistentPairAt.avoiding_circles {k : ℕ} {C : SpherePalette k} {i j : Fin k} (V : FrameGroup)
    (hp : PersistentPairAt (C.carrier i) (C.carrier j) (rotate V northPole)) :
    ∃ U : ℕ → FrameGroup, Tendsto U atTop (𝓝 V) ∧
      (∀ n, AdmissibleCircle C (U n) (1/2)) ∧ (∀ n, circleFraction (C.carrier i) (U n) = 0) ∧
      Tendsto (fun n => circleFraction (C.carrier j) (U n)) atTop (𝓝 0) := by
  let d (n : ℕ) := 1/((n:ℝ)+1)
  have hd (n) : 0 < d n := by dsimp [d]; positivity
  let mass (l : Fin k) := latitudeOperator (1/2) (C.vector l)
  have hrep : ∀ᵐ U ∂frameLaw, ∀ l, mass l (rotate U northPole) = circleFraction (C.carrier l) U :=
    ae_all_iff.mpr fun l => neighborMass_rep (C.measurable l)
  let P (n : ℕ) (u : UnitSphere) := mass i u = 0 ∧ mass j u < d n
  have hsel (n : ℕ) (G : FrameGroup → Prop) (hG : ∀ᵐ U ∂frameLaw, G U) :
      ∃ U, dist (rotate U northPole) (rotate V northPole) < d n ∧ G U ∧ P n (rotate U northPole) := by
    obtain ⟨U,hu,⟨hU,hrep⟩,hi,hj⟩ := hp.exists_avoiding_frame (hd n) (hd n) (hG.and hrep)
    exact ⟨U,hu,hU,(hrep i).trans hi,(hrep j).trans_lt hj⟩
  obtain ⟨U,hU,hg,φ,hφ,hP⟩ := select_frames_at_pole V P hsel ((ae_admissibleCircle C (1/2)).and hrep)
  refine ⟨U,hU,fun n => (hg n).1,fun n => ((hg n).2 i).symm.trans (hP n).1,?_⟩
  exact squeeze_zero (fun _ => measureReal_nonneg)
    (fun n => (((hg n).2 j).symm.trans_lt (hP n).2).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)

end Lemmata.ThreeSpaceNine
