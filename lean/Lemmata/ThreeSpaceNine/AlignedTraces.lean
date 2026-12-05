module

public import Lemmata.ThreeSpaceNine.ChordLimits
public import Lemmata.ThreeSpaceNine.AmbientExclusion

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped ENNReal Topology

/-- An orthogonal frame can put any specified displacement on its polar axis.
At zero displacement every frame works. -/
theorem exists_aligning_frame (z : Space) :
    ∃ U : FrameGroup, (U : Space →L[ℝ] Space) (‖z‖ • (northPole : Space)) = z := by
  by_cases hz : z = 0
  · subst z; exact ⟨1,by simp⟩
  let v : UnitSphere := ⟨‖z‖⁻¹ • z, by simp [norm_smul,hz]⟩
  obtain ⟨U,hU⟩ := exists_rotate northPole v
  refine ⟨U, ?_⟩
  rw [map_smul]
  change ‖z‖ • (rotate U northPole : Space) = z
  rw [hU]
  simp [v,smul_smul,hz]

theorem chartLeft_unit {ε : ℝ} (hε : 0 < ε) (sign : Bool) (U : FrameGroup) (d : ℝ)
    (p : ChordParameters) (hp : RegularHeights ε d p) :
    dist (chartLeft hε sign U d p : Space)
      ((U : Space →L[ℝ] Space) (d • (northPole : Space)) + (chartRight U p : Space)) = 1 := by
  obtain ⟨hs,ht,hr,hcos⟩ := hp
  let s := p.1.1
  let t := p.1.2
  let a := p.2
  have H := chordShift_spec hε hr.le (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) hcos.le a
  change dist ((U : Space →L[ℝ] Space) (latitude (max (-1) (min 1 s)) (a + branchAngle ε sign d p.1)))
    ((U : Space →L[ℝ] Space) (d • (northPole : Space)) +
      (U : Space →L[ℝ] Space) (latitude (max (-1) (min 1 t)) a)) = 1
  rw [← map_add, min_eq_right hs.2.le,max_eq_right hs.1.le,min_eq_right ht.2.le,max_eq_right ht.1.le]
  change dist ((Unitary.linearIsometryEquiv U) _) ((Unitary.linearIsometryEquiv U) _) = 1
  rw [(Unitary.linearIsometryEquiv U).isometry.dist_eq]
  cases sign
  · exact (show dist _ _ = 1 from (by simpa [branchAngle,sub_eq_add_neg] using H.2))
  · exact H.1

theorem chartDisjoint_sections {k : ℕ} (C : ColorClasses k) {y z : Space}
    (P Q : SpherePalette k) (i : Fin k)
    (hP : P.carrier i = sectionClass (C.carrier i) y)
    (hQ : Q.carrier i = sectionClass (C.carrier i) z)
    (U : FrameGroup) (d : ℝ) (halign : (U : Space →L[ℝ] Space) (d • (northPole : Space)) = z-y)
    {ε : ℝ} (hε : 0 < ε) (sign : Bool) :
    ChartDisjoint hε sign U d (P.vector i) (Q.vector i) := by
  filter_upwards [(chartLeft_law hε sign U d).quasiMeasurePreserving.ae (P.vector_ae i),
    (chartRight_law U).quasiMeasurePreserving.ae (Q.vector_ae i)] with p hp hq hreg
  let a := chartLeft hε sign U d p
  let b := chartRight U p
  change (P.vector i) a = _ at hp
  change (Q.vector i) b = _ at hq
  change (P.vector i) a * (Q.vector i) b = 0
  rw [hp,hq]
  change (P.carrier i).indicator (fun _ => (1:ℝ)) a * (Q.carrier i).indicator (fun _ => (1:ℝ)) b = 0
  by_cases ha : a ∈ P.carrier i
  · have hb : b ∉ Q.carrier i := by
      intro hb
      rw [hP] at ha
      rw [hQ] at hb
      apply C.independent i _ ha _ hb
      have hh := chartLeft_unit hε sign U d p hreg
      rw [halign] at hh
      have he : z + (b : Space) = y + ((z-y) + (b : Space)) := by abel
      rwa [he,dist_add_left]
    simp [hb]
  · simp [ha]

/-- Two translated-sphere traces, obtained from independent center
sequences, are compatible on the regular chord charts of one frame. -/
theorem IsTraceAt.exists_disjoint_frame {k : ℕ} {C : ColorClasses k} {x : Space}
    {T S : SphereTrace k} (hT : IsTraceAt C x T) (hS : IsTraceAt C x S) :
    ∃ V : FrameGroup, ∀ (i : Fin k) (ε : ℝ) (hε : 0 < ε) (sign : Bool),
      ChartDisjoint hε sign V 0 (T.mass i) (S.mass i) := by
  obtain ⟨y,P,hy,hP,hw⟩ := hT
  obtain ⟨z,Q,hz,hQ,hv⟩ := hS
  have innerLimit (m : ℕ) : ∃ U : FrameGroup, ∀ (i : Fin k) (ε : ℝ) (hε : 0 < ε) (sign : Bool),
      ChartDisjoint hε sign U ‖z m - x‖ (T.mass i) ((Q m).vector i) := by
    choose V hV using fun n => exists_aligning_frame (z m-y n)
    obtain ⟨U,_,φ,hφ,hU⟩ := isCompact_univ.tendsto_subseq (fun n => Set.mem_univ (V n))
    refine ⟨U, fun i ε hε sign => ?_⟩
    apply ChartDisjoint.limit_left hε sign (f := fun n => (P (φ n)).vector i)
      (fun v => (hw i v).comp hφ.tendsto_atTop)
      (fun n => (P (φ n)).vector_norm i) (fun n => (P (φ n)).vector_range i) (T.range i) hU
      (((tendsto_const_nhds (x := z m)).sub hy).norm.comp hφ.tendsto_atTop)
    exact fun n => chartDisjoint_sections C (P (φ n)) (Q m) i (hP _ i) (hQ _ i) _ _ (hV _) hε sign
  choose U hu using innerLimit
  obtain ⟨V,_,φ,hφ,hV⟩ := isCompact_univ.tendsto_subseq (fun n => Set.mem_univ (U n))
  refine ⟨V, fun i ε hε sign => ?_⟩
  have hd : Tendsto (fun n => ‖z n - x‖) atTop (𝓝 0) := by simpa using hz.sub_const x |>.norm
  exact ChartDisjoint.limit_right hε sign (g := fun n => (Q (φ n)).vector i)
    (fun v => (hv i v).comp hφ.tendsto_atTop) (fun n => (Q (φ n)).vector_norm i)
    (fun n => (Q (φ n)).vector_range i) (S.range i) hV (hd.comp hφ.tendsto_atTop) (fun n => hu _ i ε hε sign)

end Lemmata.ThreeSpaceNine
