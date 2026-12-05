module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Topology.Homotopy.Contractible

/-!
Adapted from OpenAI's Lean formalization of plane coloring, revision
3344da59991ed94f9ba711217b29c1d760badfa6, under the Apache License 2.0.
The disk-cone extension from DiskExtension.lean is used for boundaries of
spherical caps in stereographic coordinates.
-/

@[expose] public section

namespace Lemmata.ThreeSpaceNine
noncomputable section

open scoped Classical
open Set Topology ContinuousMap
universe u

lemma cone_dist (c : ℂ) {r : ℝ} (z : Metric.sphere c r) (t : unitInterval) :
    dist ((1-t.val) • (z.val-c)+c) c=(1-t.val)*r := by
  rw [dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr t.property.2)]
  rw [←dist_eq_norm,z.property]
def diskCone (c : ℂ) {r : ℝ} (hr : 0<r) :
    C(unitInterval × Metric.sphere c r, Metric.closedBall c r) where
  toFun p := ⟨(1-p.1.val) • (p.2.val-c)+c,by
    change dist ((1-p.1.val) • (p.2.val-c)+c) c≤r
    rw [cone_dist]
    nlinarith [p.1.property.1]⟩
  continuous_toFun := (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    ((continuous_subtype_val.comp continuous_snd).sub continuous_const)).add continuous_const).subtype_mk _
lemma diskCone_surjective (c : ℂ) {r : ℝ} (hr : 0<r) : Function.Surjective (diskCone c hr) := by
  intro q
  by_cases hq : q.val=c
  · obtain ⟨z,hz⟩ := (NormedSpace.sphere_nonempty (x:=c)).mpr hr.le
    refine ⟨(1,⟨z,hz⟩),?_⟩
    apply Subtype.ext
    simpa [diskCone] using hq.symm
  · let d := dist q.val c
    have hd : 0<d := dist_pos.mpr hq
    have hdr : d≤r := q.property
    let t : unitInterval := ⟨1-d/r,⟨by rw [sub_nonneg,div_le_one hr]; exact hdr,
      by linarith [div_nonneg hd.le hr.le]⟩⟩
    have hz : (r/d) • (q.val-c)+c∈Metric.sphere c r := by
      rw [Metric.mem_sphere,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_of_nonneg (div_pos hr hd).le]
      rw [←dist_eq_norm]
      change r/d*d=r
      field_simp
    refine ⟨(t,⟨(r/d) • (q.val-c)+c,hz⟩),?_⟩
    apply Subtype.ext
    change (1-(1-d/r)) • (((r/d) • (q.val-c)+c)-c)+c=q.val
    rw [add_sub_cancel_right,smul_smul]
    have he : (1-(1-d/r))*(r/d)=1 := by field_simp; ring
    rw [he,one_smul,sub_add_cancel]
lemma diskCone_fiber (c : ℂ) {r : ℝ} (hr : 0<r)
    {p q : unitInterval × Metric.sphere c r} (he : diskCone c hr p=diskCone c hr q) :
    p=q ∨ (p.1=1 ∧ q.1=1) := by
  have hv := congrArg Subtype.val he
  have hd := congrArg (fun x : Metric.closedBall c r => dist x.val c) he
  change dist ((1-p.1.val) • (p.2.val-c)+c) c=dist ((1-q.1.val) • (q.2.val-c)+c) c at hd
  rw [cone_dist,cone_dist] at hd
  have ht : p.1=q.1 := Subtype.ext (by nlinarith)
  by_cases h1 : p.1=1
  · exact Or.inr ⟨h1,ht.symm.trans h1⟩
  · left
    apply Prod.ext ht
    have hneq : 1-p.1.val≠0 := by
      intro hh
      apply h1
      apply Subtype.ext
      change p.1.val=1
      linarith
    apply Subtype.ext
    change (1-p.1.val) • (p.2.val-c)+c=(1-q.1.val) • (q.2.val-c)+c at hv
    rw [←ht] at hv
    have hsub : p.2.val-c=q.2.val-c := (smul_right_injective ℂ hneq (add_right_cancel hv))
    exact sub_left_injective hsub

/-- A contraction genuinely extends arbitrary continuous sphere data across a disk. -/
theorem contractible_disk_extension {Y : Type u} [TopologicalSpace Y] [ContractibleSpace Y]
    (c : ℂ) {r : ℝ} (hr : 0<r) (f : C(Metric.sphere c r,Y)) :
    ∃g : C(Metric.closedBall c r,Y), ∀z : Metric.sphere c r,
      g ⟨z.val,Metric.sphere_subset_closedBall z.property⟩=f z := by
  let : CompactSpace (Metric.sphere c r) := isCompact_iff_compactSpace.mp (isCompact_sphere c r)
  obtain ⟨a,⟨H⟩⟩ := id_nullhomotopic Y
  let F : C(unitInterval × Metric.sphere c r,Y) := H.toContinuousMap.comp
    (ContinuousMap.prodMk ContinuousMap.fst (f.comp ContinuousMap.snd))
  have hf : Function.FactorsThrough F (diskCone c hr) := by
    intro p q he
    rcases diskCone_fiber c hr he with rfl|⟨hp,hq⟩
    · rfl
    · change H (p.1,f p.2)=H (q.1,f q.2)
      rw [hp,hq]
      exact (H.map_one_left (f p.2)).trans (H.map_one_left (f q.2)).symm
  have hquot := IsQuotientMap.of_surjective_continuous (diskCone_surjective c hr) (diskCone c hr).continuous
  refine ⟨hquot.lift F hf,?_⟩
  intro z
  have he : diskCone c hr (0,z)=⟨z.val,Metric.sphere_subset_closedBall z.property⟩ := by
    apply Subtype.ext
    simp [diskCone]
  rw [←he]
  have hh := DFunLike.congr_fun (hquot.lift_comp F hf) (0,z)
  change (hquot.lift F hf) (diskCone c hr (0,z))=H (0,f z) at hh
  exact hh.trans (H.map_zero_left _)

end
end Lemmata.ThreeSpaceNine
