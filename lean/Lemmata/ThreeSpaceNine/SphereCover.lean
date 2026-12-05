module

public import Lemmata.ThreeSpaceNine.Cubical.FixedPoint
public import Lemmata.ThreeSpaceColoring.SphericalSections
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.LinearAlgebra.Dimension.Constructions

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Set Metric MeasureTheory Module
open scoped RealInnerProductSpace Classical

/-- A continuous map from three-space into its unit sphere fixes some point there. -/
theorem sphere_valued_fixed_point (F : C(Space, UnitSphere)) : ∃ x : UnitSphere, F x = x := by
  let decode (a : @Cubical.unit_cube 3) : Space := WithLp.toLp 2 (fun i => 2 * a.val i - 1)
  have hc : Continuous decode := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    exact (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)).sub
      continuous_const
  let encode (x : UnitSphere) (i : Fin 3) : ℝ := (x.val i + 1) / 2
  have he (x : UnitSphere) : encode x ∈ @Cubical.unit_cube 3 := by
    have hh (i : Fin 3) : |x.val i| ≤ 1 := by
      simpa only [← Real.norm_eq_abs, norm_eq_of_mem_sphere x] using PiLp.norm_apply_le x.val i
    constructor
    · intro i
      change 0 ≤ (x.val i + 1) / 2
      linarith [(abs_le.mp (hh i)).1]
    · intro i
      change (x.val i + 1) / 2 ≤ 1
      linarith [(abs_le.mp (hh i)).2]
  have henc : Continuous encode := by
    apply continuous_pi
    intro i
    exact (((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).add continuous_const).div_const _
  let g : C(@Cubical.unit_cube 3, @Cubical.unit_cube 3) := ⟨fun a =>
    ⟨encode (F (decode a)), he _⟩, (henc.comp (F.continuous.comp hc)).subtype_mk _⟩
  obtain ⟨a, ha⟩ := Cubical.fixed_point_unit_cube g
  let x := F (decode a)
  have hx : x.val = decode a := by
    ext i
    have hi := congrArg (fun z : @Cubical.unit_cube 3 => z.val i) ha
    change (x.val i + 1) / 2 = a.val i at hi
    change x.val i = 2 * a.val i - 1
    linarith
  exact ⟨x, by rw [hx]⟩

/-- Any sphere map whose image omits a point extends continuously to all of three-space. -/
theorem extends_of_omits_pole (f : C(UnitSphere, UnitSphere)) (a : UnitSphere)
    (ha : ∀ x, f x ≠ a) : ∃ F : C(Space, UnitSphere), ∀ x : UnitSphere, F x = f x := by
  let e := stereographic (norm_eq_of_mem_sphere a)
  have hm (x) : f x ∈ e.source := by
    simpa [e, stereographic_source] using ha x
  let g := ContinuousMap.mk (fun x => e (f x))
    (e.continuousOn.comp_continuous f.continuous hm)
  obtain ⟨G, hG⟩ := g.exists_restrict_eq (isClosed_sphere (x := (0 : Space)) (ε := 1))
  have hinv : Continuous e.symm := by
    apply continuousOn_univ.mp
    simpa [e, stereographic_target] using e.continuousOn_symm
  refine ⟨⟨fun x => e.symm (G x), hinv.comp G.continuous⟩, fun x => ?_⟩
  have he : G x.val = e (f x) := congrArg (fun h => DFunLike.coe h x) hG
  change e.symm (G x.val) = f x
  rw [he, e.left_inv (hm x)]

/-- A continuous sphere map avoiding every point's antipode is surjective. -/
theorem sphere_surjective_of_avoids_antipodes (f : C(UnitSphere, UnitSphere))
    (h : ∀ x, (f x).val ≠ -x.val) : Function.Surjective f := by
  intro a
  by_contra! hmiss
  obtain ⟨F, hF⟩ := extends_of_omits_pole f a hmiss
  let G : C(Space, UnitSphere) := ⟨fun x => -(F x), by fun_prop⟩
  obtain ⟨x, hx⟩ := sphere_valued_fixed_point G
  have he := congrArg Subtype.val hx
  change -(F x).val = x.val at he
  rw [hF] at he
  exact h x (neg_eq_iff_eq_neg.mp he)

/-- A finite open cover of the unit two-sphere by sets of chord diameter strictly
less than the distance between orthogonal directions has a triple intersection. -/
theorem sphere_cover_multiplicity {ι : Type*} [Fintype ι] (U : ι → Set UnitSphere)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)
    (hd : ∀ i, ∀ x ∈ U i, ∀ z ∈ U i, dist x.val z.val < Real.sqrt 2) :
    ∃ x, 2 < (Finset.univ.filter (fun i => x ∈ U i)).card := by
  classical
  by_contra! hsmall
  obtain ⟨w, hw⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U ho
    (fun x _ => mem_iUnion.mpr (hc x))
  let p (i : ι) : Space := if h : (U i).Nonempty then h.choose.val else 0
  let f (x : UnitSphere) : Space := ∑ i, w i x • p i
  have fc : Continuous f := by dsimp [f]; fun_prop
  have hpx (i) (x : UnitSphere) (hi : w i x ≠ 0) : 0 < ⟪p i, x.val⟫ := by
    have hu : x ∈ U i := hw i (subset_closure hi)
    have hne : (U i).Nonempty := ⟨x, hu⟩
    rw [show p i = hne.choose.val from dite_eq_left hne]
    have h := hd i hne.choose hne.choose_spec x hu
    rw [dist_eq_norm] at h
    have hh := Real.sqrt_nonneg 2
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have he := norm_sub_sq_real hne.choose.val x.val
    rw [norm_eq_of_mem_sphere hne.choose, norm_eq_of_mem_sphere x] at he
    nlinarith [(sq_lt_sq₀ (norm_nonneg _) hh).mpr h]
  have hfx (x) : 0 < ⟪f x, x.val⟫ := by
    simp only [f, sum_inner, real_inner_smul_left]
    obtain ⟨i, hi⟩ := w.exists_pos (mem_univ x)
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, mul_pos hi (hpx i x hi.ne')⟩
    by_cases hj : w j x = 0
    · simp [hj]
    · exact mul_nonneg (w.nonneg j x) (hpx j x hj).le
  have hn (x) : f x ≠ 0 := by
    intro he
    simpa [he] using hfx x
  let F : C(UnitSphere, UnitSphere) := ⟨fun x => ⟨NormedSpace.normalize (f x),
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (hn x))⟩,
    ((fc.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hn x))).smul fc).subtype_mk _⟩
  have hsurj := sphere_surjective_of_avoids_antipodes F (by
    intro x hneg
    have ha : 0 < ⟪(F x).val, x.val⟫ := by
      change 0 < ⟪‖f x‖⁻¹ • f x, x.val⟫
      rw [real_inner_smul_left]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hn x))) (hfx x)
    rw [hneg, inner_neg_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x] at ha
    norm_num at ha)
  let S := {s : Finset ι // s.card ≤ 2}
  let plane (s : S) := Submodule.span ℝ (range fun i : s.val => p i)
  have hnull : volume (⋃ s, (plane s : Set Space)) = 0 := by
    apply measure_iUnion_null
    intro s
    apply Measure.addHaar_submodule
    intro he
    have hdim := finrank_range_le_card (R := ℝ) (fun i : s.val => p i)
    change finrank ℝ (plane s) ≤ Fintype.card s.val at hdim
    rw [he, finrank_top, finrank_euclideanSpace_fin, Fintype.card_coe] at hdim
    have := s.property
    omega
  have hsub : univ ⊆ ⋃ s, (plane s : Set Space) := by
    intro z _
    by_cases hz : z = 0
    · exact mem_iUnion.mpr ⟨⟨∅, by simp⟩, hz ▸ Submodule.zero_mem _⟩
    let y : UnitSphere := ⟨NormedSpace.normalize z,
      mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hz)⟩
    obtain ⟨x, hx⟩ := hsurj y
    let s := Finset.univ.filter (fun i => x ∈ U i)
    let t : S := ⟨s, hsmall x⟩
    have hf : f x ∈ plane t := by
      apply Submodule.sum_mem
      intro i _
      by_cases hi : w i x = 0
      · simp [hi]
      · have hm : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw i (subset_closure hi)⟩
        exact (plane t).smul_mem _ (Submodule.subset_span ⟨⟨i, hm⟩, rfl⟩)
    have hF : (F x).val ∈ plane t := (plane t).smul_mem _ hf
    rw [hx] at hF
    exact mem_iUnion.mpr ⟨t, by simpa [y] using (plane t).smul_mem ‖z‖ hF⟩
  exact (Measure.measure_univ_ne_zero.mpr (NeZero.ne (volume : Measure Space))) (measure_mono_null hsub hnull)

end Lemmata.ThreeSpaceNine
