module

public import Lemmata.ThreeSpaceColorBounds.Spheres.Model
public import Lemmata.ThreeSpaceNine.ComponentCover

/-! Dimension-general forms of the spherical and cubical covering arguments
in Nico Pelleriti's ThreeSpaceNine/SphereCover and ComponentCover (Apache-2.0).
The dimension-independent cubical multiplicity and component refinement
lemmas are imported directly. -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Spheres
open Lemmata.ThreeSpaceNine Set Metric MeasureTheory Module
open scoped RealInnerProductSpace Classical
variable {n : ℕ}

/-- A continuous map from Euclidean space into its unit sphere fixes some point there. -/
theorem sphere_valued_fixed_point (F : C((E (n+1)), (S (n+1)))) : ∃ x : (S (n+1)), F x = x := by
  let decode (a : @Cubical.unit_cube (n+1)) : (E (n+1)) := WithLp.toLp 2 (fun i => 2 * a.val i - 1)
  have hc : Continuous decode := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    exact (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)).sub
      continuous_const
  let encode (x : (S (n+1))) (i : Fin (n+1)) : ℝ := (x.val i + 1) / 2
  have he (x : (S (n+1))) : encode x ∈ @Cubical.unit_cube (n+1) := by
    have hh (i : Fin (n+1)) : |x.val i| ≤ 1 := by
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
  let g : C(@Cubical.unit_cube (n+1), @Cubical.unit_cube (n+1)) := ⟨fun a =>
    ⟨encode (F (decode a)), he _⟩, (henc.comp (F.continuous.comp hc)).subtype_mk _⟩
  obtain ⟨a, ha⟩ := Cubical.fixed_point_unit_cube g
  let x := F (decode a)
  have hx : x.val = decode a := by
    ext i
    have hi := congrArg (fun z : @Cubical.unit_cube (n+1) => z.val i) ha
    change (x.val i + 1) / 2 = a.val i at hi
    change x.val i = 2 * a.val i - 1
    linarith
  exact ⟨x, by rw [hx]⟩

/-- Any sphere map whose image omits a point extends continuously to all of the ambient Euclidean space. -/
theorem extends_of_omits_pole (f : C((S (n+1)), (S (n+1)))) (a : (S (n+1)))
    (ha : ∀ x, f x ≠ a) : ∃ F : C((E (n+1)), (S (n+1))), ∀ x : (S (n+1)), F x = f x := by
  let e := stereographic (norm_eq_of_mem_sphere a)
  have hm (x) : f x ∈ e.source := by
    simpa [e, stereographic_source] using ha x
  let g := ContinuousMap.mk (fun x => e (f x))
    (e.continuousOn.comp_continuous f.continuous hm)
  let : TietzeExtension.{0,0} ((ℝ ∙ a.val)ᗮ : Submodule ℝ (E (n+1))) := TietzeExtension.of_tvs ℝ
  obtain ⟨G, hG⟩ := g.exists_restrict_eq (isClosed_sphere (x := (0 : (E (n+1)))) (ε := 1))
  have hinv : Continuous e.symm := by
    apply continuousOn_univ.mp
    simpa [e, stereographic_target] using e.continuousOn_symm
  refine ⟨⟨fun x => e.symm (G x), hinv.comp G.continuous⟩, fun x => ?_⟩
  have he : G x.val = e (f x) := congrArg (fun h => DFunLike.coe h x) hG
  change e.symm (G x.val) = f x
  rw [he, e.left_inv (hm x)]

/-- A continuous sphere map avoiding every point's antipode is surjective. -/
theorem sphere_surjective_of_avoids_antipodes (f : C((S (n+1)), (S (n+1))))
    (h : ∀ x, (f x).val ≠ -x.val) : Function.Surjective f := by
  intro a
  by_contra! hmiss
  obtain ⟨F, hF⟩ := extends_of_omits_pole f a hmiss
  let G : C((E (n+1)), (S (n+1))) := ⟨fun x => -(F x), by fun_prop⟩
  obtain ⟨x, hx⟩ := sphere_valued_fixed_point G
  have he := congrArg Subtype.val hx
  change -(F x).val = x.val at he
  rw [hF] at he
  exact h x (neg_eq_iff_eq_neg.mp he)

/-- A finite open cover of the unit sphere in dimension n + 1 by sets of chord diameter strictly
less than the distance between orthogonal directions has a point in at least n + 1 members. -/
theorem sphere_cover_multiplicity {ι : Type*} [Fintype ι] (U : ι → Set (S (n+1)))
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)
    (hd : ∀ i, ∀ x ∈ U i, ∀ z ∈ U i, dist x.val z.val < Real.sqrt 2) :
    ∃ x, n < (Finset.univ.filter (fun i => x ∈ U i)).card := by
  classical
  by_contra! hsmall
  obtain ⟨w, hw⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U ho
    (fun x _ => mem_iUnion.mpr (hc x))
  let p (i : ι) : (E (n+1)) := if h : (U i).Nonempty then h.choose.val else 0
  let f (x : (S (n+1))) : (E (n+1)) := ∑ i, w i x • p i
  have fc : Continuous f := by dsimp [f]; fun_prop
  have hpx (i) (x : (S (n+1))) (hi : w i x ≠ 0) : 0 < ⟪p i, x.val⟫ := by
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
  let F : C((S (n+1)), (S (n+1))) := ⟨fun x => ⟨NormedSpace.normalize (f x),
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
  let Small := {s : Finset ι // s.card ≤ n}
  let plane (s : Small) := Submodule.span ℝ (range fun i : s.val => p i)
  have hnull : volume (⋃ s, (plane s : Set (E (n+1)))) = 0 := by
    apply measure_iUnion_null
    intro s
    apply Measure.addHaar_submodule
    intro he
    have hdim := finrank_range_le_card (R := ℝ) (fun i : s.val => p i)
    change finrank ℝ (plane s) ≤ Fintype.card s.val at hdim
    rw [he, finrank_top, finrank_euclideanSpace_fin, Fintype.card_coe] at hdim
    have := s.property
    omega
  have hsub : univ ⊆ ⋃ s, (plane s : Set (E (n+1))) := by
    intro z _
    by_cases hz : z = 0
    · exact mem_iUnion.mpr ⟨⟨∅, by simp⟩, hz ▸ Submodule.zero_mem _⟩
    let y : (S (n+1)) := ⟨NormedSpace.normalize z,
      mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hz)⟩
    obtain ⟨x, hx⟩ := hsurj y
    let s := Finset.univ.filter (fun i => x ∈ U i)
    let t : Small := ⟨s, hsmall x⟩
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
  exact (Measure.measure_univ_ne_zero.mpr (NeZero.ne (volume : Measure (E (n+1))))) (measure_mono_null hsub hnull)

/-- Some connected positive-label set joins opposite faces of the cube whenever
at most n of the labels are present at any point. -/
theorem cube_connected_crossing {k : ℕ} (U : Fin k → Set (@Cubical.unit_cube n))
    (ho : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (hcard : ∀ x, (Finset.univ.filter (fun i => x ∈ U i)).card ≤ n) :
    ∃ i, ∃ S ⊆ U i, IsPreconnected S ∧ ∃ j : Fin n,
      ∃ x ∈ S, ∃ y ∈ S, x.val j = 0 ∧ y.val j = 1 := by
  classical
  let : CompactSpace (@Cubical.unit_cube n) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact (Icc (0 : Fin n → ℝ) 1))
  let : LocallyPathConnectedSpace (@Cubical.unit_cube n) :=
    (convex_Icc (𝕜 := ℝ) (0 : Fin n → ℝ) 1).locallyPathConnectedSpace
  obtain ⟨m, V, c, hV, hcover, hmult⟩ := finite_component_refinement U ho hcov
  by_contra! h
  obtain ⟨x, hx⟩ := cube_cover_multiplicity V (fun j => (hV j).1) hcover (by
    intro t j x hx y hy hxj hyj
    exact h (c t) (V t) (hV t).2.2 (hV t).2.1 j x hx y hy hxj hyj)
  exact (not_lt_of_ge ((hmult x).trans (hcard x))) hx

/-- If at most n labels of an open sphere cover meet anywhere, some connected
part of a single label reaches the chord distance between orthogonal directions. -/
theorem sphere_connected_crossing {k : ℕ} (U : Fin k → Set (S (n+1)))
    (ho : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (hcard : ∀ x, (Finset.univ.filter (fun i => x ∈ U i)).card ≤ n) :
    ∃ i, ∃ S ⊆ U i, IsPreconnected S ∧ ∃ x ∈ S, ∃ y ∈ S, Real.sqrt 2 ≤ dist x.val y.val := by
  classical
  let : Fact (Module.finrank ℝ (E (n+1)) = n+1) := ⟨finrank_euclideanSpace_fin⟩
  let : LocallyConnectedSpace (S (n+1)) := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) (S (n+1))
  obtain ⟨m, V, c, hV, hcover, hmult⟩ := finite_component_refinement U ho hcov
  by_contra! h
  obtain ⟨x, hx⟩ := sphere_cover_multiplicity V (fun j => (hV j).1) hcover (by
    intro t x hx y hy
    exact h (c t) (V t) (hV t).2.2 (hV t).2.1 x hx y hy)
  exact (not_lt_of_ge ((hmult x).trans (hcard x))) hx

end Lemmata.ThreeSpaceColorBounds.Spheres
