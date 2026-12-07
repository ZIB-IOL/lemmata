module

public import Lemmata.ThreeSpaceColorBounds.Spheres.Spatial

/-! Great-circle spherical polytopes. Each piece is the radial projection of the convex hull
of finitely many unit vectors in a common open hemisphere. -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Spheres
open Metric Set MeasureTheory NormedSpace
open scoped RealInnerProductSpace Classical
noncomputable section

variable {d n k : ℕ}

structure SphericalPolytope (d : ℕ) where
  vertices : Finset (S d)
  avoids_zero : (0 : E d) ∉ convexHull ℝ (Subtype.val '' (vertices : Set (S d)))

namespace SphericalPolytope

def base (P : SphericalPolytope d) : Set (E d) := convexHull ℝ (Subtype.val '' (P.vertices : Set (S d)))

theorem base_ne (P : SphericalPolytope d) (v : P.base) : v.val ≠ 0 := fun h => P.avoids_zero (h ▸ v.prop)

def project (P : SphericalPolytope d) (v : P.base) : S d :=
  ⟨normalize v.val, mem_sphere_zero_iff_norm.mpr (norm_normalize (P.base_ne v))⟩

def carrier (P : SphericalPolytope d) := range P.project

theorem continuous_project (P : SphericalPolytope d) : Continuous P.project :=
  ((continuous_subtype_val.norm.inv₀ (fun v => norm_ne_zero_iff.mpr (P.base_ne v))).smul continuous_subtype_val).subtype_mk _

theorem carrier_measurable (P : SphericalPolytope d) : MeasurableSet P.carrier := by
  let : CompactSpace P.base := isCompact_iff_compactSpace.mp ((P.vertices.finite_toSet.image Subtype.val).isCompact_convexHull ℝ)
  exact (isCompact_range P.continuous_project).isClosed.measurableSet

theorem carrier_preconnected (P : SphericalPolytope d) : IsPreconnected P.carrier := by
  let : PreconnectedSpace P.base := isPreconnected_iff_preconnectedSpace.mp (convex_convexHull ℝ _).isPreconnected
  exact isPreconnected_range P.continuous_project

private theorem vertex_mem (P : SphericalPolytope d) {u : S d} (hu : u ∈ P.vertices) : u ∈ P.carrier := by
  refine ⟨⟨u.val,subset_convexHull ℝ _ (mem_image_of_mem _ hu)⟩,Subtype.ext ?_⟩
  exact normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere u)

private theorem chord_sq (u x : S d) : dist u x ^ 2 = 2 - 2*⟪u.val,x.val⟫ := by
  change dist u.val x.val ^ 2 = _
  rw [dist_eq_norm,norm_sub_sq_real,norm_eq_of_mem_sphere u,norm_eq_of_mem_sphere x]
  ring

private theorem inner_project (P : SphericalPolytope d) (u : P.base) (x : S d) :
    ⟪u.val,x.val⟫ = ‖u.val‖*⟪(P.project u).val,x.val⟫ := by
  change _ = ‖u.val‖*⟪normalize u.val,x.val⟫
  rw [← real_inner_smul_left, norm_smul_normalize]

/-- A unit chord cuts the sphere at inner product 1/2. For a piece on the cap side,
contact is at a generating vertex. A piece on the other side has at most one contact. -/
theorem finite_contact [NeZero d] (P : SphericalPolytope d) (x : S d)
    (side : P.carrier ⊆ closedBall x 1 ∨ ∀ z ∈ P.carrier, 1 ≤ dist z x) :
    (P.carrier ∩ sphere x 1).Finite := by
  have at_contact (u : S d) (h : u ∈ sphere x 1) : ⟪u.val,x.val⟫ = 1/2 := by
    have H := chord_sq u x
    rw [mem_sphere.mp h] at H
    linarith
  rcases side with hin | hout
  · have Hcap (u : S d) (hu : u ∈ P.vertices) : 1/2 ≤ ⟪u.val,x.val⟫ := by
      have H := mem_closedBall.mp (hin (P.vertex_mem hu))
      nlinarith [chord_sq u x, (sq_le_sq₀ dist_nonneg zero_le_one).mpr H]
    have half : Convex ℝ {v : E d | 1/2 ≤ ⟪v,x.val⟫} := by
      intro u hu v hv a b ha hb hab
      change 1/2 ≤ ⟪a • u + b • v,x.val⟫
      rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
      change 1/2 ≤ ⟪u,x.val⟫ at hu
      change 1/2 ≤ ⟪v,x.val⟫ at hv
      linarith [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb]
    have cap : P.base ⊆ {v : E d | 1/2 ≤ ⟪v,x.val⟫} :=
      convexHull_min (by rintro _ ⟨u,hu,rfl⟩; exact Hcap u hu) half
    have ball : P.base ⊆ closedBall 0 1 :=
      convexHull_min (by rintro _ ⟨u,_,rfl⟩; exact sphere_subset_closedBall u.prop) (convex_closedBall _ _)
    apply P.vertices.finite_toSet.subset
    rintro u ⟨⟨v,rfl⟩,hc⟩
    have low : 1/2 ≤ ⟪v.val,x.val⟫ := cap v.prop
    rw [P.inner_project v x, at_contact _ hc] at low
    have hnorm : ‖v.val‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp (ball v.prop)) (by linarith)
    have hs : v.val ∈ sphere (0 : E d) 1 := mem_sphere_zero_iff_norm.mpr hnorm
    have hbase : v.val ∈ P.base.extremePoints ℝ :=
      inter_extremePoints_subset_extremePoints_of_subset (𝕜 := ℝ) ball ⟨v.prop,
        (StrictConvexSpace.extremePoints_closedBall_eq_sphere (x := (0 : E d)) (r := (1:ℝ))).symm ▸ hs⟩
    obtain ⟨w,hw,he⟩ := extremePoints_convexHull_subset (𝕜 := ℝ) hbase
    have eq : P.project v = w := Subtype.ext ((normalize_eq_self_of_norm_eq_one hnorm).trans he.symm)
    exact eq ▸ hw
  · apply Set.Subsingleton.finite
    rintro _ ⟨⟨p,rfl⟩,hp⟩ _ ⟨⟨q,rfl⟩,hq⟩
    by_contra hne
    have hlt : ‖p.val+q.val‖ < ‖p.val‖ + ‖q.val‖ := by
      apply lt_of_le_of_ne (norm_add_le _ _)
      intro eq
      have hh := congrArg NormedSpace.normalize (norm_add_eq_iff_real.mp eq)
      rw [normalize_smul_of_pos (norm_pos_iff.mpr (P.base_ne q)), normalize_smul_of_pos (norm_pos_iff.mpr (P.base_ne p))] at hh
      exact hne (Subtype.ext hh)
    let v : P.base := ⟨(1/2 : ℝ) • p.val + (1/2 : ℝ) • q.val,
      convex_convexHull ℝ _ p.prop q.prop (by norm_num) (by norm_num) (by norm_num)⟩
    have hv : dist (P.project v) x ≥ 1 := hout _ (mem_range_self v)
    have hinner : ⟪(P.project v).val,x.val⟫ ≤ 1/2 := by
      nlinarith [chord_sq (P.project v) x, (sq_le_sq₀ zero_le_one dist_nonneg).mpr hv]
    have L := mul_le_mul_of_nonneg_left hinner (norm_nonneg v.val)
    rw [← P.inner_project v x] at L
    have Hv : ⟪v.val,x.val⟫ = (‖p.val‖ + ‖q.val‖)/4 := by
      change ⟪(1/2 : ℝ) • p.val + (1/2 : ℝ) • q.val,x.val⟫ = _
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, P.inner_project p x, P.inner_project q x,
        at_contact _ hp, at_contact _ hq]
      ring
    have hn : ‖v.val‖ = ‖p.val + q.val‖/2 := by
      change ‖(1/2 : ℝ) • p.val + (1/2 : ℝ) • q.val‖ = _
      rw [← smul_add, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]; ring
    rw [Hv,hn] at L
    linarith

end SphericalPolytope

/-- For d = n+2 ≥ 3, a proper coloring of the unit sphere by countable unions of spherical polytopes needs d(d+1)/2 colors. -/
theorem triangular_for_spherical_polytopes (hn : 1 ≤ n) (A : Fin k → Set (S (n+2)))
    (hd : Pairwise (Function.onFun Disjoint A)) (hi : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1)
    (hc : ∀ u, ∃ i, u ∈ A i) (P : Fin k → ℕ → SphericalPolytope (n+2))
    (pieces : ∀ i, A i = ⋃ t, (P i t).carrier) : triangular (n+1) ≤ k := by
  have hm (i) : MeasurableSet (A i) := pieces i ▸ MeasurableSet.iUnion (fun t => (P i t).carrier_measurable)
  apply sphere_bound_of_null_contacts 0 (by omega) A hm hd
    (fun i u hu v hv h => hi i u hu v hv (by simpa using h)) (fun F => .of_forall fun t => hc (F.curve 0 t))
  intro F i b hb
  have cnt : (A i ∩ sphere (F.vertex 0 b) 1).Countable := by
    rw [pieces i, iUnion_inter]
    apply countable_iUnion
    intro t
    have sub : (P i t).carrier ⊆ A i := pieces i ▸ subset_iUnion (fun j => (P i j).carrier) t
    exact ((P i t).finite_contact _ (piece_side_of_mem_closure (P i t).carrier_preconnected sub (hi i) hb)).countable
  apply angular_countable_null
  apply (cnt.preimage (F.injective_curve 0)).mono
  intro t ht
  exact ⟨ht,by simpa [mem_sphere] using F.curve_vertex_unit 0 t b⟩

end
end Lemmata.ThreeSpaceColorBounds.Spheres
