module

public import Lemmata.ThreeSpaceNine.SurfaceCaps

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Metric Filter Set MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace Topology

/-- Points for which the continuum lies on both sides of their unit sphere. -/
def straddledBy (K : Set UnitSphere) := {z : UnitSphere |
  (∃ x ∈ K, dist x z < 1) ∧ (∃ y ∈ K, 1 < dist y z)}

theorem isOpen_straddledBy (K : Set UnitSphere) : IsOpen (straddledBy K) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨⟨x,hx,hxz⟩,⟨y,hy,hyz⟩⟩
  have H (w : UnitSphere) : Continuous (fun z : UnitSphere => dist w z) := continuous_const.dist continuous_id
  filter_upwards [((H x).continuousAt (gt_mem_nhds hxz)),((H y).continuousAt (lt_mem_nhds hyz))] with z hxz hyz
  exact ⟨⟨x,hx,hxz⟩,⟨y,hy,hyz⟩⟩

/-- A nontrivial spherical continuum admits a limiting unit secant tangent at its base. -/
theorem exists_tangent_secant {K : Set UnitSphere} (hK : IsPreconnected K)
    {p x : UnitSphere} (hp : p ∈ K) (hx : x ∈ K) (hd : 0 < dist x p) :
    ∃ (w : UnitSphere) (q : ℕ → UnitSphere), ⟪(p:Space),(w:Space)⟫ = 0 ∧
      (∀ n, q n ∈ K ∧ 0 < dist (q n) p) ∧ Tendsto q atTop (𝓝 p) ∧
      Tendsto (fun n => (dist (q n) p)⁻¹ • ((q n : Space)-(p:Space))) atTop (𝓝 (w:Space)) := by
  let r (n : ℕ) := dist x p * (1/((n:ℝ)+1))
  have hr (n) : 0 < r n := mul_pos hd (by positivity)
  have he (n) : r n ≤ dist x p := by
    exact mul_le_of_le_one_right hd.le (by rw [one_div]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] : 1 ≤ (n:ℝ)+1))
  have H (n : ℕ) := hK.intermediate_value hp hx (f := fun z => dist z p) (by fun_prop)
    (show r n ∈ Icc (dist p p) (dist x p) from ⟨dist_self p ▸ (hr n).le,he n⟩)
  choose q hq hdist using H
  change ∀ n, dist (q n) p = r n at hdist
  have hn (n) : ‖(q n : Space)-(p:Space)‖ = r n := by
    simpa only [Subtype.dist_eq,dist_eq_norm] using hdist n
  let v (n : ℕ) : UnitSphere := ⟨(r n)⁻¹ • ((q n:Space)-(p:Space)),by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hr n)),hn,inv_mul_cancel₀ (hr n).ne']⟩
  obtain ⟨w,φ,hφ,hv⟩ := CompactSpace.tendsto_subseq v
  have hr0 : Tendsto r atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (a := dist x p) tendsto_one_div_add_atTop_nhds_zero_nat
  have hv' := continuous_subtype_val.continuousAt.tendsto.comp hv
  have hdot (n) : ⟪(p:Space), (v n : Space)⟫ = -r n/2 := by
    change ⟪(p:Space), (r n)⁻¹ • _⟫ = _
    rw [real_inner_smul_right,inner_sub_right,real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp p.prop,one_pow]
    have hs := sphere_dist_sq p (q n)
    rw [dist_comm,hdist n] at hs
    field_simp [(hr n).ne']
    nlinarith
  refine ⟨w,q ∘ φ,?_,fun n => ⟨hq _,by simpa only [Function.comp_apply,hdist] using hr (φ n)⟩,
    tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Function.comp_def,hdist] using hr0.comp hφ.tendsto_atTop),?_⟩
  · have hl : Tendsto (fun n => ⟪(p:Space),(v (φ n):Space)⟫) atTop (𝓝 ⟪(p:Space),(w:Space)⟫) := tendsto_const_nhds.inner hv'
    have hz := ((hr0.comp hφ.tendsto_atTop).neg.div_const 2)
    apply tendsto_nhds_unique hl
    simpa only [Function.comp_def,hdot,neg_zero,zero_div] using hz
  · simpa only [Function.comp_def,hdist,v] using hv'

/-- The sign of a tangent secant on a neighbor circle yields a whole one-sided
neighborhood in the straddling set, on the side opposite the displaced endpoint. -/
theorem secant_one_sided_strips {K : Set UnitSphere} {p w z : UnitSphere}
    (hp : p ∈ K) {q : ℕ → UnitSphere} (hq : ∀ n, q n ∈ K ∧ 0 < dist (q n) p)
    (hw : Tendsto (fun n => (dist (q n) p)⁻¹ • ((q n : Space)-(p:Space))) atTop (𝓝 (w:Space)))
    (hz : ⟪(z:Space),(p:Space)⟫ = 1/2) :
    (0 < ⟪(z:Space),(w:Space)⟫ → ∀ᶠ (u : UnitSphere) in 𝓝 z, ⟪(u:Space),(p:Space)⟫ < 1/2 → u ∈ straddledBy K) ∧
    (⟪(z:Space),(w:Space)⟫ < 0 → ∀ᶠ (u : UnitSphere) in 𝓝 z, 1/2 < ⟪(u:Space),(p:Space)⟫ → u ∈ straddledBy K) := by
  have ht : Tendsto (fun n => ⟪(z:Space),(dist (q n) p)⁻¹ • ((q n:Space)-(p:Space))⟫) atTop (𝓝 ⟪(z:Space),(w:Space)⟫) := tendsto_const_nhds.inner hw
  have ha (n) : 0 < (dist (q n) p)⁻¹ := inv_pos.mpr (hq n).2
  have hc (v : UnitSphere) : Continuous (fun u : UnitSphere => ⟪(u:Space),(v:Space)⟫) := by fun_prop
  constructor
  · intro h
    obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds h)).exists
    change 0 < ⟪(z:Space), _ • _⟫ at hn
    rw [real_inner_smul_right,inner_sub_right,hz] at hn
    have H := sub_pos.mp (pos_of_mul_pos_right hn (ha n).le)
    filter_upwards [(hc (q n)).continuousAt (lt_mem_nhds H)] with u hu hpu
    change 1/2 < ⟪(u:Space),(q n:Space)⟫ at hu
    refine ⟨⟨q n,(hq n).1,?_⟩,⟨p,hp,?_⟩⟩
    · nlinarith [sphere_dist_sq u (q n),dist_comm u (q n),dist_nonneg (x := q n) (y := u)]
    · nlinarith [sphere_dist_sq u p,dist_comm u p,dist_nonneg (x := p) (y := u)]
  · intro h
    obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds h)).exists
    change ⟪(z:Space), _ • _⟫ < 0 at hn
    rw [real_inner_smul_right,inner_sub_right,hz] at hn
    have H := sub_neg.mp (neg_of_mul_neg_right hn (ha n).le)
    filter_upwards [(hc (q n)).continuousAt (gt_mem_nhds H)] with u hu hpu
    change ⟪(u:Space),(q n:Space)⟫ < 1/2 at hu
    refine ⟨⟨p,hp,?_⟩,⟨q n,(hq n).1,?_⟩⟩
    · nlinarith [sphere_dist_sq u p,dist_comm u p,dist_nonneg (x := p) (y := u)]
    · nlinarith [sphere_dist_sq u (q n),dist_comm u (q n),dist_nonneg (x := q n) (y := u)]

end Lemmata.ThreeSpaceNine
