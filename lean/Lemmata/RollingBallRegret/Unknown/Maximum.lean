module

public import Lemmata.RollingBallRegret.Unknown.Hull
public import Mathlib.Tactic

/-! No positive lower bound on the maximum rolling radius follows from a
realizable finite record in dimension at least two. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open Filter
open scoped Pointwise RealInnerProductSpace Topology
variable {n : ℕ} {a : Space n} {D b r : ℝ} {P : Set (Space n)}

/-- A farthest generator is strictly exposed. In the singleton case use any
nonzero direction. -/
theorem strict_support (hn : 0 < n) (hf : P.Finite) (hne : P.Nonempty) :
    ∃ x ∈ P, ∃ d : Space n, d ≠ 0 ∧ ∀ y ∈ P, y ≠ x → ⟪d,y⟫ < ⟪d,x⟫ := by
  obtain ⟨x, hx, hmax⟩ := hf.isCompact.exists_isMaxOn hne (continuous_norm.continuousOn)
  by_cases hz : x = 0
  · refine ⟨x, hx, firstDirection hn, norm_ne_zero_iff.mp (by simp), ?_⟩
    intro y hy hyx
    have h : ‖y‖ ≤ ‖x‖ := isMaxOn_iff.mp hmax y hy
    rw [hz, norm_zero] at h
    exact (hyx ((norm_le_zero_iff.mp h).trans hz.symm)).elim
  · refine ⟨x, hx, x, hz, ?_⟩
    intro y hy hyx
    have h : ‖y‖ ≤ ‖x‖ := isMaxOn_iff.mp hmax y hy
    rw [real_inner_self_eq_norm_sq]
    nlinarith only [norm_sub_sq_real x y, pow_le_pow_left₀ (norm_nonneg y) h 2,
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hyx.symm))]

/-- At a strictly exposed vertex the finitely many inequalities persist under
a sufficiently small tilt out of the line of the exposing direction. -/
theorem two_normals (hn : 2 ≤ n) (hf : P.Finite) (hne : P.Nonempty) :
    ∃ x ∈ convexHull ℝ P, ∃ v w : Space n, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ v ≠ w ∧
      (∀ y ∈ convexHull ℝ P, ⟪v,y⟫ ≤ ⟪v,x⟫) ∧ (∀ y ∈ convexHull ℝ P, ⟪w,y⟫ ≤ ⟪w,x⟫) := by
  obtain ⟨x, hx, d, hd, hstrict⟩ := strict_support (by omega) hf hne
  let L := Submodule.span ℝ ({d} : Set (Space n))
  have hdim : Module.finrank ℝ L < Module.finrank ℝ (Space n) := by
    rw [finrank_span_singleton hd, finrank_euclideanSpace_fin]
    exact hn
  obtain ⟨u, hu⟩ := L.exists_of_finrank_lt hdim
  have htilt : ∀ᶠ t : ℝ in 𝓝 0, ∀ y ∈ P, ⟪d + t • u,y⟫ ≤ ⟪d + t • u,x⟫ := by
    apply (eventually_all_finite hf).mpr
    intro y hy
    by_cases h : y = x
    · exact Eventually.of_forall fun _ => by rw [h]
    have hc : Continuous (fun t : ℝ => ⟪d + t • u,y⟫ - ⟪d + t • u,x⟫) := by fun_prop
    have he : ∀ᶠ t : ℝ in 𝓝 0, ⟪d + t • u,y⟫ - ⟪d + t • u,x⟫ < 0 :=
      (hc.tendsto 0).eventually_lt_const
        (by simpa using sub_neg.mpr (hstrict y hy h))
    exact he.mono fun _ ht => (sub_neg.mp ht).le
  obtain ⟨t, ht, hsupport⟩ := htilt.exists_gt
  have hdL : d ∈ L := Submodule.mem_span_singleton_self _
  have hout : d + t • u ∉ L := by
    intro h
    exact hu t ht.ne' (by simpa using L.sub_mem h hdL)
  have hnz : d + t • u ≠ 0 := fun h => hout (h.symm ▸ L.zero_mem)
  have hunit (v : Space n) (h : ∀ y ∈ P, ⟪v,y⟫ ≤ ⟪v,x⟫) :
      ∀ y ∈ convexHull ℝ P, ⟪unitDirection v,y⟫ ≤ ⟪unitDirection v,x⟫ := by
    have hmin : ∀ y ∈ P, ⟪-v,x⟫ ≤ ⟪-v,y⟫ := fun y hy => by simpa using h y hy
    intro y hy
    have hle : ⟪v,y⟫ ≤ ⟪v,x⟫ := by simpa using Hull.support_hull hmin y hy
    simp only [unitDirection, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  refine ⟨x, subset_convexHull ℝ _ hx, unitDirection d, unitDirection (d + t • u),
    norm_unitDirection hd, norm_unitDirection hnz, ?_, hunit d ?_, hunit _ hsupport⟩
  · intro heq
    have h : unitDirection (d + t • u) ∈ L := heq ▸ L.smul_mem ‖d‖⁻¹ hdL
    exact hout ((L.smul_mem_iff (inv_ne_zero (norm_ne_zero_iff.mpr hnz))).mp h)
  · intro y hy
    by_cases h : y = x
    · rw [h]
    exact (hstrict y hy h).le

/-- A ball of radius `r` tangent along `v` would overshoot support along `w`
by `(r - b) * (1 - ⟪w,v⟫)`. This works for any core with two normals at a point. -/
theorem radius_le_of_two_normals {K : Set (Space n)} {x v w : Space n}
    (hx : x ∈ K) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hne : v ≠ w)
    (hvmax : ∀ y ∈ K, ⟪v,y⟫ ≤ ⟪v,x⟫) (hwmax : ∀ y ∈ K, ⟪w,y⟫ ≤ ⟪w,x⟫)
    (hb : 0 ≤ b) (C : Body a D r) (he : C.carrier = K + Metric.closedBall 0 b) : r ≤ b := by
  by_contra! h
  have hr := hb.trans h.le
  have bound (u : Space n) (hu : ‖u‖ = 1) (hm : ∀ y ∈ K, ⟪u,y⟫ ≤ ⟪u,x⟫) :
      ∀ y ∈ C.carrier, ⟪u,y⟫ ≤ ⟪u,x⟫ + b := by
    rw [he]
    rintro _ ⟨z, hz, p, hp, rfl⟩
    rw [inner_add_right]
    exact add_le_add (hm z hz) ((real_inner_le_norm ..).trans (by
      simpa [hu, Metric.mem_closedBall] using hp))
  have hz : x + b • v ∈ C.carrier := by
    rw [he]
    exact ⟨x, hx, b • v, by simp [Metric.mem_closedBall, norm_smul, hv, abs_of_nonneg hb], rfl⟩
  have ht := C.rolling _ hz v hv (by
    simpa [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv] using
      bound v hv hvmax) (r • w) (by simp [norm_smul, hw, abs_of_nonneg hr])
  have hi := bound w hw hwmax _ ht
  simp only [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hw, one_pow, mul_one] at hi
  have hlt : ⟪w,v⟫ < 1 := by
    have heq := norm_sub_sq_real w v
    rw [hw, hv] at heq
    nlinarith only [heq, sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))]
  nlinarith only [hi, mul_pos (sub_pos.mpr h) (sub_pos.mpr hlt)]

/-- No larger radius is admitted on the same carrier. This does not impose
a bound on the radii of arbitrary balls away from the boundary. -/
def MaximumRadius (B : Body a D b) : Prop :=
  ∀ r : ℝ, ∀ C : Body a D r, C.carrier = B.carrier → r ≤ b

theorem rounded_maximum (hn : 2 ≤ n) (hf : P.Finite) (hne : P.Nonempty)
    (hb : 0 ≤ b) (B : Body a D b)
    (he : B.carrier = convexHull ℝ P + Metric.closedBall 0 b) : MaximumRadius B := by
  obtain ⟨x, hx, v, w, hv, hw, hvw, hvmax, hwmax⟩ := two_normals hn hf hne
  exact fun _ C hC => radius_le_of_two_normals hx hv hw hvw hvmax hwmax hb C (hC.trans he)

theorem exact_radius_record {ι : Type*} [Finite ι] {q y : ι → Space n}
    (hn : 2 ≤ n) {C : Body a D r} (O : Oracle C) (h : ∀ i, O.answer (q i) = y i)
    (hb : 0 < b) (hbr : b ≤ r) :
    ∃ (B : Body a D b) (F : Oracle B),
      Measurable F.answer ∧ (∀ i, F.answer (q i) = y i) ∧ B.carrier ⊆ C.carrier ∧ MaximumRadius B := by
  obtain ⟨B, F, P, hm, hF, hsub, hf, hne, he, _⟩ := rounded_record O h hb hbr
  exact ⟨B, F, hm, hF, hsub, rounded_maximum hn hf hne hb.le B he⟩

end Lemmata.RollingBallRegret.Unknown
