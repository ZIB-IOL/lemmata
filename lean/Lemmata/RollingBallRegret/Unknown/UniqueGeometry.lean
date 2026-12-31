module

public import Lemmata.RollingBallRegret.Unknown.Hull
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Tactic

/-! Unique minimizers, strict convexity and measurability of the fixed oracle. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open Filter
open scoped RealInnerProductSpace Topology Pointwise
variable {n : ℕ} {a : Space n} {D r : ℝ} {C : Body a D r}

/-- Uniqueness concerns the body, even on objectives never queried.
Existence follows from compactness. The zero query still returns the anchor. -/
def UniqueMin (C : Body a D r) : Prop :=
  ∀ q : Space n, q ≠ 0 → ∀ x ∈ C.carrier, ∀ y ∈ C.carrier,
    (∀ z ∈ C.carrier, ⟪q,x⟫ ≤ ⟪q,z⟫) → (∀ z ∈ C.carrier, ⟪q,y⟫ ≤ ⟪q,z⟫) → x = y

theorem UniqueMin.of_strict (h : StrictConvex ℝ C.carrier) : UniqueMin C := by
  intro q hq x hx y hy hmin hmin'
  by_contra hne
  let z := (1/2 : ℝ) • x + (1/2 : ℝ) • y
  have hz : z ∈ interior C.carrier := h hx hy hne (by norm_num) (by norm_num) (by norm_num)
  have hc : Continuous (fun t : ℝ => z - t • q) := by fun_prop
  have he : ∀ᶠ t : ℝ in 𝓝 0, z - t • q ∈ C.carrier :=
    (hc.tendsto 0).eventually (by simpa using mem_interior_iff_mem_nhds.mp hz)
  obtain ⟨t, ht, hm⟩ := he.exists_gt
  have hi := hmin _ hm
  simp only [z, inner_sub_right, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hi
  linarith only [hi, hmin' x hx, mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hq))]

/-- At a boundary point of an open segment, a supporting hyperplane
would expose both endpoints. A positive rolling radius supplies interior. -/
theorem UniqueMin.strict (h : UniqueMin C) (hn : 0 < n) (hr : 0 < r) :
    StrictConvex ℝ C.carrier := by
  obtain ⟨k, hk, _⟩ := C.exists_core_near C.oracle_nonempty.some hn hr.le C.anchor_mem
  have hi : (interior C.carrier).Nonempty := by
    refine ⟨k, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr, ?_⟩)⟩
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    simpa using hk (x - k) hx.le
  intro x hx y hy hne s t hs ht hst
  by_contra hz
  obtain ⟨f, hf, hm⟩ := geometric_hahn_banach_of_nonempty_interior_point C.convex hz hi
  obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℝ (Space n)).surjective f
  have hv : v ≠ 0 := fun he => hf (by simp [he])
  simp only [InnerProductSpace.toDual_apply_apply, inner_add_right, real_inner_smul_right] at hm
  have he : ⟪v,x⟫ = ⟪v,y⟫ := by
    rcases lt_trichotomy ⟪v,x⟫ ⟪v,y⟫ with hlt | he | hgt
    · nlinarith only [hm y hy, mul_lt_mul_of_pos_left hlt hs, congrArg (· * ⟪v,y⟫) hst]
    · exact he
    · nlinarith only [hm x hx, mul_lt_mul_of_pos_left hgt ht, congrArg (· * ⟪v,x⟫) hst]
  simp only [he, ← add_mul, hst, one_mul] at hm
  exact hne (h (-v) (neg_ne_zero.mpr hv) x hx y hy
    (fun z hz => by simpa [he] using hm z hz) (fun z hz => by simpa using hm z hz))

/-- The centers of translates of a compact ball inside a strictly convex
body are strictly convex. Compactness makes the interior margin uniform. -/
theorem strict_core (h : StrictConvex ℝ C.carrier) : StrictConvex ℝ C.core := by
  intro x hx y hy hne s t hs ht hst
  let z := s • x + t • y
  let W := (fun p : Space n × Space n => p.1 + p.2) ⁻¹' interior C.carrier
  have hw : IsOpen W := isOpen_interior.preimage (continuous_fst.add continuous_snd)
  have sub : ({z} : Set (Space n)) ×ˢ Metric.closedBall 0 r ⊆ W := by
    rintro ⟨u,b⟩ ⟨hu,hb⟩
    change u = z at hu
    change u + b ∈ interior C.carrier
    have hbr : ‖b‖ ≤ r := by simpa [Metric.mem_closedBall] using hb
    have hi := h (hx b hbr) (hy b hbr) (fun e => hne (add_right_cancel e)) hs ht hst
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hst, one_smul] at hi
    exact hu.symm ▸ hi
  obtain ⟨U,V,ho,_,hu,hv,hs'⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) hw sub
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (ho.mem_nhds
    (hu (Set.mem_singleton z))) ?_)
  intro p hp b hb
  exact interior_subset (hs' (a := (p,b)) ⟨hp, hv (by simpa [Metric.mem_closedBall] using hb)⟩)

/-- Project the closed minimizing relation with its second component in
a compact set. Away from zero this projection tests the actual answer. -/
theorem UniqueMin.measurable (h : UniqueMin C) (O : Oracle C) : Measurable O.answer := by
  apply measurable_of_isClosed
  intro S hs
  let : CompactSpace C.carrier := isCompact_iff_compactSpace.mp C.compact
  let P := Space n × C.carrier
  let K : Set P := (fun p : P => p.2.val) ⁻¹' S ∩
    ⋂ z ∈ C.carrier, {p : P | ⟪p.1,p.2.val⟫ ≤ ⟪p.1,z⟫}
  have hc : IsClosed K := (hs.preimage (continuous_subtype_val.comp continuous_snd)).inter
    (isClosed_biInter fun z _ => isClosed_le (by fun_prop) (by fun_prop))
  have hm := (isClosedMap_fst_of_compactSpace K hc).measurableSet
  have he : O.answer ⁻¹' S = (Prod.fst '' K \ {0}) ∪ ({0} ∩ O.answer ⁻¹' S) := by
    ext q
    by_cases hq : q = 0
    · simp [hq]
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_singleton_iff,
      hq, not_false_eq_true, and_true, false_and, or_false, Set.mem_preimage]
    constructor
    · intro hS
      exact ⟨(q, ⟨O.answer q, O.feasible q⟩), ⟨hS, Set.mem_iInter₂.mpr (O.minimizes q)⟩, rfl⟩
    · rintro ⟨⟨d,x⟩, ⟨hx, hmin⟩, rfl⟩
      rw [h d hq _ (O.feasible d) _ x.property (O.minimizes d) (Set.mem_iInter₂.mp hmin)]
      exact hx
  rw [he]
  exact (hm.diff (measurableSet_singleton _)).union
    ((Set.countable_singleton _).mono Set.inter_subset_left).measurableSet

end Lemmata.RollingBallRegret.Unknown
