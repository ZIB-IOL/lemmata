module

public import Lemmata.GF128Rank.Tetrahedron
public import Lemmata.GF128Rank.Symmetry

/-! TetrahedronBridge -/

@[expose] public section

namespace Lemmata.GF128Rank

open Finset LinearMap Module

/-- The sub-sum indexed by a labeled edge or the common form. -/
noncomputable def tetrahedronGroup {r : ℕ} (a : Fin r → MessageThree →ₗ[F₂] F₂)
    (b : Fin r → GF128 →ₗ[F₂] F₂) (c : Fin r → GF128)
    (w : BitVec 9) (g : Fin 7) : Operator :=
  operatorSum b c (maskGroup a (frameGroup w g))

/-- The groups contributing at the indicated vertex. -/
def incidentGroups (v : Fin 4) : Finset (Fin 7) :=
  univ.filter (fun g => (tetrahedronIncidence g).getLsbD v.val = true)

theorem frameVertex_zero_sum (w : BitVec 9) :
    (∑ i : Fin 4, rowVector (frameVertex w i)) = 0 := by
  simp only [frameVertex, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero, rowVector_xor]
  funext j
  simp only [Pi.add_apply, Pi.zero_apply]
  rw [← add_assoc, ← add_assoc, CharTwo.add_self_eq_zero]

theorem frameGroup_eval {w : BitVec 9} (hw : validFrame w = true)
    (g : Fin 7) (v : Fin 4) :
    dot3 (frameGroup w g).toNat (frameVertex w v).toNat =
      (tetrahedronIncidence g).getLsbD v.val := by
  have hh := ((validFrame_spec w).mp hw).2.2.2.1 g
  have he := congrFun (congrArg rowVector hh.2) v
  rw [frameSupport, rowVector_packCoordinates] at he
  change (if dot3 (frameGroup w g).toNat (frameVertex w v).toNat then (1 : F₂) else 0) =
    (if (tetrahedronIncidence g).getLsbD v.val then 1 else 0) at he
  split at he <;> split at he <;> simp_all

theorem maskGroup_subset_active_of_incident {r : ℕ} (a : Fin r → MessageThree →ₗ[F₂] F₂)
    {w : BitVec 9} (hw : validFrame w = true) {v : Fin 4} {g : Fin 7}
    (hg : g ∈ incidentGroups v) :
    maskGroup a (frameGroup w g) ⊆ active a (rowVector (frameVertex w v)) := by
  intro i hi
  simp only [maskGroup, active, mem_filter, mem_univ, true_and] at hi ⊢
  simp only [incidentGroups, mem_filter, mem_univ, true_and] at hg
  rw [formMaskThree_eval, packCoordinates_rowVector, hi, frameGroup_eval hw, hg]
  simp

theorem active_frame_biUnion {r : ℕ} (a : Fin r → MessageThree →ₗ[F₂] F₂)
    {w : BitVec 9} (hw : validFrame w = true) (v : Fin 4) :
    active a (rowVector (frameVertex w v)) =
      (incidentGroups v).biUnion (fun g => maskGroup a (frameGroup w g)) := by
  ext i
  rw [mem_biUnion]
  constructor
  · intro hi
    have hne : a i (rowVector (frameVertex w v)) ≠ 0 := (mem_filter.mp hi).2
    have hn : formMaskThree (a i) ≠ 0 := fun h =>
      hne (by rw [(formMaskThree_eq_zero _).mp h]; rfl)
    obtain ⟨g, hg⟩ := ((validFrame_spec w).mp hw).2.2.2.2 _ hn
    refine ⟨g, ?_, by simp [maskGroup, hg]⟩
    rw [formMaskThree_eval, packCoordinates_rowVector, ← hg, frameGroup_eval hw] at hne
    simp only [incidentGroups, mem_filter, mem_univ, true_and]
    cases h : (tetrahedronIncidence g).getLsbD v.val
    · rw [h] at hne
      exact (hne rfl).elim
    · rfl
  · rintro ⟨g, hg, hi⟩
    exact maskGroup_subset_active_of_incident a hw hg hi

theorem frameGroups_disjoint {r : ℕ} (a : Fin r → MessageThree →ₗ[F₂] F₂)
    {w : BitVec 9} (hw : validFrame w = true) {g h : Fin 7} (hgh : g ≠ h) :
    Disjoint (maskGroup a (frameGroup w g)) (maskGroup a (frameGroup w h)) := by
  rw [Finset.disjoint_left]
  intro i hg hh
  have he := ((mem_filter.mp hg).2).symm.trans (mem_filter.mp hh).2
  exact hgh (((validFrame_spec w).mp hw).2.2.1 he)

/-- At each vertex the incident group operators sum to the required field slice. -/
theorem slice_eq_tetrahedronSum {r : ℕ} (a : Fin r → MessageThree →ₗ[F₂] F₂)
    (b : Fin r → GF128 →ₗ[F₂] F₂) (c : Fin r → GF128) (e : MessageThree →ₗ[F₂] GF128)
    (hmul : ∀ x y, e x * y = ∑ i, (a i x * b i y) • c i)
    {w : BitVec 9} (hw : validFrame w = true) (v : Fin 4) :
    slice (e (rowVector (frameVertex w v))) =
      ∑ g ∈ incidentGroups v, tetrahedronGroup a b c w g := by
  rw [slice_eq_operatorSum_active a b c (hmul _), active_frame_biUnion a hw]
  unfold operatorSum tetrahedronGroup
  exact sum_biUnion (fun _ _ _ _ hgh => frameGroups_disjoint a hw hgh)

/-- The group order in the checker records the actual cardinalities. -/
theorem frame_group_cardinalities {r : ℕ} (a : Fin r → MessageThree →ₗ[F₂] F₂)
    {w : BitVec 9} {target : List ℕ} {tight : ℕ} (ht : tight ≤ 4)
    (h : frameMatches (axisProfileThree a) target tight w = true) :
    (List.ofFn fun g : Fin 7 => (maskGroup a (frameGroup w g)).card) = target := by
  obtain ⟨hw, htarget, _⟩ := (frameMatches_spec _ _ ht _).mp h
  convert htarget using 2
  funext g
  exact card_maskGroup a (((validFrame_spec w).mp hw).2.2.2.1 g).1

/-- Each incident group at a tight vertex attains its cardinality as its
operator rank. It is also a direct summand of that vertex. -/
theorem tetrahedronGroup_tight {r : ℕ} (a : Fin r → MessageThree →ₗ[F₂] F₂)
    (b : Fin r → GF128 →ₗ[F₂] F₂) (c : Fin r → GF128) (e : MessageThree →ₗ[F₂] GF128)
    (he : Function.Injective e)
    (hmul : ∀ x y, e x * y = ∑ i, (a i x * b i y) • c i)
    {w : BitVec 9} {target : List ℕ} {tight : ℕ} (ht : tight ≤ 4)
    (h : frameMatches (axisProfileThree a) target tight w = true)
    {v : Fin 4} (hv : v.val < tight) {g : Fin 7} (hg : g ∈ incidentGroups v) :
    let P := slice (e (rowVector (frameVertex w v)))
    let E := tetrahedronGroup a b c w g
    finrank F₂ (range E) = (maskGroup a (frameGroup w g)).card ∧
    finrank F₂ (range (P - E)) = 7 - (maskGroup a (frameGroup w g)).card ∧
    range E ≤ range P ∧ ∀ z, P z ∈ range E → E z = P z := by
  obtain ⟨hw, _, htight⟩ := (frameMatches_spec _ _ ht _).mp h
  have hn : e (rowVector (frameVertex w v)) ≠ 0 := by
    intro hz
    have hx := he (hz.trans e.map_zero.symm)
    exact ((validFrame_spec _).mp hw).2.1 v (rowVector_injective (hx.trans rowVector_zero.symm))
  apply tight_slice_subset a b c hn (hmul _) ?_ (maskGroup_subset_active_of_incident a hw hg)
  rw [← axisProfileThree_weight, packCoordinates_rowVector]
  exact htight v hv

end Lemmata.GF128Rank

end

/-! CommonSummands -/

@[expose] public section

namespace Lemmata.GF128Rank

open Finset LinearMap Module

/-- All tetrahedron groups meet the first three vertices. -/
theorem incident_at_one_of_first_three (g : Fin 7) :
    ∃ v : Fin 4, v.val < 3 ∧ g ∈ incidentGroups v := by
  revert g
  decide +kernel

/-- The common group is active at every vertex. -/
theorem common_incident (v : Fin 4) : (6 : Fin 7) ∈ incidentGroups v := by
  revert v
  decide +kernel

/-- If the first three vertices are tight, every group attains its rank bound. -/
theorem tetrahedronGroup_rank_eq_card {r : ℕ} (a : Fin r → MessageThree →ₗ[F₂] F₂)
    (b : Fin r → GF128 →ₗ[F₂] F₂) (c : Fin r → GF128) (e : MessageThree →ₗ[F₂] GF128)
    (he : Function.Injective e)
    (hmul : ∀ x y, e x * y = ∑ i, (a i x * b i y) • c i)
    {w : BitVec 9} {target : List ℕ} {tight : ℕ} (ht : tight ≤ 4) (ht' : 3 ≤ tight)
    (h : frameMatches (axisProfileThree a) target tight w = true) (g : Fin 7) :
    finrank F₂ (range (tetrahedronGroup a b c w g)) =
      (maskGroup a (frameGroup w g)).card := by
  obtain ⟨v, hv, hg⟩ := incident_at_one_of_first_three g
  exact (tetrahedronGroup_tight a b c e he hmul ht h (hv.trans_le ht') hg).1

/-- Each incident edge is still direct at a tight endpoint after removing
the common group. -/
theorem tetrahedronEdge_tight_residual {r : ℕ} (a : Fin r → MessageThree →ₗ[F₂] F₂)
    (b : Fin r → GF128 →ₗ[F₂] F₂) (c : Fin r → GF128) (e : MessageThree →ₗ[F₂] GF128)
    (he : Function.Injective e)
    (hmul : ∀ x y, e x * y = ∑ i, (a i x * b i y) • c i)
    {w : BitVec 9} {target : List ℕ} {tight : ℕ} (ht : tight ≤ 4)
    (h : frameMatches (axisProfileThree a) target tight w = true)
    {v : Fin 4} (hv : v.val < tight) {g : Fin 7} (hg : g ∈ incidentGroups v)
    (hgc : g ≠ 6) :
    let P := slice (e (rowVector (frameVertex w v))) - tetrahedronGroup a b c w 6
    let E := tetrahedronGroup a b c w g
    finrank F₂ (range P) = finrank F₂ (range E) + finrank F₂ (range (P - E)) := by
  obtain ⟨hw, _, htight⟩ := (frameMatches_spec _ _ ht _).mp h
  let x := rowVector (frameVertex w v)
  let I := active a x
  let J := maskGroup a (frameGroup w 6)
  let K := maskGroup a (frameGroup w g)
  have hc : I.card = 7 := by
    rw [← axisProfileThree_weight, show packCoordinates x = frameVertex w v from
      packCoordinates_rowVector _]
    exact htight v hv
  have hJ : J ⊆ I := maskGroup_subset_active_of_incident a hw (common_incident v)
  have hKI : K ⊆ I := maskGroup_subset_active_of_incident a hw hg
  have hK : K ⊆ I \ J := fun i hi =>
    mem_sdiff.mpr ⟨hKI hi, (Finset.disjoint_left.mp (frameGroups_disjoint a hw hgc)) hi⟩
  have hnx : e x ≠ 0 := by
    intro hz
    have hx := he (hz.trans e.map_zero.symm)
    exact ((validFrame_spec _).mp hw).2.1 v (rowVector_injective (hx.trans rowVector_zero.symm))
  have hs : operatorSum b c I = slice (e x) := (slice_eq_operatorSum_active a b c (hmul x)).symm
  have hr : finrank F₂ (range (operatorSum b c I)) = I.card := by
    rw [hs, finrank_slice_of_ne_zero hnx, hc]
  have hR := operatorSum_tight_subset b c hJ hr
  have hE := operatorSum_tight_subset b c hK (hR.2.1.trans (card_sdiff_of_subset hJ).symm)
  change finrank F₂ (range (slice (e x) - operatorSum b c J)) =
    finrank F₂ (range (operatorSum b c K)) +
      finrank F₂ (range (slice (e x) - operatorSum b c J - operatorSum b c K))
  rw [← hs, ← operatorSum_sdiff b c hJ]
  exact (rankDrop_iff _ _).mpr hE.2.2

/-- With common term normalized to output one, the rank drop forces its form
to evaluate to one on the reciprocal of the slice parameter. -/
theorem normalized_common_eval_inv (u : GF128) (hu : u ≠ 0)
    (f : GF128 →ₗ[F₂] F₂) (hf : f ≠ 0)
    (hr : finrank F₂ (range (slice u)) = finrank F₂ (range (f.smulRight (1 : GF128))) +
      finrank F₂ (range (slice u - f.smulRight (1 : GF128)))) :
    f u⁻¹ = 1 := by
  have hn : ∃ y, f y ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  obtain ⟨y, hy⟩ := hn
  have h1 : (1 : GF128) ∈ range (f.smulRight (1 : GF128)) :=
    ⟨y, by simp [(eq_zero_or_one _).resolve_left hy]⟩
  have he : slice u u⁻¹ = 1 := by simp [hu]
  have hh := (rankDrop_iff _ _).mp hr
  have h := hh.2 u⁻¹ (he.symm ▸ h1)
  rw [he, LinearMap.smulRight_apply] at h
  rcases eq_zero_or_one (f u⁻¹) with hz | ho
  · simp [hz] at h
  · exact ho

/-- A preimage in the residual slice is obtained by dividing by the original
slice parameter. The image condition is the corresponding linear equation. -/
theorem normalized_residual_image (u : GF128) (hu : u ≠ 0)
    (f : GF128 →ₗ[F₂] F₂) (hf : f u⁻¹ = 1) (v : GF128) :
    v ∈ range (slice u - f.smulRight (1 : GF128)) ↔ f (u⁻¹ * v) = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    change f (u⁻¹ * (u * y - f y • (1 : GF128))) = 0
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hu, one_mul, Algebra.mul_smul_comm,
      mul_one, map_sub, map_smul, hf, smul_eq_mul, mul_one, sub_self]
  · intro h
    refine ⟨u⁻¹ * v, ?_⟩
    change u * (u⁻¹ * v) - f (u⁻¹ * v) • (1 : GF128) = v
    simp [h, hu]

/-- At a normalized residual, the direct-summand conditions are exactly the
linear incidence constraints used to enumerate an edge with a prescribed image. -/
theorem normalized_residual_summand_iff (u : GF128) (hu : u ≠ 0)
    (f : GF128 →ₗ[F₂] F₂) (hf : f u⁻¹ = 1) (E : Operator) :
    let P := slice u - f.smulRight (1 : GF128)
    finrank F₂ (range P) = finrank F₂ (range E) + finrank F₂ (range (P - E)) ↔
      (∀ v ∈ range E, f (u⁻¹ * v) = 0) ∧ E u⁻¹ = 0 ∧
        ∀ v ∈ range E, E (u⁻¹ * v) = v := by
  let P := slice u - f.smulRight (1 : GF128)
  have hP0 : P u⁻¹ = 0 := by
    change u * u⁻¹ - f u⁻¹ • (1 : GF128) = 0
    simp [hu, hf]
  have pre (v : GF128) (hv : f (u⁻¹ * v) = 0) : P (u⁻¹ * v) = v := by
    change u * (u⁻¹ * v) - f (u⁻¹ * v) • (1 : GF128) = v
    simp [hv, hu]
  change finrank F₂ (range P) = finrank F₂ (range E) + finrank F₂ (range (P - E)) ↔ _
  rw [rankDrop_iff]
  constructor
  · rintro ⟨himg, hpre⟩
    have h (v : GF128) (hv : v ∈ range E) := (normalized_residual_image u hu f hf v).mp (himg hv)
    refine ⟨h, (hpre _ (hP0.symm ▸ Submodule.zero_mem _)).trans hP0, fun v hv => ?_⟩
    exact (hpre _ ((pre v (h v hv)).symm ▸ hv)).trans (pre v (h v hv))
  · rintro ⟨himg, hkill, hfix⟩
    refine ⟨fun v hv => (normalized_residual_image u hu f hf v).mpr (himg v hv), fun y hy => ?_⟩
    have he : u⁻¹ * P y = y - f y • u⁻¹ := by
      change u⁻¹ * (u * y - f y • (1 : GF128)) = _
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hu, one_mul, Algebra.mul_smul_comm, mul_one]
    have h := hfix (P y) hy
    rwa [he, map_sub, map_smul, hkill, smul_zero, sub_zero] at h

end Lemmata.GF128Rank

end
