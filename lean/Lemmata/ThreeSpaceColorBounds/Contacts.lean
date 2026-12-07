module

public import Lemmata.ThreeSpaceColorBounds.ContactCubes
public import Lemmata.ThreeSpaceNine.SphereThreshold
public import Lemmata.ThreeSpaceNine.EssentialInteriors

/-! # Positive-length circle contact for nine Borel colors

The spatial cube crossing and the spherical component estimate are Pelleriti's.
The limits localize four spatial colors and three more colors on one unit sphere.
If the endpoint colors have null contact, two labels cover almost all of the common circle.
-/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Contacts
open Lemmata Lemmata.ThreeSpaceColoring Lemmata.ThreeSpaceNine
open Metric Set Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology Classical
noncomputable section

/-- A five-class Borel palette on the unit sphere has a point in three of its
relative color closures. -/
theorem three_spherical_closures (C : SpherePalette 5) :
    ∃ (u : UnitSphere) (s : Finset (Fin 5)), s.card = 3 ∧ ∀ i ∈ s, u ∈ closure (C.carrier i) := by
  suffices H : ∃ᶠ n : ℕ in atTop, ∃ t : Finset (Fin 5), ∃ x ∈ (univ : Set UnitSphere), t.card = 3 ∧
      ∀ i ∈ t, ∃ z ∈ C.carrier i, dist z x ≤ reciprocalRadius n by
    obtain ⟨u,_,s,hs,h⟩ := common_closure C.carrier isCompact_univ H
    exact ⟨u,s,hs,h⟩
  apply Eventually.frequently
  let B : ℕ → Finset (UnitSphere × ℝ) := fun _ => ∅
  have hα : (0:ℝ) < 1/10 := by norm_num
  have small := eventually_all.mpr fun i => sphere_eventually_small_components
    (C.measurable i) (C.independent i) hα (show (0:ℝ) < 1/4 by norm_num)
    (k := id) tendsto_id B (by simp [B]) (by simp [B]) (by simp [B])
  filter_upwards [small] with n hn
  let U (i : Fin 5) := {u | (1/10:ℝ) < rotationFraction (C.carrier i) n u}
  have ho (i) : IsOpen (U i) := isOpen_lt continuous_const (continuous_rotationFraction (C.measurable i) n)
  have hcov (u) : ∃ i, u ∈ U i := by
    by_contra! h
    have H := Finset.sum_le_sum (s := Finset.univ) (f := fun i => rotationFraction (C.carrier i) n u) (g := fun _ => (1/10:ℝ)) (fun i _ => not_lt.mp (h i))
    change (∑ i, rotationFraction (C.carrier i) n u) ≤ ∑ _ : Fin 5, (1/10 : ℝ) at H
    rw [sum_rotationFraction] at H
    norm_num at H
  have hex : ∃ u, 3 ≤ (Finset.univ.filter (fun i => u ∈ U i)).card := by
    by_contra! h
    obtain ⟨i,S,hS,hconn,x,hx,y,hy,hd⟩ := sphere_connected_crossing U ho hcov (fun u => by have := h u; omega)
    have H := hn i S hconn (fun z hz _ => hS hz) x hx y hy
    change Real.sqrt 2 ≤ dist x y at hd
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  obtain ⟨u,hu⟩ := hex
  obtain ⟨t,ht,htc⟩ := Finset.exists_subset_card_eq hu
  refine ⟨t,u,mem_univ _,htc,?_⟩
  intro i hi
  have hpos : (1/10:ℝ) < rotationFraction (C.carrier i) n u := (Finset.mem_filter.mp (ht hi)).2
  rw [rotationFraction_eq_frameFraction (C.measurable i)] at hpos
  have hnz : (((fun U => rotate U u) ⁻¹' C.carrier i) ∩ closedBall 1 (reciprocalRadius n)).Nonempty := by
    by_contra! h
    simp [frameFraction,h] at hpos
    norm_num at hpos
  obtain ⟨V,hV,hnear⟩ := hnz
  refine ⟨rotate V u,hV,le_trans ?_ hnear⟩
  change dist (V.val (u:Space)) (u:Space) ≤ dist V.val (1:FrameGroup).val
  rw [dist_eq_norm,dist_eq_norm]
  have H := (V.val - (1:FrameGroup).val).le_opNorm (u:Space)
  rw [mem_sphere_zero_iff_norm.mp u.prop,mul_one] at H
  exact H

/-- Every fixed point of the template has uniform surface distribution under
a random frame. Thus almost-everywhere null rotated traces imply zero area.
The parameter measure may be any nonzero s-finite measure. -/
theorem surface_null_of_rotated_traces {T : Type*} [MeasurableSpace T]
    (ν : Measure T) [SFinite ν] [NeZero ν] {γ : T → UnitSphere} (hγ : Measurable γ)
    {S : Set UnitSphere} (hS : MeasurableSet S)
    (h : ∀ᵐ U ∂frameLaw, ν {t | rotate U (γ t) ∈ S} = 0) : surface S = 0 := by
  have hrot : Measurable (fun z : FrameGroup × T => rotate z.1 (γ z.2)) :=
    continuous_rotate.measurable.comp (measurable_fst.prodMk (hγ.comp measurable_snd))
  have hmeas : MeasurableSet {z : FrameGroup × T | rotate z.1 (γ z.2) ∉ S} :=
    (hS.preimage hrot).compl
  have havoid : ∀ᵐ U ∂frameLaw, ∀ᵐ t ∂ν, rotate U (γ t) ∉ S :=
    h.mono fun _ hU => measure_eq_zero_iff_ae_notMem.mp hU
  obtain ⟨t, ht⟩ := ((ae_ae_comm (μ := frameLaw) (ν := ν) hmeas).mp havoid).exists
  rw [← (measurePreserving_orbit (γ t)).measure_preimage hS.nullMeasurableSet]
  exact measure_eq_zero_iff_ae_notMem.mpr ht

/-- Parametrization of the common unit neighbors of `x` and
`x + rotate U northPole`. The circle has Euclidean radius √3/2. -/
def contactCircle (x : Space) (U : FrameGroup) (t : AngularCircle) : Space :=
  x + (rotate U (neighborCircle t) : Space)

theorem contactCircle_distances (x : Space) (U : FrameGroup) (t : AngularCircle) :
    dist (contactCircle x U t) x = 1 ∧
    dist (contactCircle x U t) (x + (rotate U northPole : Space)) = 1 := by
  constructor
  · simp [contactCircle]
  · rw [contactCircle, dist_add_left]
    change dist (rotate U (neighborCircle t)) (rotate U northPole) = 1
    rw [dist_rotate, dist_comm, dist_north_neighbor]

/-- The angular parametrization covers exactly the two unit spheres' common circle. -/
theorem range_contactCircle (x : Space) (U : FrameGroup) :
    range (contactCircle x U) = sphere x 1 ∩ sphere (x + (rotate U northPole : Space)) 1 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    exact contactCircle_distances x U t
  · intro z hz
    let v : UnitSphere := ⟨z - x, mem_sphere_zero_iff_norm.mpr (dist_eq_norm z x ▸ hz.1)⟩
    have he : x + (v : Space) = z := by dsimp [v]; abel
    let w := rotate U⁻¹ v
    have hw : rotate U w = v := by rw [show w = rotate U⁻¹ v from rfl, ← rotate_mul, mul_inv_cancel]; rfl
    have hdist : dist northPole w = 1 := by
      rw [← dist_rotate U, hw, dist_comm]
      change dist (v : Space) (rotate U northPole : Space) = 1
      rw [← dist_add_left x, he]
      exact hz.2
    have H := sphere_dist_sq northPole w
    rw [hdist, inner_north] at H
    have hheight : (w : Space) 2 = 1 / 2 := by linarith
    have hlat : neighborCircle (longitude w) = w := by
      apply Subtype.ext
      change latitude (1 / 2) (longitude w) = (w : Space)
      rw [← hheight, latitude_height_longitude]
    exact ⟨longitude w, by rw [contactCircle, hlat, hw, he]⟩

/-- Each meeting point of four color closures is the endpoint of a segment
with a positive-length same-color contact. Almost-everywhere coverage of each common-neighbor circle at that point suffices. -/
theorem positive_circle_contact_at_ae (A : Fin 9 → Set Space)
    (hA : ∀ i, MeasurableSet (A i)) (hdis : Pairwise (Function.onFun Disjoint A))
    (hind : ∀ i, ∀ z ∈ A i, ∀ w ∈ A i, dist z w ≠ 1)
    (x : Space) (I : Finset (Fin 9)) (hI : I.card = 4) (hx : ∀ i ∈ I, x ∈ closure (A i))
    (hcov : ∀ U, ∀ᵐ t : AngularCircle ∂volume, ∃ i, contactCircle x U t ∈ A i) :
    ∃ (U : FrameGroup) (i : Fin 9),
      (x ∈ closure (A i) ∨ x + (rotate U northPole : Space) ∈ closure (A i)) ∧
      0 < volume ((contactCircle x U) ⁻¹' A i) := by
  classical
  by_contra hn
  have null (U : FrameGroup) (i : Fin 9)
      (hi : x ∈ closure (A i) ∨ x + (rotate U northPole : Space) ∈ closure (A i)) :
      volume ((contactCircle x U) ⁻¹' A i) = 0 :=
    nonpos_iff_eq_zero.mp (not_lt.mp fun hp => hn ⟨U, i, hi, hp⟩)
  let f (u : UnitSphere) : Space := x + (u : Space)
  have hf : Continuous f := continuous_const.add continuous_subtype_val
  let E := (⋃ i, A i)ᶜ
  have holes : surface (f ⁻¹' E) = 0 := by
    apply surface_null_of_rotated_traces volume measurable_neighborCircle
      ((MeasurableSet.iUnion hA).compl.preimage hf.measurable)
    apply Eventually.of_forall
    intro U
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hcov U] with t ht
    obtain ⟨i, hi⟩ := ht
    exact fun h => h (mem_iUnion.mpr ⟨i, hi⟩)
  have sphereCover : ∀ᵐ u ∂surface, ∃ i, f u ∈ A i := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp holes] with u hu
    exact mem_iUnion.mp (not_not.mp hu)
  have hnull (i) (hi : i ∈ I) : surface (f ⁻¹' A i) = 0 := by
    apply surface_null_of_rotated_traces volume measurable_neighborCircle ((hA i).preimage hf.measurable)
    exact .of_forall fun U => null U i (Or.inl (hx i hi))
  let D := Finset.univ \ I
  have hD : D.card = 5 := by simp [D, Finset.card_sdiff_of_subset (Finset.subset_univ _), hI]
  let e : Fin 5 ≃ D := Fintype.equivOfCardEq (by simpa using hD.symm)
  let B : SpherePalette 5 :=
    { carrier := fun j => f ⁻¹' A (e j).val
      measurable := fun j => (hA _).preimage hf.measurable
      disjoint := fun _ _ hij => (hdis (fun he => hij (e.injective (Subtype.ext he)))).preimage _
      independent := fun j u hu v hv hd => hind _ _ hu _ hv (by
        change dist (x + (u : Space)) (x + (v : Space)) = 1
        rw [dist_add_left]
        exact hd)
      cover := by
        filter_upwards [sphereCover, ae_all_iff.mpr (fun i : I =>
          measure_eq_zero_iff_ae_notMem.mp (hnull _ i.prop))] with u huCov hu
        obtain ⟨i, hi⟩ := huCov
        have hmem : i ∈ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hI => hu ⟨_, hI⟩ hi⟩
        exact ⟨e.symm ⟨i, hmem⟩, by simpa using hi⟩ }
  obtain ⟨u, s, hs, hy⟩ := three_spherical_closures B
  let J := s.image (fun j => (e j).val)
  have hinj : Function.Injective (fun j => (e j).val) := Subtype.val_injective.comp e.injective
  have hJcard : J.card = 3 := (Finset.card_image_of_injective s hinj).trans hs
  have hJ (i) (hi : i ∈ J) : f u ∈ closure (A i) := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact (closure_mono (image_preimage_subset f _)) (mem_closure_image hf.continuousAt (hy j hj))
  have hdIJ : Disjoint I J := Finset.disjoint_left.mpr fun i hi hj => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hj
    exact (Finset.mem_sdiff.mp (e j).prop).2 hi
  let L := Finset.univ \ (I ∪ J)
  have hL : L.card = 2 := by
    simp [L, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_union_of_disjoint hdIJ, hI, hJcard]
  obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp hL
  obtain ⟨U, hU⟩ := exists_rotate northPole u
  let p := contactCircle x U
  have pm : Measurable p :=
    hf.measurable.comp ((measurePreserving_rotate U).measurable.comp measurable_neighborCircle)
  have almost (i) (hi : i ∈ I ∪ J) : volume (p ⁻¹' A i) = 0 := by
    apply null
    rcases Finset.mem_union.mp hi with hi | hi
    · exact Or.inl (hx i hi)
    · exact Or.inr (by rw [hU]; exact hJ i hi)
  have cover : ∀ᵐ t ∂volume, t ∈ p ⁻¹' A a ∨ t ∈ p ⁻¹' A b := by
    filter_upwards [hcov U, ae_all_iff.mpr (fun i : (I ∪ J : Finset (Fin 9)) =>
      measure_eq_zero_iff_ae_notMem.mp (almost _ i.prop))] with t htCov ht
    obtain ⟨i, hi⟩ := htCov
    have hmem : i ∈ L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hIJ => ht ⟨_, hIJ⟩ hi⟩
    rw [hab, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact Or.inl hi
    · exact Or.inr hi
  obtain ⟨t, ht⟩ := neighbor_circle_monochromatic ((hA a).preimage pm).nullMeasurableSet cover
  have unit : dist (p t) (p (t + (neighborAngle : AngularCircle))) = 1 := by
    change dist (x + _) (x + _) = 1
    rw [dist_add_left]
    change dist (rotate U (neighborCircle t)) (rotate U (neighborCircle _)) = 1
    rw [dist_rotate, dist_neighbor_step]
  rcases ht with ⟨ht, ht'⟩ | ⟨ht, ht'⟩ <;> exact hind _ _ ht _ ht' unit

/-- Each meeting point of four color closures is the endpoint of a segment
with a positive-length same-color contact. Coverage is needed only on its unit sphere. -/
theorem positive_circle_contact_at (A : Fin 9 → Set Space)
    (hA : ∀ i, MeasurableSet (A i)) (hdis : Pairwise (Function.onFun Disjoint A))
    (hind : ∀ i, ∀ z ∈ A i, ∀ w ∈ A i, dist z w ≠ 1)
    (x : Space) (I : Finset (Fin 9)) (hI : I.card = 4) (hx : ∀ i ∈ I, x ∈ closure (A i))
    (hcov : ∀ u : UnitSphere, ∃ i, x + (u : Space) ∈ A i) :
    ∃ (U : FrameGroup) (i : Fin 9),
      (x ∈ closure (A i) ∨ x + (rotate U northPole : Space) ∈ closure (A i)) ∧
      0 < volume ((contactCircle x U) ⁻¹' A i) := by
  exact positive_circle_contact_at_ae A hA hdis hind x I hI hx
    (fun U => .of_forall fun t => hcov (rotate U (neighborCircle t)))

/-- Nine disjoint Borel independent sets covering the closed unit neighborhood
of a unit cube force a positive-length circle contact based in that cube. -/
theorem positive_circle_contact_in_unit_cube (a : Space) (A : Fin 9 → Set Space)
    (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (hi : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1)
    (cover : ∀ z ∈ cthickening 1 (closedUnitCube a), ∃ i, z ∈ A i) :
    ∃ x ∈ closedUnitCube a, ∃ (U : FrameGroup) (i : Fin 9),
      (x ∈ closure (A i) ∨ x + (rotate U northPole : Space) ∈ closure (A i)) ∧
      0 < volume ((contactCircle x U) ⁻¹' A i) := by
  obtain ⟨x, hx, I, hI, hcl⟩ := four_spatial_closures_in_cube a A hm hd hi (.of_forall cover)
  refine ⟨x, hx, positive_circle_contact_at A hm hd hi x I hI hcl (fun u => cover _ ?_)⟩
  apply closedBall_subset_cthickening hx 1
  simp [Metric.mem_closedBall]

/-- Nine independent classes with angularly null same-color contact leave a gap.
Either it has positive spatial volume, or it occupies positive length on a
single common-neighbor circle based in the prescribed unit cube. -/
theorem volume_or_circle_gap_of_nine (a : Space) (A : Fin 9 → Set Space)
    (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (hi : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1)
    (thin : ∀ x ∈ closedUnitCube a, ∀ U i,
      (x ∈ closure (A i) ∨ x + (rotate U northPole : Space) ∈ closure (A i)) →
      volume ((contactCircle x U) ⁻¹' A i) = 0) :
    let H := cthickening 1 (closedUnitCube a) \ ⋃ i, A i
    0 < volume H ∨ ∃ x ∈ closedUnitCube a, ∃ U, 0 < volume ((contactCircle x U) ⁻¹' H) := by
  classical
  let H := cthickening 1 (closedUnitCube a) \ ⋃ i, A i
  change 0 < volume H ∨ _
  by_cases hv : 0 < volume H
  · exact Or.inl hv
  right
  by_contra hn
  have hvol : ∀ᵐ z ∂volume, z ∈ cthickening 1 (closedUnitCube a) → ∃ i, z ∈ A i := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (nonpos_iff_eq_zero.mp (not_lt.mp hv))] with z hz
    intro hD
    exact mem_iUnion.mp (by_contra fun h => hz ⟨hD, h⟩)
  obtain ⟨x, hx, I, hI, hcl⟩ := four_spatial_closures_in_cube a A hm hd hi hvol
  have hc (U : FrameGroup) : ∀ᵐ t : AngularCircle ∂volume, ∃ i, contactCircle x U t ∈ A i := by
    have hzero : volume ((contactCircle x U) ⁻¹' H) = 0 :=
      nonpos_iff_eq_zero.mp (not_lt.mp fun hp => hn ⟨x, hx, U, hp⟩)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with t ht
    have hin : contactCircle x U t ∈ cthickening 1 (closedUnitCube a) :=
      closedBall_subset_cthickening hx 1 (contactCircle_distances x U t).1.le
    exact mem_iUnion.mp (by_contra fun h => ht ⟨hin, h⟩)
  obtain ⟨U, i, hcl', hpos⟩ := positive_circle_contact_at_ae A hm hd hi x I hI hcl hc
  exact hpos.ne' (thin x hx U i hcl')

/-- Even on the closed unit neighborhood of a single unit cube, an angularly
null contact condition at the segments based in the cube forces ten labels. -/
theorem ten_le_of_null_contacts_in_unit_cube {k : ℕ} (a : Space) (A : Fin k → Set Space)
    (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (hi : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1)
    (cover : ∀ z ∈ cthickening 1 (closedUnitCube a), ∃ i, z ∈ A i)
    (thin : ∀ x ∈ closedUnitCube a, ∀ U i,
      (x ∈ closure (A i) ∨ x + (rotate U northPole : Space) ∈ closure (A i)) →
      volume ((contactCircle x U) ⁻¹' A i) = 0) : 10 ≤ k := by
  by_contra! hsmall
  have hk : k ≤ 9 := by omega
  let B (i : Fin 9) := if h : i.val < k then A ⟨i.val, h⟩ else ∅
  have hB (i : Fin 9) : MeasurableSet (B i) := by
    by_cases h : i.val < k <;> simp [B, h, hm]
  have hdB : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    change Disjoint (B i) (B j)
    by_cases h : i.val < k
    · by_cases h' : j.val < k
      · simpa only [B, dite_eq_left h, dite_eq_left h'] using
          (@hd ⟨i.val, h⟩ ⟨j.val, h'⟩ (fun he => hij (Fin.ext (congrArg (fun z : Fin k => z.val) he))))
      · simp [B, h']
    · simp [B, h]
  have hiB (i : Fin 9) : ∀ x ∈ B i, ∀ y ∈ B i, dist x y ≠ 1 := by
    by_cases h : i.val < k
    · simpa [B, h] using hi ⟨i.val, h⟩
    · simp [B, h]
  have hcov (z) (hz : z ∈ cthickening 1 (closedUnitCube a)) : ∃ i, z ∈ B i := by
    obtain ⟨i, hi⟩ := cover z hz
    exact ⟨Fin.castLE hk i, by simpa [B, i.isLt] using hi⟩
  obtain ⟨x, hx, U, i, hcl, hpos⟩ := positive_circle_contact_in_unit_cube a B hB hdB hiB hcov
  by_cases h : i.val < k
  · simp only [B, dite_eq_left h] at hcl hpos
    exact hpos.ne' (thin x hx U ⟨i.val, h⟩ hcl)
  · simp [B, h] at hpos

/-- Some color whose closure contains an endpoint of a unit segment occupies
positive angular measure on its circle of common unit neighbors. -/
theorem positive_circle_contact_of_nine (c : Space → Fin 9) (hm : Measurable c) (hc : Proper c) :
    ∃ (x : Space) (U : FrameGroup) (i : Fin 9),
      (x ∈ closure (c ⁻¹' {i}) ∨ x + (rotate U northPole : Space) ∈ closure (c ⁻¹' {i})) ∧
      0 < volume ((contactCircle x U) ⁻¹' (c ⁻¹' {i})) := by
  obtain ⟨x, _, h⟩ := positive_circle_contact_in_unit_cube 0 (fun i => c ⁻¹' {i})
    (fun i => hm (measurableSet_singleton i))
    (fun _ _ hij => (Set.disjoint_singleton.mpr hij).preimage _)
    (fun _ x hx y hy d => hc x y d (hx.trans hy.symm)) (fun z _ => ⟨c z, rfl⟩)
  exact ⟨x, h⟩

/-- A Borel proper coloring with angularly null same-color contact at every
closure endpoint needs at least ten colors. -/
theorem ten_le_of_null_circle_contacts {k : ℕ} (c : Space → Fin k)
    (hm : Measurable c) (hc : Proper c)
    (thin : ∀ x U i,
      (x ∈ closure (c ⁻¹' {i}) ∨ x + (rotate U northPole : Space) ∈ closure (c ⁻¹' {i})) →
      volume ((contactCircle x U) ⁻¹' (c ⁻¹' {i})) = 0) : 10 ≤ k := by
  exact ten_le_of_null_contacts_in_unit_cube 0 (fun i => c ⁻¹' {i})
    (fun i => hm (measurableSet_singleton i))
    (fun _ _ hij => (Set.disjoint_singleton.mpr hij).preimage _)
    (fun _ x hx y hy d => hc x y d (hx.trans hy.symm)) (fun z _ => ⟨c z, rfl⟩)
    (fun x _ => thin x)

private theorem angular_countable_null {S : Set AngularCircle} (h : S.Countable) :
    volume S = 0 := by
  let T := 2*Real.pi
  let g (t : AngularCircle) : ℝ := (AddCircle.equivIoc T 0 t).val
  have law : MeasurePreserving g volume (volume.restrict (Ioc 0 (0+T))) :=
    (measurePreserving_subtype_coe measurableSet_Ioc).comp (AddCircle.measurePreserving_equivIoc T)
  exact measure_mono_null (subset_preimage_image g S)
    (law.quasiMeasurePreserving.preimage_null ((h.image g).measure_zero _))

theorem contactCircle_injective (x : Space) (U : FrameGroup) : Function.Injective (contactCircle x U) := by
  have injN : Function.Injective neighborCircle := fun a b he =>
    latitude_injective_at (by norm_num : (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1) (congrArg Subtype.val he)
  have injR : Function.Injective (rotate U) := (show Isometry (rotate U) from fun a b => by
    rw [edist_dist, edist_dist, dist_rotate]).injective
  intro a b hab
  exact injN (injR (Subtype.ext (add_left_cancel hab)))

/-- A countable spherical trace has zero angular measure on a contact circle lying on that sphere. -/
theorem null_trace_of_countable_contacts {A : Set Space} {x z : Space} {U : FrameGroup}
    (hz : ∀ t, dist (contactCircle x U t) z = 1) (hcnt : (A ∩ sphere z 1).Countable) :
    volume ((contactCircle x U) ⁻¹' A) = 0 := by
  apply angular_countable_null
  apply (hcnt.preimage (contactCircle_injective x U)).mono
  intro t ht
  exact ⟨ht, hz t⟩

/-- Deleting any countable set of points from the domain still forces a
positive-length contact for nine disjoint Borel independent classes. -/
theorem positive_circle_contact_off_countable (a : Space) (A : Fin 9 → Set Space)
    (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (hi : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1)
    (holes : (cthickening 1 (closedUnitCube a) \ ⋃ i, A i).Countable) :
    ∃ x ∈ closedUnitCube a, ∃ (U : FrameGroup) (i : Fin 9),
      (x ∈ closure (A i) ∨ x + (rotate U northPole : Space) ∈ closure (A i)) ∧
      0 < volume ((contactCircle x U) ⁻¹' A i) := by
  by_contra hn
  have thin x (hx : x ∈ closedUnitCube a) U i
      (hcl : x ∈ closure (A i) ∨ x + (rotate U northPole : Space) ∈ closure (A i)) :
      volume ((contactCircle x U) ⁻¹' A i) = 0 :=
    nonpos_iff_eq_zero.mp (not_lt.mp fun hp => hn ⟨x, hx, U, i, hcl, hp⟩)
  rcases volume_or_circle_gap_of_nine a A hm hd hi thin with hv | ⟨x, _, U, hU⟩
  · exact hv.ne' (holes.measure_zero volume)
  · exact hU.ne' (angular_countable_null (holes.preimage (contactCircle_injective x U)))

/-- Nine Borel colors force an uncountable set of same-color contacts with a
unit sphere whose center lies in that color's closure. -/
theorem uncountable_contact_of_nine (c : Space → Fin 9) (hm : Measurable c) (hc : Proper c) :
    ∃ (i : Fin 9) (x : Space), x ∈ closure {z | c z = i} ∧
      ¬ (({z | c z = i} : Set Space) ∩ sphere x 1).Countable := by
  obtain ⟨x, U, i, hcl, hpos⟩ := positive_circle_contact_of_nine c hm hc
  have unct (z : Space) (hz : ∀ t, dist (contactCircle x U t) z = 1) :
      ¬ (({v | c v = i} : Set Space) ∩ sphere z 1).Countable :=
    fun h => hpos.ne' (null_trace_of_countable_contacts hz h)
  rcases hcl with hx | hy
  · exact ⟨i, x, hx, unct _ (fun t => (contactCircle_distances x U t).1)⟩
  · exact ⟨i, _, hy, unct _ (fun t => (contactCircle_distances x U t).2)⟩

end
end Lemmata.ThreeSpaceColorBounds.Contacts
