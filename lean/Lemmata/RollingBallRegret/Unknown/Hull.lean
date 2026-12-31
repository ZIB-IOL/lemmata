module

public import Lemmata.RollingBallRegret.Unknown.Statement
public import Lemmata.RollingBallRegret.FiniteOracle
public import Mathlib.Tactic

/-! Shrinking a consistent body around a finite record, without changing its replies. -/

@[expose] public section
namespace Lemmata.RollingBallRegret
open scoped Pointwise RealInnerProductSpace
variable {n : ℕ} {a : Space n} {D r b : ℝ}

/-- The same body admits every smaller nonnegative radius, including zero. -/
def Body.reduceRadius (C : Body a D r) (_hb : 0 ≤ b) (hbr : b ≤ r) : Body a D b where
  carrier := C.carrier
  compact := C.compact
  convex := C.convex
  anchor_mem := C.anchor_mem
  diameter := C.diameter
  rolling := by
    intro z hz v hv hmax u hu
    have h : ‖(r - b) • v + u‖ ≤ r := by
      apply (norm_add_le ..).trans
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hbr), hv]
      linarith
    have he : z - b • v + u = z - r • v + ((r - b) • v + u) := by
      rw [sub_smul]
      abel
    rw [he]
    exact C.rolling _ hz v hv hmax _ h

/-- Decreasing the radius does not require changing any oracle answers. -/
def Oracle.reduceRadius {C : Body a D r} (O : Oracle C) (hb : 0 ≤ b) (hbr : b ≤ r) :
    Oracle (C.reduceRadius hb hbr) :=
  ⟨O.answer, O.feasible, O.minimizes, O.at_zero⟩

/-- Copy the answers on the finitely many recorded directions. Measurability
of the fallback suffices even if the original selector was arbitrary. -/
theorem Oracle.exists_restriction {ι : Type*} [Finite ι] {C : Body a D r} (O : Oracle C)
    {B : Body a D b} (hsub : B.carrier ⊆ C.carrier) (F : Oracle B) (hm : Measurable F.answer)
    (q : ι → Space n) (hq : ∀ i, O.answer (q i) ∈ B.carrier) :
    ∃ G : Oracle B, Measurable G.answer ∧ ∀ i, G.answer (q i) = O.answer (q i) := by
  classical
  let f := fun d => if d ∈ Set.range q then O.answer d else F.answer d
  have hf : Measurable f := by
    apply hm.measurable_of_countable_ne
    apply (Set.finite_range q).countable.mono
    intro d hd
    by_contra hn
    exact hd (ite_eq_right hn).symm
  refine ⟨⟨f, ?_, ?_, ?_⟩, hf, fun i => ite_eq_left (Set.mem_range_self i)⟩
  · intro d
    unfold f
    split
    · rename_i h
      obtain ⟨i, rfl⟩ := h
      exact hq i
    · exact F.feasible d
  · intro d u hu
    unfold f
    split
    · exact O.minimizes d u (hsub hu)
    · exact F.minimizes d u hu
  · simp [f, O.at_zero, F.at_zero]

/-- A positive dimension forces the familiar diameter constraint. -/
theorem Body.twice_radius_le (C : Body a D r) (hn : 0 < n) (hr : 0 ≤ r) : 2 * r ≤ D := by
  have hd : Metric.diam C.carrier ≤ D := by
    have hD : 0 ≤ D := by simpa using C.diameter a C.anchor_mem a C.anchor_mem
    exact Metric.diam_le_of_forall_dist_le hD fun x hx y hy => by
      rw [dist_eq_norm]
      exact C.diameter x hx y hy
  have h := Metric.diam_nonneg (s := C.core)
  rw [C.diam_core_eq hn hr] at h
  exact (sub_nonneg.mp h).trans hd

namespace Unknown
variable {ι : Type*} {q y : ι → Space n}

theorem hull_subset {C : Body a D r} (O : Oracle C) (h : ∀ i, O.answer (q i) = y i) :
    hull a y ⊆ C.carrier := by
  apply convexHull_min _ C.convex
  rintro x (rfl | ⟨i, rfl⟩)
  · exact C.anchor_mem
  · rw [← h i]
    exact O.feasible _

theorem hull_subset_certifiedSet (a : Space n) (D : ℝ) (q y : ι → Space n) :
    hull a y ⊆ certifiedSet a D q y :=
  fun _ hx _ _ _ O h => hull_subset O h hx

/-- Choose one radius-`b` ball inside the body through each generator, including
the anchor. The convex hull of these centers is still in the core. -/
theorem finite_centers (C : Body a D b) (hn : 0 < n) (hb : 0 ≤ b)
    {S : Set (Space n)} (hf : S.Finite) (hs : S ⊆ C.carrier) :
    ∃ P : Set (Space n), P.Finite ∧ convexHull ℝ P ⊆ C.core ∧
      S ⊆ convexHull ℝ P + Metric.closedBall 0 b ∧
      convexHull ℝ P ⊆ convexHull ℝ S + Metric.closedBall 0 b := by
  choose c hc hnear using fun x : S =>
    C.exists_core_near C.oracle_nonempty.some hn hb (hs x.property)
  let := hf.to_subtype
  refine ⟨Set.range c, Set.finite_range _, convexHull_min (Set.range_subset_iff.mpr hc)
    C.core_convex, ?_, ?_⟩
  · intro x hx
    let i : S := ⟨x, hx⟩
    exact ⟨c i, subset_convexHull ℝ _ ⟨i, rfl⟩, x - c i,
      by simpa [Metric.mem_closedBall] using hnear i, by change c i + (x - c i) = x; abel⟩
  · apply convexHull_min _ ((convex_convexHull ℝ S).add (convex_closedBall _ _))
    rintro _ ⟨i, rfl⟩
    exact ⟨i.val, subset_convexHull ℝ _ i.property, c i - i.val,
      by simpa [Metric.mem_closedBall, norm_sub_rev (c i)] using hnear i,
      by change i.val + (c i - i.val) = c i; abel⟩

/-- For *each* smaller positive radius there is a rounded finite hull inside
the original body realizing the record. The diameter bound and anchor are the
original ones. The centers are at most `b` from the observed hull. -/
theorem rounded_record [Finite ι] {C : Body a D r} (O : Oracle C)
    (h : ∀ i, O.answer (q i) = y i) (hb : 0 < b) (hbr : b ≤ r) :
    ∃ (B : Body a D b) (F : Oracle B) (P : Set (Space n)),
      Measurable F.answer ∧ (∀ i, F.answer (q i) = y i) ∧ B.carrier ⊆ C.carrier ∧
      P.Finite ∧ P.Nonempty ∧ B.carrier = convexHull ℝ P + Metric.closedBall 0 b ∧
      convexHull ℝ P ⊆ hull a y + Metric.closedBall 0 b := by
  let S := insert a (Set.range y)
  have ha : a ∈ S := Set.mem_insert _ _
  have hf : S.Finite := (Set.finite_range y).insert a
  let R := C.reduceRadius hb.le hbr
  have hs : S ⊆ C.carrier := (subset_convexHull ℝ S).trans (hull_subset O h)
  by_cases hn : 0 < n
  · obtain ⟨P, hp, hk, hcover, hnear⟩ := finite_centers R hn hb.le hf hs
    have width : ∀ x ∈ convexHull ℝ P, ∀ z ∈ convexHull ℝ P, ‖x - z‖ ≤ D - 2 * b :=
      fun _ hx _ hz => R.core_width hb.le (R.twice_radius_le hn hb.le) (hk hx) (hk hz)
    let B := Body.parallel _ (hp.isCompact_convexHull ℝ) (convex_convexHull ℝ P)
      hb.le width (hcover ha)
    have hsub : B.carrier ⊆ C.carrier := by
      rintro _ ⟨x, hx, u, hu, rfl⟩
      exact hk hx u (by simpa [Metric.mem_closedBall] using hu)
    have hne : P.Nonempty := by
      by_contra he
      simp [Set.not_nonempty_iff_eq_empty.mp he] at hcover
      rw [hcover] at ha
      exact ha
    obtain ⟨p, hpP⟩ := hne
    let V := hp.toFinset.toList
    have mem (x : Space n) : x ∈ p :: V ↔ x ∈ P := by
      simp [V]
      exact fun he => he.symm ▸ hpP
    let F : Oracle B := Body.parallelOracle _ _ _ width (hcover ha)
      (fun d => Hull.select d p V)
      (fun d => subset_convexHull ℝ _ ((mem _).mp (Hull.select_mem d p V)))
      (fun d => Hull.support_hull fun x hx => Hull.select_min d p V x ((mem x).mpr hx))
    have hm : Measurable F.answer :=
      measurable_parallelSelector _ _ (Hull.measurable_select _ measurable_const V)
    obtain ⟨G, hG, he⟩ := O.exists_restriction hsub F hm q (fun i => by
      rw [h i]
      exact hcover (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
    exact ⟨B, G, P, hG, fun i => (he i).trans (h i), hsub, hp, ⟨p, hpP⟩, rfl, hnear⟩
  · have hn0 : n = 0 := by omega
    subst n
    have hall (x : Space 0) : x ∈ hull a y + Metric.closedBall 0 b :=
      ⟨a, subset_convexHull ℝ _ ha, 0, by simpa using hb.le, Subsingleton.elim _ _⟩
    have hm : Measurable O.answer := by
      rw [show O.answer = fun _ => a from funext fun _ => Subsingleton.elim _ _]
      exact measurable_const
    refine ⟨R, O.reduceRadius hb.le hbr, S, hm, h, Set.Subset.rfl, hf, ⟨a, ha⟩, ?_,
      fun x _ => hall x⟩
    ext x
    exact ⟨fun _ => hall x, fun _ => by rw [Subsingleton.elim x a]; exact R.anchor_mem⟩

/-- The rounded body stays within `2b` of the observed hull. -/
theorem small_consistent_body [Finite ι] {C : Body a D r} (O : Oracle C)
    (h : ∀ i, O.answer (q i) = y i) (hb : 0 < b) (hbr : b ≤ r) :
    ∃ (B : Body a D b) (F : Oracle B), Measurable F.answer ∧ (∀ i, F.answer (q i) = y i) ∧
      B.carrier ⊆ C.carrier ∧ B.carrier ⊆ hull a y + Metric.closedBall 0 (2 * b) := by
  obtain ⟨B, F, P, hm, hF, hsub, _, _, hB, hnear⟩ := rounded_record O h hb hbr
  refine ⟨B, F, hm, hF, hsub, ?_⟩
  rw [hB]
  rintro _ ⟨z, hz, v, hv, rfl⟩
  obtain ⟨x, hx, u, hu, rfl⟩ := hnear hz
  refine ⟨x, hx, u + v, ?_, (add_assoc ..).symm⟩
  simp only [Metric.mem_closedBall, dist_zero_right] at hu hv ⊢
  exact (norm_add_le ..).trans (by linarith)

theorem mem_hull_of_measurable_selectors [Finite ι] (hr : 0 < r) {C : Body a D r} (O : Oracle C)
    (h : ∀ i, O.answer (q i) = y i) {x : Space n}
    (hx : ∀ b : ℝ, 0 < b → ∀ (B : Body a D b) (F : Oracle B), Measurable F.answer →
      (∀ i, F.answer (q i) = y i) → x ∈ B.carrier) : x ∈ hull a y := by
  have hclosed : IsClosed (hull a y) := ((Set.finite_range y).insert a).isClosed_convexHull ℝ
  rw [← hclosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  let b := min r (ε / 3)
  have hb : 0 < b := lt_min hr (by positivity)
  obtain ⟨B, F, hm, hF, _, hnear⟩ := small_consistent_body O h hb (min_le_left ..)
  obtain ⟨z, hz, u, hu, rfl⟩ := hnear (hx b hb B F hm hF)
  refine ⟨z, hz, ?_⟩
  change dist (z + u) z < ε
  simp only [Metric.mem_closedBall, dist_zero_right] at hu
  rw [dist_eq_norm, add_sub_cancel_left]
  have : b ≤ ε / 3 := min_le_right ..
  linarith

theorem certifiedSet_subset_hull [Finite ι] (hr : 0 < r) {C : Body a D r} (O : Oracle C)
    (h : ∀ i, O.answer (q i) = y i) : certifiedSet a D q y ⊆ hull a y :=
  fun _ hx => mem_hull_of_measurable_selectors hr O h fun b hb B F _ => hx b hb B F

/-- Both inclusions hold for any finite realizable transcript. -/
theorem hull_certification : HullCertification := by
  intro n a D r ι _ q y hr C O h
  exact Set.Subset.antisymm (certifiedSet_subset_hull hr O h) (hull_subset_certifiedSet ..)

end Unknown
end Lemmata.RollingBallRegret
