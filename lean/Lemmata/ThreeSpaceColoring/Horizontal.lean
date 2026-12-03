module

public import Lemmata.ThreeSpaceColoring.ColorClasses
public import Lemmata.ThreeSpaceColoring.Components
public import Lemmata.ThreeSpaceColoring.Oscillation
public import Lemmata.ThreeSpaceColoring.PlanarCover

/-! # Three significant colors on every horizontal section -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory Metric Set Filter
open scoped Topology

/-- Identify a horizontal plane with the complex plane. -/
@[expose] noncomputable def horizontal (t : ℝ) (z : ℂ) : Space :=
  WithLp.toLp 2 ![z.re, z.im, t]

@[simp] theorem horizontal_height (t : ℝ) (z : ℂ) : horizontal t z 2 = t := rfl

theorem isometry_horizontal (t : ℝ) : Isometry (horizontal t) := by
  apply Isometry.of_dist_eq
  intro z w
  rw [EuclideanSpace.dist_eq, dist_eq_norm, Complex.norm_def]
  simp [horizontal, Fin.sum_univ_succ, Real.dist_eq, Complex.normSq_apply, sq, abs_mul_abs_self]

theorem continuous_horizontal : Continuous (fun q : ℝ × ℂ => horizontal q.1 q.2) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp [Matrix.cons_val] <;> fun_prop

/-- A compact cylinder large enough to contain all the connected sets used in
the diameter argument. -/
@[expose] def cylinder : Set Space :=
  (fun q : ℝ × ℂ => horizontal q.1 q.2) '' (Icc 0 1 ×ˢ closedBall 0 6)

theorem isCompact_cylinder : IsCompact cylinder :=
  (isCompact_Icc.prod (isCompact_closedBall _ _)).image continuous_horizontal

/-- Component refinement of a finite-color open cover. The cover obstruction
forces three *different labels* on a common point of the radius-five disk. -/
theorem exists_triple_of_small_components {k : ℕ} (U : Fin k → Set ℂ)
    (ho : ∀ i, IsOpen (U i)) (hcov : ∀ z ∈ closedBall 0 5, ∃ i, z ∈ U i)
    (hdiam : ∀ i z, ∀ x ∈ connectedComponentIn (U i) z,
      ∀ y ∈ connectedComponentIn (U i) z, dist x y ≤ 2) :
    ∃ z ∈ closedBall (0 : ℂ) 5, ∃ i j l, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
      z ∈ U i ∧ z ∈ U j ∧ z ∈ U l := by
  classical
  by_contra! h
  let Q : Set ℂ := closedBall 0 5
  let I := (i : Fin k) × {s : Set ℂ // ∃ z, s = connectedComponentIn (U i) z}
  let V (a : I) := (Subtype.val : Q → ℂ) ⁻¹' a.2.val
  have heq {a b : I} {w : Q} (hwa : w ∈ V a) (hwb : w ∈ V b) (hi : a.1 = b.1) :
      a = b := by
    rcases a with ⟨i, s, x, rfl⟩
    rcases b with ⟨j, t, y, rfl⟩
    change i = j at hi
    subst j
    change w.val ∈ connectedComponentIn (U i) x at hwa
    change w.val ∈ connectedComponentIn (U i) y at hwb
    have e := (connectedComponentIn_eq hwa).trans (connectedComponentIn_eq hwb).symm
    congr 2
  have hmem {a : I} {w : Q} (hw : w ∈ V a) : w.val ∈ U a.1 := by
    obtain ⟨z, hz⟩ := a.2.property
    change w.val ∈ a.2.val at hw
    rw [hz] at hw
    exact connectedComponentIn_subset _ _ hw
  apply compact_open_cover_impossible ball_subset_closedBall (isCompact_closedBall _ _) V
  · intro a
    obtain ⟨z, hz⟩ := a.2.property
    apply continuous_subtype_val.isOpen_preimage
    rw [hz]
    exact (ho a.1).connectedComponentIn
  · intro z
    obtain ⟨i, hi⟩ := hcov z z.property
    exact ⟨⟨i, ⟨_, z, rfl⟩⟩, mem_connectedComponentIn hi⟩
  · intro w a b c ha hb hc
    by_contra! hne
    exact h w.val w.property a.1 b.1 c.1 (fun e => hne.1 (heq ha hb e))
      (fun e => hne.2.1 (heq ha hc e)) (fun e => hne.2.2 (heq hb hc e))
      (hmem ha) (hmem hb) (hmem hc)
  · intro a x hx y hy
    obtain ⟨z, hz⟩ := a.2.property
    change x.val ∈ a.2.val at hx
    change y.val ∈ a.2.val at hy
    rw [hz] at hx hy
    simpa only [dist_eq_norm] using hdiam a.1 z _ hx _ hy

/-- A point with three distinct color densities above the threshold. -/
@[expose] def tripleOverlap {k : ℕ} (C : ColorClasses k) (r α : ℝ) : Set Space :=
  {x | ∃ i j l, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ α < ballDensity (C.carrier i) r x ∧
    α < ballDensity (C.carrier j) r x ∧ α < ballDensity (C.carrier l) r x}

/-- Every horizontal disk in the slab has a triple overlap, uniformly over the
heights once the averaging scale is small enough. -/
theorem eventually_triple_on_every_disk (C : ColorClasses 7) {α : ℝ}
    (hα : 0 < α) (hα' : α < 1 / 7) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0)) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ∃ z ∈ closedBall (0 : ℂ) 5,
      horizontal t z ∈ tripleOverlap C (r n) α := by
  have hevery (i : Fin 7) := eventually_small_connected_sets (C.measurable i)
    (C.independent i) isCompact_cylinder hα hr
  filter_upwards [eventually_all.mpr hevery, (tendsto_nhdsWithin_iff.mp hr).2] with n hn hrn
  intro t ht
  let f := horizontal t
  let U (i : Fin 7) := ball (0 : ℂ) 6 ∩ {z | α < ballDensity (C.carrier i) (r n) (f z)}
  have ho (i : Fin 7) : IsOpen (U i) := isOpen_ball.inter
    (isOpen_lt continuous_const ((continuous_ballDensity _ hrn).comp (isometry_horizontal t).continuous))
  have hcov (z : ℂ) (hz : z ∈ closedBall 0 5) : ∃ i, z ∈ U i := by
    have hex : ∃ i, α < ballDensity (C.carrier i) (r n) (f z) := by
      by_contra! h
      have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
      rw [C.sum_ballDensity _ hrn] at hh
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
      norm_num at hh
      linarith
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, closedBall_subset_ball (by norm_num : (5 : ℝ) < 6) hz, hi⟩
  have hdiam (i : Fin 7) (w : ℂ) := hn i (f '' connectedComponentIn (U i) w)
  have hd (i : Fin 7) (w : ℂ) : ∀ x ∈ connectedComponentIn (U i) w,
      ∀ y ∈ connectedComponentIn (U i) w, dist x y ≤ 2 := by
    have hsub := connectedComponentIn_subset (U i) w
    have hsmall := hdiam i w (by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨(t,v), ⟨ht, ball_subset_closedBall (hsub hv).1⟩, rfl⟩)
      ((isPreconnected_connectedComponentIn).image f (isometry_horizontal t).continuous.continuousOn)
      (by rintro _ ⟨v, hv, rfl⟩; exact (hsub hv).2)
    intro x hx y hy
    simpa [f, (isometry_horizontal t).dist_eq] using
      hsmall (f x) ⟨x, hx, rfl⟩ (f y) ⟨y, hy, rfl⟩
  obtain ⟨z, hz, i, j, l, hij, hil, hjl, hi, hj, hl⟩ :=
    exists_triple_of_small_components U ho hcov hd
  exact ⟨z, hz, i, j, l, hij, hil, hjl, hi.2, hj.2, hl.2⟩

end Lemmata.ThreeSpaceColoring
