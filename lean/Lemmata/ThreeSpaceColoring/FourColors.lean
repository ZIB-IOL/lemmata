module

public import Lemmata.ThreeSpaceColoring.WeakEdge

/-! # A four-color limit if the uniform spherical exclusion fails -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory Set Filter

/-- Almost-everywhere properness for a Haar-random oriented unit chord. -/
@[expose] def WeakSphereColoring {k : ℕ} (c : UnitSphere → Fin k) : Prop :=
  ∀ᵐ U ∂frameLaw, c (rotate U northPole) ≠ c (rotate U (neighborCircle 0))

set_option maxHeartbeats 800000 in
theorem WeakSphereColoring.edge {k : ℕ} {c : UnitSphere → Fin k} (hc : WeakSphereColoring c)
    {x y : UnitSphere} (h : dist x y = 1) : ∀ᵐ U ∂frameLaw, c (rotate U x) ≠ c (rotate U y) := by
  obtain ⟨V,rfl,rfl⟩ := exists_rotate_edge h
  change ∀ᵐ U ∂frameLaw, (fun W : FrameGroup => c (rotate W northPole) ≠ c (rotate W (neighborCircle 0))) (U*V)
  exact (measurePreserving_mul_right frameLaw V).quasiMeasurePreserving.ae (p := fun W : FrameGroup => c (rotate W northPole) ≠ c (rotate W (neighborCircle 0))) hc

/-- Failure of quantitative exclusion yields a Borel coloring with four labels
whose two endpoint labels disagree almost surely. -/
theorem exists_weak_four (h : ¬ UniformSphereExclusion) :
    ∃ c : UnitSphere → Fin 4, Measurable c ∧ WeakSphereColoring c := by
  classical
  obtain ⟨i,j,l,hij,hil,hjl,C,b,hw,hb,hs,hi,hj,hl⟩ := exists_weak_palette_of_not_uniform h
  let S : Finset (Fin 7) := Finset.univ \ {i,j,l}
  have hcard : S.card = 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [hij,hil,hjl]
  let e : (Fin 4) ≃ ↥S := (Fintype.equivOfCardEq (by simpa using hcard.symm))
  let v (a : Fin 4) (x : UnitSphere) := clipped (b (e a)) x
  have hm (a) : Measurable (v a) := measurable_clipped _
  have hx : ∀ᵐ x ∂surface, ∃ a : Fin 4, 0 < v a x := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ b, oneL2_ae surface,
      ae_all_iff.mpr (fun a => clipped_ae (hb a)), Lp.coeFn_zero ℝ 2 surface] with x hx ho hc hz
    rw [hs] at hx
    by_contra! hnone
    have H (a : Fin 7) : b a x = 0 := by
      by_cases ha : a ∈ S
      · obtain ⟨q,hq⟩ := e.surjective ⟨a,ha⟩
        have hq' : (e q).val = a := congrArg Subtype.val hq
        have hv : clipped (b a) x ≤ 0 := by simpa only [v,hq'] using hnone q
        exact (hc a).symm.trans (le_antisymm hv (clipped_range ..).1)
      · have : a = i ∨ a = j ∨ a = l := by simpa only [S,Finset.mem_sdiff,Finset.mem_univ,true_and,not_not,Finset.mem_insert,Finset.mem_singleton] using ha
        rcases this with rfl | rfl | rfl <;> simp_all
    simp only [Pi.zero_apply] at hz
    simp [ho,H] at hx
  let pattern (x : UnitSphere) (a : Fin 4) : Bool := decide (0 < v a x)
  let pick (p : Fin 4 → Bool) : Fin 4 := if h : ∃ a, p a = true then h.choose else 0
  let c := pick ∘ pattern
  have hp (x) (hx : ∃ a, 0 < v a x) : 0 < v (c x) x := by
    have he : ∃ a, pattern x a = true := by simpa [pattern] using hx
    change 0 < v (pick (pattern x)) x
    rw [show pick (pattern x) = he.choose from dite_eq_left he]
    simpa only [pattern,decide_eq_true_eq] using he.choose_spec
  have hmeas : Measurable pattern := Measurable.of_eval fun a => by
    have he (x : UnitSphere) : pattern x a = if 0 < v a x then true else false := by simp [pattern]
    simp_rw [he]
    exact Measurable.ite (measurableSet_lt measurable_const (hm a)) measurable_const measurable_const
  refine ⟨c,(measurable_of_finite pick).comp hmeas,?_⟩
  have he (a : Fin 4) := weak_support_independent C ((e a).val) _ (hb _) (hw _)
  filter_upwards [(measurePreserving_orbit northPole).quasiMeasurePreserving.ae hx,
    (measurePreserving_orbit (neighborCircle 0)).quasiMeasurePreserving.ae hx,ae_all_iff.mpr he] with U hu hv hall
  intro eq
  apply hall (c (rotate U northPole))
  exact ⟨hp _ hu, by change 0 < v (c (rotate U northPole)) _; rw [eq]; exact hp _ hv⟩

end Lemmata.ThreeSpaceColoring
