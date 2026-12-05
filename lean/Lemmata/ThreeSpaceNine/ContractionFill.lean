module

public import Lemmata.ThreeSpaceNine.FillBalls

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Metric Set

/-- An ambient homotopy from a constant to the identity that stays in the target
on inputs from the indicated subset. -/
@[expose] def ContractsInto {E : Type*} [TopologicalSpace E] (L M : Set E) : Prop :=
  ∃ (b : E) (H : C(ℝ × E, E)), (∀ p, H (0,p) = b) ∧ (∀ p, H (1,p) = p) ∧
    ∀ t ∈ Icc (0:ℝ) 1, ∀ p ∈ L, H (t,p) ∈ M

/-- Two consecutive deformations, each on one half of the time interval. -/
theorem ContractsInto.of_deformation {E : Type*} [TopologicalSpace E] {L L' M : Set E}
    (h : ContractsInto L' M) (g : C(ℝ × E, E))
    (h₀ : ∀ p ∈ L, g (0,p) ∈ L') (h₁ : ∀ p, g (1,p) = p)
    (ht : ∀ t ∈ Icc (0:ℝ) 1, ∀ p ∈ L, g (t,p) ∈ M) : ContractsInto L M := by
  obtain ⟨b, H, hb, he, hH⟩ := h
  let left (u : ℝ × E) := H (2*u.1, g (0,u.2))
  let right (u : ℝ × E) := g (2*u.1-1,u.2)
  let A := {u : ℝ × E | u.1 ≤ 1/2}
  have bd {u} (hu : u ∈ frontier A) : u.1 = 1/2 :=
    frontier_le_subset_eq continuous_fst continuous_const hu
  classical
  let F : C(ℝ × E,E) := ⟨A.piecewise left right, Continuous.piecewise (by
    intro u hu
    change H (2*u.1,g (0,u.2)) = g (2*u.1-1,u.2)
    rw [bd hu]; norm_num [he])
    (by dsimp [left]; fun_prop) (by dsimp [right]; fun_prop)⟩
  refine ⟨b, F, fun p => ?_, fun p => ?_, fun t ht' p hp => ?_⟩
  · change A.piecewise left right (0,p) = b
    rw [piecewise_eq_of_mem _ _ _ (by change (0:ℝ) ≤ 1/2; norm_num)]
    simp [left,hb]
  · change A.piecewise left right (1,p) = p
    rw [piecewise_eq_of_notMem _ _ _ (by change ¬(1:ℝ) ≤ 1/2; norm_num)]
    norm_num [right,h₁]
  · change A.piecewise left right (t,p) ∈ M
    by_cases hlt : t ≤ 1/2
    · rw [piecewise_eq_of_mem _ _ _ (show (t,p) ∈ A from hlt)]
      exact hH _ ⟨by linarith [ht'.1], by linarith⟩ _ (h₀ p hp)
    · rw [piecewise_eq_of_notMem _ _ _ (show (t,p) ∉ A from hlt)]
      exact ht _ ⟨by linarith, by linarith [ht'.2]⟩ _ hp

/-- Apply the homotopy radially on the outer half of the ball and take its
constant endpoint on the inner half. The central value needs no radial projection. -/
theorem ContractsInto.fills {k : ℕ} {L M : Set (Fin k → ℝ)}
    (h : ContractsInto L M) : FillsIntoSpatialBalls L M := by
  obtain ⟨b, H, hb, he, hH⟩ := h
  intro a r hr f
  let u : C(sphere a r, Fin k → ℝ) := ⟨fun x => (f x).val, continuous_subtype_val.comp f.continuous⟩
  obtain ⟨g, hg⟩ := u.exists_restrict_eq isClosed_sphere
  have eqf (x : sphere a r) : g x.val = (f x).val := congrArg (fun h => DFunLike.coe h x) hg
  let ray (x : Space) := a + (r/‖x-a‖) • (x-a)
  have hray {x : Space} (hx : x ≠ a) : ray x ∈ sphere a r := by
    rw [mem_sphere, dist_eq_norm]
    simp only [ray, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hr.le (norm_nonneg _))]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))
  let A := ball a (r/2)
  let t (x : Space) := 2*dist x a /r - 1
  let outer (x : Space) := H (t x, g (ray x))
  have hd {x} (hx : x ∈ Aᶜ) : x ≠ a := by
    rintro rfl
    exact hx (mem_ball_self (half_pos hr))
  have gc : ContinuousOn outer Aᶜ := by
    apply H.continuous.comp_continuousOn
    apply ContinuousOn.prodMk
    · dsimp [t]; fun_prop
    · apply g.continuous.comp_continuousOn
      have hc : Continuous (fun x : Space => x-a) := continuous_id.sub continuous_const
      have hh : ContinuousOn (fun x : Space => r/‖x-a‖) Aᶜ := continuousOn_const.div hc.norm.continuousOn
        (fun x hx => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hd hx)))
      exact continuousOn_const.add (hh.smul hc.continuousOn)
  have hbdy {x} (hx : x ∈ sphere a (r/2)) : outer x = b := by
    have htx : t x = 0 := by
      dsimp [t]; rw [mem_sphere.mp hx]; field_simp; ring
    simp [outer, htx, hb]
  classical
  let G : C(Space, Fin k → ℝ) := ⟨A.piecewise (fun _ => b) outer, continuous_piecewise
    (fun x hx => (hbdy (frontier_ball_subset_sphere hx)).symm) continuousOn_const
    (by rwa [(show IsClosed Aᶜ from isOpen_ball.isClosed_compl).closure_eq])⟩
  refine ⟨G.restrict _, fun x => ?_, fun x => ?_⟩
  · change A.piecewise (fun _ => b) outer x.val ∈ M
    by_cases hx : x.val ∈ A
    · rw [piecewise_eq_of_mem _ _ _ hx]
      have hne : (sphere a r).Nonempty := NormedSpace.sphere_nonempty.mpr hr.le
      obtain ⟨y, hy⟩ := hne
      rw [← hb (f ⟨y,hy⟩).val]
      exact hH 0 ⟨le_rfl,zero_le_one⟩ _ (f _).property
    · rw [piecewise_eq_of_notMem _ _ _ hx]
      have hx₀ : r/2 ≤ dist x.val a := not_lt.mp hx
      have hx₁ := mem_closedBall.mp x.property
      apply hH
      · change 0 ≤ 2*dist x.val a/r - 1 ∧ 2*dist x.val a/r - 1 ≤ 1
        constructor
        · apply sub_nonneg.mpr ((le_div_iff₀ hr).mpr (by linarith))
        · have := (div_le_iff₀ hr).mpr (show 2*dist x.val a ≤ 2*r by linarith)
          linarith
      · rw [eqf ⟨ray x.val, hray (hd hx)⟩]
        exact (f _).property
  · have hdist := mem_sphere.mp x.property
    have hx : x.val ∉ A := by change ¬dist x.val a < r/2; linarith
    have htx : t x.val = 1 := by dsimp [t]; rw [hdist]; field_simp; ring
    have hy : ray x.val = x.val := by
      have hn : ‖x.val-a‖ = r := by rwa [← dist_eq_norm]
      simp [ray, hn, hr.ne']
    change A.piecewise (fun _ => b) outer x.val = _
    rw [piecewise_eq_of_notMem _ _ _ hx]
    simpa [outer, htx, hy, he] using eqf x

end Lemmata.ThreeSpaceNine
