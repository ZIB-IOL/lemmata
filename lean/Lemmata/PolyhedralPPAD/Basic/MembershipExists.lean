module

public import Lemmata.PolyhedralPPAD.Basic.Membership
public import Lemmata.PolyhedralPPAD.Basic.Polytope
public import Lemmata.PolyhedralPPAD.Basic.Projection
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Existence of the projection, and membership for both polytope classes

`exists_isProj`: a nonempty closed convex `P ⊆ ℝ^ι` has a projection `Π` in the sense of
`IsProj` (transported from `exists_projection` on `EuclideanSpace ℝ ι`). The matching polytope
and the class (2) polytope are closed and convex (`matchingPolytope_closed`,
`FullInstance.polytope_closed`). Hence `membership_core` holds unconditionally for both
classes whenever the polytope is nonempty (`membership_matching`, `membership_full`).
-/

open Finset
open scoped RealInnerProductSpace

namespace Lemmata.PolyhedralPPAD

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma inner_equiv (a b : ι → ℝ) :
    ⟪(EuclideanSpace.equiv ι ℝ).symm a, (EuclideanSpace.equiv ι ℝ).symm b⟫ = dot a b := by
  simp [PiLp.inner_apply, dot, mul_comm]

/-- **Existence of the projection** onto a nonempty closed convex set. -/
theorem exists_isProj {P : Set (ι → ℝ)} (hne : P.Nonempty) (hc : IsClosed P)
    (hcv : Convex ℝ P) : ∃ pr, IsProj P pr := by
  classical
  set e := (EuclideanSpace.equiv ι ℝ).symm
  set K := e '' P
  have hKc : IsClosed K := by
    rw [show K = e.toHomeomorph '' P from rfl, e.toHomeomorph.isClosed_image]; exact hc
  have hK : IsComplete K := hKc.isComplete
  have hKv : Convex ℝ K := hcv.linear_image e.toLinearEquiv.toLinearMap
  have hKne : K.Nonempty := hne.image e
  choose f hfK hf using fun z => exists_projection hKne hK hKv (e z)
  refine ⟨fun z => e.symm (f z), fun z => ⟨?_, fun y hy => ?_⟩⟩
  · obtain ⟨p, hp, hpz⟩ := hfK z
    show e.symm (f z) ∈ P
    rw [← hpz, ContinuousLinearEquiv.symm_apply_apply]; exact hp
  · show dot (y - e.symm (f z)) (z - e.symm (f z)) ≤ 0
    have h := hf z (e y) ⟨y, hy, rfl⟩
    have hfe : f z = e (e.symm (f z)) := (ContinuousLinearEquiv.apply_symm_apply e _).symm
    rw [hfe, ← map_sub, ← map_sub] at h
    rwa [inner_equiv] at h

lemma cube_closed : IsClosed (cube ι) := by
  have : cube ι = ⋂ i, ({x : ι → ℝ | 0 ≤ x i} ∩ {x | x i ≤ 1}) := by
    ext x; simp [cube]
  rw [this]
  exact isClosed_iInter fun i => (isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (continuous_apply i) continuous_const)

lemma Hypergraph3.matchingPolytope_closed (H : Hypergraph3) : IsClosed H.matchingPolytope := by
  have : H.matchingPolytope = cube (Fin H.ne) ∩
      ⋂ v, {x | ∑ e ∈ univ.filter (fun e => v ∈ H.edge e), x e = 1} := by
    ext x; simp [Hypergraph3.matchingPolytope]
  rw [this]
  exact cube_closed.inter (isClosed_iInter fun v =>
    isClosed_eq (continuous_finset_sum _ fun e _ => continuous_apply e) continuous_const)

lemma FullInstance.polytope_closed (A : FullInstance) : IsClosed A.polytope := by
  have : A.polytope = cube (Fin A.n) ∩
      ⋂ S ∈ {S | S ∈ A.sets}, {x : Fin A.n → ℝ | |∑ i ∈ S, x i - 1| ≤ (A.ζ : ℝ)} := by
    ext x; simp [FullInstance.polytope]
  rw [this]
  refine cube_closed.inter (isClosed_biInter fun S _ => isClosed_le ?_ continuous_const)
  exact ((continuous_finset_sum _ fun i _ => continuous_apply i).sub continuous_const).abs

/-- **Membership, class (1)**: for a nonempty matching polytope there is a projection, and
every approximate fixed point of `T` gives a point of gap at most `8η`. -/
theorem membership_matching (A : MatchingInstance) (hne : A.H.matchingPolytope.Nonempty) :
    ∃ pr, IsProj A.H.matchingPolytope pr ∧ ∀ {x : Fin A.H.ne → ℝ} {η : ℝ}, 0 ≤ η →
      SupLE (Tmap A.M pr x - x) η →
        Tmap A.M pr (pr x) ∈ A.H.matchingPolytope ∧
          GapLE A.H.matchingPolytope A.M (Tmap A.M pr (pr x)) (8 * η) := by
  obtain ⟨pr, hpr⟩ := exists_isProj hne A.H.matchingPolytope_closed
    A.H.matchingPolytope_convex
  exact ⟨pr, hpr, fun hη hfix => membership_core (fun x hx => hx.1) hpr A.M hη hfix⟩

/-- **Membership, class (2).** -/
theorem membership_full (A : FullInstance) (hne : A.polytope.Nonempty) :
    ∃ pr, IsProj A.polytope pr ∧ ∀ {x : Fin A.n → ℝ} {η : ℝ}, 0 ≤ η →
      SupLE (Tmap A.M pr x - x) η →
        Tmap A.M pr (pr x) ∈ A.polytope ∧ GapLE A.polytope A.M (Tmap A.M pr (pr x)) (8 * η) := by
  obtain ⟨pr, hpr⟩ := exists_isProj hne A.polytope_closed A.polytope_convex
  exact ⟨pr, hpr, fun hη hfix => membership_core (fun x hx => hx.1) hpr A.M hη hfix⟩

end Lemmata.PolyhedralPPAD
