module

public import Lemmata.ThreeSpaceNine.SphereTrace
public import Mathlib.Topology.Piecewise
public import Mathlib.Analysis.Complex.Tietze

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Metric Filter Set

/-- Paste a finite family of fillings into disjoint closed balls. Equality with
the initial map on each boundary leaves it unchanged outside the open balls. -/
theorem paste_ball_fillings {X Y : Type*} [MetricSpace X] [TopologicalSpace Y]
    (q : C(X,Y)) (S : Finset (X × ℝ)) (G : X × ℝ → C(X,Y))
    (hdis : (↑S : Set (X × ℝ)).PairwiseDisjoint (fun a => closedBall a.1 a.2))
    (hb : ∀ a ∈ S, EqOn (G a) q (sphere a.1 a.2)) :
    ∃ F : C(X,Y), (∀ a ∈ S, EqOn F (G a) (closedBall a.1 a.2)) ∧
      ∀ x, (∀ a ∈ S, x ∉ ball a.1 a.2) → F x = q x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨q, by simp, fun _ _ => rfl⟩
  | @insert a S ha ih =>
    have hSS : (↑S : Set (X × ℝ)) ⊆ ↑(insert a S : Finset _) :=
      Finset.subset_insert _ _
    obtain ⟨F, hF, hout⟩ := ih (hdis.subset hSS) (fun b h => hb b (hSS h))
    have no_other {x} (hx : x ∈ closedBall a.1 a.2) (b) (h : b ∈ S) :
        x ∉ closedBall b.1 b.2 :=
      Set.disjoint_left.mp (hdis (Finset.mem_insert_self _ _) (hSS h) (fun he => ha (he ▸ h))) hx
    have eqbd {x} (hx : x ∈ sphere a.1 a.2) : G a x = F x := by
      rw [hb a (Finset.mem_insert_self _ _) hx]
      exact (hout x (fun b h hy => no_other (sphere_subset_closedBall hx) b h
        (ball_subset_closedBall hy))).symm
    let H : C(X,Y) := ⟨(ball a.1 a.2).piecewise (G a) F, (G a).continuous.piecewise
      (fun x hx => eqbd (frontier_ball_subset_sphere hx)) F.continuous⟩
    refine ⟨H, ?_, ?_⟩
    · intro b h x hx
      rcases Finset.mem_insert.mp h with rfl | h
      · by_cases hi : x ∈ ball b.1 b.2
        · exact ite_eq_left hi
        · have hs : x ∈ sphere b.1 b.2 := le_antisymm hx (not_lt.mp hi)
          exact (ite_eq_right hi).trans (eqbd hs).symm
      · have ho : x ∉ ball a.1 a.2 := fun hx' => no_other (ball_subset_closedBall hx') b h hx
        exact (ite_eq_right ho).trans (hF b h hx)
    · intro x h
      exact (ite_eq_right (h a (Finset.mem_insert_self _ _))).trans (hout x (fun b hb => h b (hSS hb)))

/-- The nonzero positive coordinate support of a weight vector. -/
@[expose] noncomputable def positiveLabels {k : ℕ} (p : Fin k → ℝ) : Finset (Fin k) :=
  Finset.univ.filter fun i => 0 < p i

/-- The part of the standard simplex carried by a family of label sets. -/
@[expose] def faceSpace {k : ℕ} (L : Finset (Fin k) → Prop) : Set (Fin k → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ L (positiveLabels p)}

/-- Every sphere-valued boundary problem with image in this set can be filled
on the entire enclosed ball, continuously and with the same boundary values. -/
@[expose] def FillsSpatialBalls {Y : Type*} [TopologicalSpace Y] (L : Set Y) : Prop :=
  ∀ (a : Space) (r : ℝ), 0 < r → ∀ f : C(sphere a r, L),
    ∃ g : C(closedBall a r, L), ∀ x : sphere a r, g ⟨x.val, sphere_subset_closedBall x.property⟩ = f x

/-- A boundary map into the smaller space may be filled within a larger target. -/
@[expose] def FillsIntoSpatialBalls {Y : Type*} [TopologicalSpace Y] (L M : Set Y) : Prop :=
  ∀ (a : Space) (r : ℝ), 0 < r → ∀ f : C(sphere a r, L),
    ∃ g : C(closedBall a r, Y), (∀ x, g x ∈ M) ∧
      ∀ x : sphere a r, g ⟨x.val, sphere_subset_closedBall x.property⟩ = (f x).val

theorem FillsSpatialBalls.into {Y : Type*} [TopologicalSpace Y] {L M : Set Y}
    (h : FillsSpatialBalls L) (hs : L ⊆ M) : FillsIntoSpatialBalls L M := by
  intro a r hr f
  obtain ⟨g, hg⟩ := h a r hr f
  exact ⟨⟨fun x => (g x).val, continuous_subtype_val.comp g.continuous⟩,
    fun x => hs (g x).property, fun x => congrArg Subtype.val (hg x)⟩

/-- An extension taking values in the larger target gives a global coordinate map for pasting. -/
theorem FillsIntoSpatialBalls.extend_coordinates {k : ℕ} {L M : Set (Fin k → ℝ)}
    (hL : FillsIntoSpatialBalls L M) {a : Space} {r : ℝ} (hr : 0 < r) (q : C(Space, Fin k → ℝ))
    (hq : MapsTo q (sphere a r) L) :
    ∃ G : C(Space, Fin k → ℝ), MapsTo G (closedBall a r) M ∧ EqOn G q (sphere a r) := by
  let f : C(sphere a r, L) := ⟨fun x => ⟨q x.val, hq x.property⟩,
    (q.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨g, hm, hg⟩ := hL a r hr f
  obtain ⟨G, hG⟩ := g.exists_restrict_eq isClosed_closedBall
  have he (x : closedBall a r) : G x.val = g x := congrArg (fun h => DFunLike.coe h x) hG
  refine ⟨G, fun x hx => (he ⟨x,hx⟩) ▸ hm ⟨x,hx⟩, fun x hx => ?_⟩
  exact (he ⟨x, sphere_subset_closedBall hx⟩).trans (hg ⟨x,hx⟩)

end Lemmata.ThreeSpaceNine
