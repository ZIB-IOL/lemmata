module

public import Lemmata.ThreeSpaceNine.ThresholdMap
public import Lemmata.ThreeSpaceNine.BufferedPatches

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Metric Filter Set MeasureTheory

/-- Patch the exceptional balls meeting a covered set. The buffered cover
places each such ball in one chart where boundary data extend into M. -/
theorem fill_buffered_patches {X Y : Type*} [MetricSpace X] [TopologicalSpace Y]
    {K : Set X} (P : Finset X) (R : X → ℝ) (hcover : K ⊆ ⋃ a ∈ P, ball a (R a/8))
    (L : X → Set Y) (M : Set Y) (q : C(X,Y)) (T : Finset (X × ℝ))
    (hpos : ∀ b ∈ T, 0 < b.2)
    (hdis : (↑T : Set (X × ℝ)).PairwiseDisjoint (fun b => closedBall b.1 b.2))
    (hrad : ∀ a ∈ P, (∑ b ∈ T, b.2) ≤ R a/8)
    (hsubM : ∀ a ∈ P, L a ⊆ M)
    (good : ∀ x a, a ∈ P → x ∈ closedBall a (R a/2) →
      (∀ b ∈ T, x ∉ ball b.1 b.2) → q x ∈ L a)
    (hfill : ∀ a ∈ P, ∀ b ∈ T, MapsTo q (sphere b.1 b.2) (L a) →
      ∃ G : C(X,Y), MapsTo G (closedBall b.1 b.2) M ∧ EqOn G q (sphere b.1 b.2)) :
    ∃ F : C(X,Y), (∀ x ∈ K, F x ∈ M) ∧
      ∀ x, (∀ b ∈ T, x ∉ ball b.1 b.2) → F x = q x := by
  classical
  let S := T.filter (fun b => (K ∩ closedBall b.1 b.2).Nonempty)
  have hST : S ⊆ T := Finset.filter_subset _ _
  have patch (b) (hb : b ∈ S) : ∃ a ∈ P, closedBall b.1 b.2 ⊆ closedBall a (R a/2) := by
    obtain ⟨u, hu, hub⟩ := (Finset.mem_filter.mp hb).2
    obtain ⟨a, ha, hua⟩ := mem_iUnion₂.mp (hcover hu)
    refine ⟨a, ha, fun x hx => ?_⟩
    have hle : b.2 ≤ ∑ t ∈ T, t.2 := Finset.single_le_sum (fun t ht => (hpos t ht).le) (hST hb)
    change dist u b.1 ≤ b.2 at hub
    change dist x b.1 ≤ b.2 at hx
    change dist u a < R a/8 at hua
    change dist x a ≤ R a/2
    linarith [dist_triangle x u a, dist_triangle_right x u b.1, hrad a ha, hpos b (hST hb)]
  have localFill (b : S) : ∃ G : C(X,Y),
      MapsTo G (closedBall b.val.1 b.val.2) M ∧
      EqOn G q (sphere b.val.1 b.val.2) := by
    obtain ⟨a, ha, hsub⟩ := patch b.val b.property
    obtain ⟨G, hg, he⟩ := hfill a ha b.val (hST b.property) (by
      intro x hx
      apply good x a ha (hsub (sphere_subset_closedBall hx))
      intro d hd hxd
      by_cases he : b.val = d
      · subst d
        exact (mem_ball.mp hxd).ne (mem_sphere.mp hx)
      · exact Set.disjoint_left.mp (hdis (hST b.property) hd he) (sphere_subset_closedBall hx)
          (ball_subset_closedBall hxd))
    exact ⟨G, hg, he⟩
  choose G hG he using localFill
  let g (b : X × ℝ) := if h : b ∈ S then G ⟨b,h⟩ else q
  have ge {b} (hb : b ∈ S) : g b = G ⟨b,hb⟩ := dite_eq_left hb
  obtain ⟨F, hF, hout⟩ := paste_ball_fillings q S g (hdis.subset hST)
    (fun b hb => (ge hb).symm ▸ he ⟨b,hb⟩)
  refine ⟨F, ?_, fun x hx => hout x (fun b hb => hx b (hST hb))⟩
  intro x hx
  by_cases hi : ∃ b ∈ S, x ∈ closedBall b.1 b.2
  · obtain ⟨b, hb, hxb⟩ := hi
    rw [hF b hb hxb, ge hb]
    exact hG ⟨b,hb⟩ hxb
  · have ho (b) (hb : b ∈ T) : x ∉ ball b.1 b.2 := fun hxb =>
      hi ⟨b, Finset.mem_filter.mpr ⟨hb, ⟨x,hx,ball_subset_closedBall hxb⟩⟩, ball_subset_closedBall hxb⟩
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hcover hx)
    rw [hout x (fun b hb => ho b (hST hb))]
    apply hsubM z hz (good x z hz _ ho)
    change dist x z < R z/8 at hxz
    change dist x z ≤ R z/2
    linarith [dist_nonneg (x := x) (y := z)]

/-- Assuming every persistent face space admits fillings, the threshold map
can be modified inside the exceptional balls to land in the two-skeleton. -/
theorem fill_persistent_patches (C : ColorClasses 8) {K : Set Space} (P : Finset Space)
    (R : Space → ℝ) (hcover : K ⊆ ⋃ a ∈ P, ball a (R a/8))
    (M : Set (Fin 8 → ℝ)) (hsubM : ∀ a ∈ P, faceSpace (fun s => PersistentAt C s a) ⊆ M)
    (hfill : ∀ a ∈ P, FillsIntoSpatialBalls (faceSpace (fun s => PersistentAt C s a)) M)
    {r α : ℝ} (hr : 0 < r) (hα : 8*α < 1)
    (T : Finset (Space × ℝ)) (hpos : ∀ b ∈ T, 0 < b.2)
    (hdis : (↑T : Set (Space × ℝ)).PairwiseDisjoint (fun b => closedBall b.1 b.2))
    (hrad : ∀ a ∈ P, (∑ b ∈ T, b.2) ≤ R a/8)
    (hbad : ∀ a ∈ P, ∀ s, ¬ PersistentAt C s a →
      {x ∈ closedBall a (R a/2) | ∀ i ∈ s, α ≤ ballDensity (C.carrier i) r x}
        ⊆ ⋃ b ∈ T, ball b.1 b.2) :
    ∃ F : C(Space, Fin 8 → ℝ), (∀ x ∈ K, F x ∈ M) ∧
      ∀ x, (∀ b ∈ T, x ∉ ball b.1 b.2) → F x = thresholdMap C hr hα x := by
  classical
  let q := thresholdMap C hr hα
  have good (x a : Space) (ha : a ∈ P) (hx : x ∈ closedBall a (R a/2))
      (ho : ∀ b ∈ T, x ∉ ball b.1 b.2) : q x ∈ faceSpace (fun s => PersistentAt C s a) := by
    have hq := thresholdMap_properties C hr hα x
    refine ⟨hq.1, hq.2.1, ?_⟩
    by_contra hn
    have h := hbad a ha _ hn (show x ∈ {y ∈ closedBall a (R a/2) |
      ∀ i ∈ positiveLabels (q x), α ≤ ballDensity (C.carrier i) r y} from
      ⟨hx, fun i hi => ((hq.2.2 i).mp (Finset.mem_filter.mp hi).2).le⟩)
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp h
    exact ho b hb hxb
  exact fill_buffered_patches P R hcover _ M q T hpos hdis hrad hsubM good
    (fun a ha b hb => (hfill a ha).extend_coordinates (hpos b hb) q)

end Lemmata.ThreeSpaceNine
