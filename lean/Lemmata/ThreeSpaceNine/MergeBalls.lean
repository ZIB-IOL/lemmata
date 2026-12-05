module

public import Lemmata.ThreeSpaceColoring.Statement
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Data.Finset.Card

public section

namespace Lemmata.ThreeSpaceNine

open Set Metric ThreeSpaceColoring

/-- Finite ball merging in a metric space where any two intersecting closed
balls can be enclosed with the sum of their radii, preserving the open interiors. -/
theorem merge_ball_cover {X : Type*} [MetricSpace X]
    (enclose : ∀ a b : X, ∀ r > 0, ∀ s > 0, dist a b ≤ r+s →
      ∃ z, dist a z ≤ s ∧ dist b z ≤ r)
    (S : Finset (X × ℝ)) (hpos : ∀ a ∈ S, 0 < a.2) :
    ∃ T : Finset (X × ℝ), (∀ a ∈ T, 0 < a.2) ∧
      (↑T : Set (X × ℝ)).PairwiseDisjoint (fun a => closedBall a.1 a.2) ∧
      (⋃ a ∈ S, ball a.1 a.2) ⊆ (⋃ a ∈ T, ball a.1 a.2) ∧
      ∑ a ∈ T, a.2 ≤ ∑ a ∈ S, a.2 := by
  classical
  by_cases hd : (↑S : Set (X × ℝ)).PairwiseDisjoint (fun a => closedBall a.1 a.2)
  · exact ⟨S, hpos, hd, Subset.rfl, le_rfl⟩
  simp only [PairwiseDisjoint, Set.Pairwise, not_forall] at hd
  obtain ⟨a, ha, b, hb, hab, hov⟩ := hd
  have ha' := hpos a ha
  have hb' := hpos b hb
  obtain ⟨x, hxa, hxb⟩ := Set.not_disjoint_iff.mp hov
  obtain ⟨z, haz, hbz⟩ := enclose a.1 b.1 a.2 ha' b.2 hb' (by
    linarith [dist_triangle_left a.1 b.1 x, mem_closedBall.mp hxa, mem_closedBall.mp hxb])
  let c : X × ℝ := (z, a.2+b.2)
  let V := (S.erase a).erase b
  let W := insert c V
  have hbV : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hcard : W.card < S.card := by
    have hu := Finset.card_insert_le c V
    have hv : V.card = (S.erase a).card - 1 := Finset.card_erase_of_mem hbV
    have ht := Finset.card_erase_of_mem ha
    have := Finset.card_pos.mpr ⟨b, hbV⟩
    change (insert c V).card < S.card
    omega
  have hposW (d) (hd : d ∈ W) : 0 < d.2 := by
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact add_pos ha' hb'
    · exact hpos _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd))
  obtain ⟨T, hp, hdis, hcov, hrad⟩ := merge_ball_cover enclose W hposW
  refine ⟨T, hp, hdis, Subset.trans ?_ hcov, le_trans hrad ?_⟩
  · apply iUnion₂_subset
    intro d hd
    have hcin : c ∈ W := Finset.mem_insert_self _ _
    have hcsub : ball c.1 c.2 ⊆ ⋃ d ∈ W, ball d.1 d.2 := subset_iUnion₂_of_subset c hcin Subset.rfl
    by_cases hda : d = a
    · subst d
      exact (ball_subset_ball' (by change a.2 + dist a.1 z ≤ a.2+b.2; linarith)).trans hcsub
    by_cases hdb : d = b
    · subst d
      exact (ball_subset_ball' (by change b.2 + dist b.1 z ≤ a.2+b.2; linarith)).trans hcsub
    exact subset_iUnion₂_of_subset d (Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨hdb, Finset.mem_erase.mpr ⟨hda, hd⟩⟩) : d ∈ W) Subset.rfl
  · have h₁ := Finset.add_sum_erase S Prod.snd ha
    have h₂ := Finset.add_sum_erase (S.erase a) Prod.snd hbV
    have hv : ∑ d ∈ W, d.2 ≤ c.2 + ∑ d ∈ V, d.2 := by
      by_cases hc : c ∈ V
      · simp only [W, Finset.insert_eq_of_mem hc]
        linarith [show 0 < c.2 from add_pos ha' hb']
      · exact (Finset.sum_insert hc).le
    change ∑ d ∈ W, d.2 ≤ ∑ d ∈ S, d.2
    change ∑ d ∈ W, d.2 ≤ a.2+b.2 + ∑ d ∈ (S.erase a).erase b, d.2 at hv
    linarith
termination_by S.card

/-- The segment between the centers gives the enclosing ball in Euclidean space. -/
theorem spatial_enclosing_center (a b : Space) (r : ℝ) (hr : 0 < r) (s : ℝ) (hs : 0 < s)
    (hd : dist a b ≤ r+s) : ∃ z, dist a z ≤ s ∧ dist b z ≤ r := by
  have hsum : 0 < r+s := add_pos hr hs
  let t := s/(r+s)
  have ht : 0 ≤ t := div_nonneg hs.le hsum.le
  have ht' : t ≤ 1 := (div_le_one hsum).mpr (by linarith)
  refine ⟨AffineMap.lineMap a b t, ?_, ?_⟩
  · rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_left hd ht).trans_eq (div_mul_cancel₀ _ hsum.ne')
  · rw [dist_right_lineMap, Real.norm_eq_abs]
    have he : |1-t| = 1-t := abs_of_nonneg (sub_nonneg.mpr ht')
    rw [he]
    apply (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr ht')).trans_eq
    dsimp [t]; field_simp; ring

end Lemmata.ThreeSpaceNine
