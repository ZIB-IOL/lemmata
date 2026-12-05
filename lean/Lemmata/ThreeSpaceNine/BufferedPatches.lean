module

public import Lemmata.ThreeSpaceNine.ExceptionalBalls
public import Lemmata.ThreeSpaceNine.MergeBalls

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Metric Filter Set MeasureTheory Asymptotics
open scoped ENNReal Topology

private theorem smaller_patch {k : ℕ} (C : ColorClasses k) (s : Finset (Fin k))
    {x : Space} {u v : ℝ} (huv : u ≤ v)
    (h : (fun r => ∫ y in closedBall x v, faceWeight C s r y) =o[𝓝[>] (0:ℝ)] (fun r => r^2)) :
    (fun r => ∫ y in closedBall x u, faceWeight C s r y) =o[𝓝[>] (0:ℝ)] (fun r => r^2) := by
  apply IsLittleO.of_bound
  intro δ hδ
  filter_upwards [h.bound hδ, self_mem_nhdsWithin] with r hr hpos
  have hn (t : ℝ) : 0 ≤ ∫ y in closedBall x t, faceWeight C s r y :=
    integral_nonneg (fun _ => faceWeight_nonneg ..)
  rw [Real.norm_of_nonneg (hn v)] at hr
  rw [Real.norm_of_nonneg (hn u)]
  exact (setIntegral_mono_set (integrableOn_faceWeight C s (isCompact_closedBall x v) hpos)
    (.of_forall fun _ => faceWeight_nonneg ..) (.of_forall (closedBall_subset_closedBall huv))).trans hr

/-- A common positive witness radius for all absent faces at one center. -/
theorem exists_witness_radius {k : ℕ} (C : ColorClasses k) (a : Space) :
    ∃ R > 0, ∀ s, ¬ PersistentAt C s a →
      (fun r => ∫ y in closedBall a R, faceWeight C s r y) =o[𝓝[>] (0:ℝ)] (fun r => r^2) := by
  classical
  have ex (s : Finset (Fin k)) : ∃ R > 0, ¬ PersistentAt C s a →
      (fun r => ∫ y in closedBall a R, faceWeight C s r y) =o[𝓝[>] (0:ℝ)] (fun r => r^2) := by
    by_cases h : PersistentAt C s a
    · exact ⟨1, one_pos, fun hn => False.elim (hn h)⟩
    · unfold PersistentAt at h
      push Not at h
      obtain ⟨R, hR, hsmall⟩ := h
      exact ⟨R, hR, fun _ => hsmall⟩
  choose R hR hsmall using ex
  obtain ⟨s, _, hmin⟩ := Finset.exists_min_image Finset.univ R Finset.univ_nonempty
  exact ⟨R s, hR s, fun t ht => smaller_patch C t (hmin t (Finset.mem_univ _)) (hsmall t ht)⟩

/-- Finite buffered neighborhoods witnessing all nonpersistent faces on a compact set. -/
theorem finite_witness_patches {k : ℕ} (C : ColorClasses k) {K : Set Space} (hK : IsCompact K) :
    ∃ (P : Finset Space) (R : Space → ℝ), (∀ a, 0 < R a) ∧
      K ⊆ ⋃ a ∈ P, ball a (R a/8) ∧ ∀ a ∈ P, ∀ s, ¬ PersistentAt C s a →
      (fun r => ∫ y in closedBall a (R a), faceWeight C s r y) =o[𝓝[>] (0:ℝ)] (fun r => r^2) := by
  choose R hR hsmall using exists_witness_radius C
  obtain ⟨P, hP⟩ := hK.elim_finite_subcover (fun a => ball a (R a/8)) (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self (div_pos (hR x) (by norm_num))⟩)
  exact ⟨P, R, hR, hP, fun a _ => hsmall a⟩

/-- Simultaneous disjoint exceptional balls for all absent faces of finitely
many buffered patches. Every threshold violation lies strictly inside a ball. -/
theorem simultaneous_exceptional_balls {k : ℕ} (C : ColorClasses k) (P : Finset Space)
    (R : Space → ℝ) (hR : ∀ a ∈ P, 0 < R a)
    (hsmall : ∀ a ∈ P, ∀ s, ¬ PersistentAt C s a →
      (fun r => ∫ y in closedBall a (R a), faceWeight C s r y) =o[𝓝[>] (0:ℝ)] (fun r => r^2))
    {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ T : Finset (Space × ℝ),
      (∀ a ∈ T, 0 < a.2) ∧
      (↑T : Set (Space × ℝ)).PairwiseDisjoint (fun b => closedBall b.1 b.2) ∧
      (∑ b ∈ T, b.2) < ε ∧ ∀ a ∈ P, ∀ s, ¬ PersistentAt C s a →
        {x ∈ closedBall a (R a/2) | ∀ i ∈ s, α ≤ ballDensity (C.carrier i) r x}
          ⊆ ⋃ b ∈ T, ball b.1 b.2 := by
  classical
  let I := {t : P × Finset (Fin k) // ¬ PersistentAt C t.2 t.1.val}
  let η := ε/(Fintype.card I + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  have hcover (t : I) := small_total_radius_of_littleO C t.val.2
    (hR t.val.1.val t.val.1.property) hα
    (hsmall t.val.1.val t.val.1.property t.val.2 t.property) hη
  filter_upwards [eventually_all.mpr hcover, self_mem_nhdsWithin] with r hr hrpos
  choose B hB hcost using hr
  let ρ := 3*(α/14*r)
  have hρ : 0 < ρ := by have : 0 < r := hrpos; dsimp [ρ]; positivity
  let D := Finset.univ.biUnion B
  let S := D.image (fun x => (x, ρ))
  have hspos (b) (hb : b ∈ S) : 0 < b.2 := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb
    exact hρ
  obtain ⟨T, ht, hd, hcov, hrad⟩ := merge_ball_cover spatial_enclosing_center S hspos
  refine ⟨T, ht, hd, hrad.trans_lt ?_, ?_⟩
  · have hsum : ∑ b ∈ S, b.2 = D.card * ρ := by
      rw [Finset.sum_image (by intro x _ y _ he; exact congrArg Prod.fst he)]
      simp
    rw [hsum]
    have hcard : D.card ≤ ∑ t, (B t).card := Finset.card_biUnion_le
    calc
      D.card * ρ ≤ (∑ t, ((B t).card : ℝ)) * ρ := by gcongr; exact_mod_cast hcard
      _ = ∑ t, (B t).card * ρ := Finset.sum_mul _ _ _
      _ ≤ ∑ _t : I, η := Finset.sum_le_sum (fun t _ => (hcost t).le)
      _ < ε := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have he : η * (Fintype.card I + 1) = ε := div_mul_cancel₀ _ (by positivity)
        linarith
  · intro a ha s hn x hx
    let t : I := ⟨(⟨a, ha⟩, s), hn⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hB t hx)
    apply hcov
    exact mem_iUnion₂.mpr ⟨(y,ρ), Finset.mem_image.mpr
      ⟨y, Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hy⟩, rfl⟩, hxy⟩

end Lemmata.ThreeSpaceNine
