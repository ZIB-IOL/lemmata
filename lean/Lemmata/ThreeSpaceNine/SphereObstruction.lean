module

public import Lemmata.ThreeSpaceNine.ForestPatches
public import Lemmata.ThreeSpaceNine.GraphCuts

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Metric Filter Set
open scoped Topology

theorem graphRealization_subset_oneSkeleton {k : ℕ} (G : SimpleGraph (Fin k)) :
    graphRealization G ⊆ faceSpace (fun t => t.card ≤ 2) := by
  classical
  intro v hv
  refine ⟨graphRealization_nonneg hv,graphRealization_sum hv,?_⟩
  obtain ⟨i,j,_,t,_,rfl⟩ := hv
  have H : positiveLabels (graphEdgePoint i j t) ⊆ ({i,j} : Finset (Fin k)) := by
    intro l hl
    simpa only [Finset.mem_insert,Finset.mem_singleton] using graphEdgePoint_index
      (ne_of_gt (Finset.mem_filter.mp hl).2)
  exact (Finset.card_le_card H).trans (Finset.card_le_two)

/-- For every sufficiently fine scale there is a uniform positive lower
bound on the total radius required to change the threshold map into a
one-skeleton map. -/
theorem sphere_graph_defect (C : SpherePalette 5) {α : ℝ} (hα : 0 < α) (hcut : 5*α < 1) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ (T : Finset (UnitSphere × ℝ)) (F : C(UnitSphere,Fin 5 → ℝ)),
      (∀ a ∈ T, 0 < a.2) →
      (↑T : Set (UnitSphere × ℝ)).PairwiseDisjoint (fun b => closedBall b.1 b.2) →
      (∑ a ∈ T, a.2) < δ → (∀ x, F x ∈ graphRealization ⊤) →
      (∀ x, (∀ a ∈ T, x ∉ ball a.1 a.2) → F x = sphereThreshold C n hcut x) → False := by
  classical
  by_contra! h
  let ε (m : ℕ) := (1/2:ℝ)^m / 4
  have hε (m) : 0 < ε m := by dsimp [ε]; positivity
  have H (m) := (frequently_atTop.mp (h (ε m) (hε m))) m
  choose k hmk B F hb hd hsum hF he using H
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono hmk tendsto_id
  have hs : Summable (fun m => ∑ a ∈ B m, a.2) := Summable.of_nonneg_of_le
    (fun m => Finset.sum_nonneg fun a ha => (hb m a ha).le) (fun m => (hsum m).le)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).div_const 4)
  apply sphere_no_graph_approximations C hα hcut hk B _ hd hs F
    (fun n x => graphRealization_subset_oneSkeleton _ (hF n x)) (fun n => (he n).1)
  intro m a ha
  have H := (Finset.single_le_sum (f := fun b : UnitSphere × ℝ => b.2) (fun b hb' => (hb m b hb').le) ha).trans_lt (hsum m)
  have heps : ε m ≤ 1/4 := div_le_div_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
  exact ⟨hb m a ha,by linarith⟩

/-- Some persistent graph contains a cycle, even before imposing the
no-rainbow-circle condition. -/
theorem exists_nonforest_center (C : SpherePalette 5) : ∃ p, ¬ (persistentGraph C p).IsAcyclic := by
  classical
  by_contra! h
  choose R hR hpatch using exists_pair_patch C
  have hα : (0:ℝ) < 1/40 := by norm_num
  have hc : 5*(1/40:ℝ) < 1 := by norm_num
  obtain ⟨δ,hδ,hd⟩ := sphere_graph_defect C hα hc
  obtain ⟨n,hf,ho⟩ := ((forest_patches_on_compact C isCompact_univ (fun p _ => h p)
    ∅ R hR hpatch hα hc hδ).and hd).exists
  obtain ⟨T,F,ht,hdis,hs,hF,he,_⟩ := hf
  exact ho T F ht hdis hs (fun x => hF (mem_univ x)) he

end Lemmata.ThreeSpaceNine
