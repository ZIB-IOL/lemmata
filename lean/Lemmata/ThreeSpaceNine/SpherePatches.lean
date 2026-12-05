module

public import Lemmata.ThreeSpaceNine.CapPacking
public import Lemmata.ThreeSpaceNine.MergeCaps
public import Lemmata.ThreeSpaceNine.SphereThreshold
public import Lemmata.ThreeSpaceNine.GraphSpace
public import Lemmata.ThreeSpaceNine.CycleGraphs

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Metric Filter Set MeasureTheory Asymptotics
open scoped ENNReal Topology

/-- All missing distinct edges have the cubic estimate in one ball about the center. -/
def PairPatch (C : SpherePalette 5) (p : UnitSphere) (R : ℝ) : Prop :=
  ∀ i j, i ≠ j → ¬ (persistentGraph C p).Adj i j →
    (fun h => (surface.prod surface).real (pairWindow (C.carrier i) (C.carrier j) (ball p R) h))
      =o[𝓝[>] (0:ℝ)] (fun h => h^3)

theorem exists_pair_patch (C : SpherePalette 5) (p : UnitSphere) : ∃ R > 0, PairPatch C p R := by
  classical
  have H (t : Fin 5 × Fin 5) : ∃ R > 0, t.1 ≠ t.2 → ¬ (persistentGraph C p).Adj t.1 t.2 →
      (fun h => (surface.prod surface).real (pairWindow (C.carrier t.1) (C.carrier t.2) (ball p R) h))
        =o[𝓝[>] (0:ℝ)] (fun h => h^3) := by
    by_cases hn : PersistentPairAt (C.carrier t.1) (C.carrier t.2) p
    · exact ⟨1,one_pos,fun h h' => (h' ⟨h,hn⟩).elim⟩
    · simp only [PersistentPairAt,not_forall,Classical.not_not] at hn
      obtain ⟨R,hR,ho⟩ := hn
      exact ⟨R,hR,fun _ _ => ho⟩
  choose R hR he using H
  obtain ⟨t,_,ht⟩ := Finset.exists_min_image Finset.univ R Finset.univ_nonempty
  exact ⟨R t,hR t,fun i j h hn => pairWindow_littleO_mono
    (ball_subset_ball (ht (i,j) (Finset.mem_univ _))) (he (i,j) h hn)⟩

private theorem threshold_mem_graph (C : SpherePalette 5) (p : UnitSphere) (n : ℕ) {α : ℝ} (hα : 5*α < 1)
    (x : UnitSphere) (H : ∀ i j, i ≠ j → α < rotationFraction (C.carrier i) n x →
      α < rotationFraction (C.carrier j) n x → (persistentGraph C p).Adj i j) :
    sphereThreshold C n hα x ∈ graphRealization (persistentGraph C p) := by
  classical
  let v := sphereThreshold C n hα x
  obtain ⟨hv,hs,hpos⟩ := sphereThreshold_properties C n hα x
  let S := positiveLabels v
  have hp (i) : i ∈ S ↔ 0 < v i := by simp [S,positiveLabels]
  have hadj {i j} (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :=
    H i j hne ((hpos i).mp ((hp i).mp hi)) ((hpos j).mp ((hp j).mp hj))
  have hcard : S.card ≤ 2 := by
    by_contra! h
    obtain ⟨t,ht,ht'⟩ := Finset.exists_subset_card_eq (show 3 ≤ S.card by omega)
    obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := Finset.card_eq_three.mp ht'
    have hi : i ∈ S := ht (by simp)
    have hj : j ∈ S := ht (by simp)
    have hk : k ∈ S := ht (by simp)
    exact persistentGraph_no_triangle C p (hadj hi hj hij) (hadj hj hk hjk) (hadj hk hi hik.symm)
  have hn : S.Nonempty := by
    by_contra! h
    have h₀ (i) : v i = 0 := le_antisymm (not_lt.mp fun hi => (Finset.notMem_empty i) (h ▸ (hp i).mpr hi)) (hv i)
    change ∑ i, v i = 1 at hs
    simp [h₀] at hs
  obtain ⟨a,ha⟩ := hn
  have hz (i) (hi : i ∉ S) : v i = 0 := le_antisymm (not_lt.mp fun h => hi ((hp i).mpr h)) (hv i)
  by_cases h : S.card = 2
  · obtain ⟨i,j,hij,he⟩ := Finset.card_eq_two.mp h
    apply graphRealization_of_two_support hv hs (Or.inr (hadj (i := i) (j := j) (by simp [he]) (by simp [he]) hij))
    exact fun k hi hj => hz k (by simp [he,hi,hj])
  · obtain ⟨i,he⟩ := Finset.card_eq_one.mp (show S.card = 1 by have := Finset.card_pos.mpr (show S.Nonempty from ⟨a,ha⟩); omega)
    apply graphRealization_of_two_support hv hs (a := i) (b := i) (Or.inl rfl)
    exact fun k hi _ => hz k (by simp [he,hi])

/-- One disjoint cap cover controls all violations on all specified buffered
patches simultaneously, with arbitrarily small total radius. -/
theorem simultaneous_pair_patches (C : SpherePalette 5) (P : Finset UnitSphere) (R : UnitSphere → ℝ)
    (hR : ∀ a ∈ P, 0 < R a) (hpatch : ∀ a ∈ P, PairPatch C a (R a)) {α ε : ℝ}
    (hα : 0 < α) (hcut : 5*α < 1) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ T : Finset (UnitSphere × ℝ), (∀ a ∈ T, 0 < a.2) ∧
      (↑T : Set (UnitSphere × ℝ)).PairwiseDisjoint (fun b => closedBall b.1 b.2) ∧
      (∑ b ∈ T, b.2) < ε ∧ ∀ a ∈ P, ∀ x ∈ closedBall a (R a/2),
        (∀ b ∈ T, x ∉ ball b.1 b.2) → sphereThreshold C n hcut x ∈ graphRealization (persistentGraph C a) := by
  classical
  let I := {t : P × Fin 5 × Fin 5 // t.2.1 ≠ t.2.2 ∧ ¬ (persistentGraph C t.1.val).Adj t.2.1 t.2.2}
  let δ := min (ε/2) (1/2)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  let η := δ/(Fintype.card I+1)
  have hη : 0 < η := div_pos hδ (by positivity)
  have H (t : I) := sphere_small_total_radius (C.measurable t.val.2.1) (C.measurable t.val.2.2)
    (hR _ t.val.1.property) hα (hpatch _ t.val.1.property _ _ t.property.1 t.property.2) hη
  filter_upwards [reciprocalRadius_tendsto.eventually (eventually_all.mpr H)] with n hn
  choose B hB hcost using hn
  let ρ := 3*reciprocalRadius n
  have hρ : 0 < ρ := mul_pos (by norm_num) (reciprocalRadius_pos n)
  let D := Finset.univ.biUnion B
  let S := D.image (fun x => (x,ρ))
  have hspos (b) (hb : b ∈ S) : 0 < b.2 := by obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hb; exact hρ
  have hsum : ∑ b ∈ S, b.2 < δ := by
    rw [show ∑ b ∈ S, b.2 = D.card*ρ by
      rw [Finset.sum_image (by intro x _ y _ he; exact congrArg Prod.fst he)]; simp]
    have hcard : D.card ≤ ∑ t, (B t).card := Finset.card_biUnion_le
    calc D.card*ρ ≤ (∑ t, ((B t).card : ℝ))*ρ := by gcongr; exact_mod_cast hcard
         _ = ∑ t, (B t).card*ρ := Finset.sum_mul ..
         _ ≤ ∑ _t : I, η := Finset.sum_le_sum fun t _ => (hcost t).le
         _ < δ := by
           simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
           have he : η*(Fintype.card I+1) = δ := div_mul_cancel₀ _ (by positivity)
           linarith
  obtain ⟨T,ht,hd,hcov,hmass⟩ := merge_sphere_caps S hspos (hsum.trans_le (min_le_right ..))
  refine ⟨T,ht,hd,by linarith [min_le_left (ε/2) (1/2:ℝ)],?_⟩
  intro a ha x hx hout
  apply threshold_mem_graph
  intro i j hij hi hj
  by_contra hn
  let t : I := ⟨(⟨a,ha⟩,i,j),hij,hn⟩
  simp only [rotationFraction_eq_frameFraction (C.measurable _)] at hi hj
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hB t ⟨hx,hi.le,hj.le⟩)
  obtain ⟨b,hb,hxb⟩ := mem_iUnion₂.mp (hcov (mem_iUnion₂.mpr ⟨(y,ρ),
    Finset.mem_image.mpr ⟨y,Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,hy⟩,rfl⟩,hxy⟩))
  exact hout b hb hxb

end Lemmata.ThreeSpaceNine
