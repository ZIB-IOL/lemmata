module

public import Lemmata.ThreeSpaceNine.SpherePatches
public import Lemmata.ThreeSpaceNine.CapFillings
public import Lemmata.ThreeSpaceNine.FillPatches

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Metric Filter Set
open scoped Topology

/-- On any compact set of forest centers, the threshold map can be changed
inside arbitrarily small disjoint caps to take values in the one-skeleton.
Additional prescribed patches retain their graph constraint off the caps. -/
theorem forest_patches_on_compact (C : SpherePalette 5) {K : Set UnitSphere} (hK : IsCompact K)
    (hforest : ∀ p ∈ K, (persistentGraph C p).IsAcyclic)
    (P₀ : Finset UnitSphere) (R : UnitSphere → ℝ) (hR : ∀ p, 0 < R p)
    (hpatch : ∀ p, PairPatch C p (R p)) {α ε : ℝ} (hα : 0 < α) (hcut : 5*α < 1)
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ (T : Finset (UnitSphere × ℝ)) (F : C(UnitSphere,Fin 5 → ℝ)),
      (∀ a ∈ T, 0 < a.2) ∧
      (↑T : Set (UnitSphere × ℝ)).PairwiseDisjoint (fun b => closedBall b.1 b.2) ∧
      (∑ b ∈ T, b.2) < ε ∧ MapsTo F K (graphRealization ⊤) ∧
      (∀ x, (∀ b ∈ T, x ∉ ball b.1 b.2) → F x = sphereThreshold C n hcut x) ∧
      ∀ p ∈ P₀, ∀ x ∈ closedBall p (R p/2), (∀ b ∈ T, x ∉ ball b.1 b.2) →
        F x ∈ graphRealization (persistentGraph C p) := by
  classical
  obtain ⟨P,hP⟩ := hK.elim_finite_subcover (fun a : K => ball a.val (R a.val/8)) (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (div_pos (hR x) (by norm_num))⟩)
  let A := P.image Subtype.val
  have hp (a) (ha : a ∈ A) : a ∈ K := by obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha; exact b.property
  have hc : K ⊆ ⋃ a ∈ A, ball a (R a/8) := by
    intro x hx
    obtain ⟨a,ha,hx'⟩ := mem_iUnion₂.mp (hP hx)
    exact mem_iUnion₂.mpr ⟨a.val,Finset.mem_image_of_mem _ ha,hx'⟩
  have hv := eventually_all.mpr fun a : A => (eventually_lt_nhds (div_pos (hR a.val) (by norm_num : (0:ℝ) < 8))).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  obtain ⟨δ,⟨hδ,hδε⟩,hδR⟩ := (((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((eventually_lt_nhds (lt_min hε (by norm_num : (0:ℝ) < 1))).filter_mono nhdsWithin_le_nhds)).and hv).exists
  filter_upwards [simultaneous_pair_patches C (A ∪ P₀) R (fun a _ => hR a) (fun a _ => hpatch a) hα hcut hδ] with n hn
  obtain ⟨T,ht,hd,hs,hgood⟩ := hn
  have hsmall (b) (hb : b ∈ T) := (Finset.single_le_sum (f := fun b : UnitSphere × ℝ => b.2)
    (fun a ha => (ht a ha).le) hb).trans_lt hs
  obtain ⟨F,hF,he⟩ := fill_buffered_patches A R hc (fun a => graphRealization (persistentGraph C a))
    (graphRealization ⊤) (sphereThreshold C n hcut) T ht hd (fun a ha => hs.le.trans (hδR ⟨a,ha⟩).le)
    (fun _ _ => graphRealization_mono le_top)
    (fun x a ha hx ho => hgood a (Finset.mem_union_left _ ha) x hx ho)
    (fun a ha b hb => forest_cap_filling (hforest a (hp a ha)) (ht b hb) (by
      linarith [hsmall b hb,(lt_min_iff.mp hδε).2]) _)
  refine ⟨T,F,ht,hd,hs.trans (lt_min_iff.mp hδε).1,hF,he,?_⟩
  intro p hp x hx ho
  rw [he x ho]
  exact hgood p (Finset.mem_union_right _ hp) x hx ho

end Lemmata.ThreeSpaceNine
