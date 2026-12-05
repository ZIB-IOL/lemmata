module

public import Lemmata.ThreeSpaceNine.SphereObstruction
public import Lemmata.ThreeSpaceNine.RadialBands

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Metric Filter Set
open scoped Topology

/-- If every designated cap can be filled, paste all the fillings. A second
merging of the caps accounts for any overlap with the original exceptional set. -/
private theorem fill_core_caps (L : Finset UnitSphere) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → r+r < dist a b)
    (B : Finset (UnitSphere × ℝ)) (hb : ∀ a ∈ B, 0 < a.2) (F q : C(UnitSphere,Fin 5 → ℝ))
    (hF : ∀ x, (∀ a ∈ L, x ∉ ball a r) → F x ∈ graphRealization ⊤)
    (he : ∀ x, (∀ b ∈ B, x ∉ ball b.1 b.2) → F x = q x)
    (hfill : ∀ a ∈ L, CapFills a r F) {ε : ℝ}
    (hsmall : (∑ b ∈ B, b.2) + L.card*r < min (1/2) (ε/2)) :
    ∃ (T : Finset (UnitSphere × ℝ)) (G : C(UnitSphere,Fin 5 → ℝ)), (∀ b ∈ T, 0 < b.2) ∧
      (↑T : Set (UnitSphere × ℝ)).PairwiseDisjoint (fun b => closedBall b.1 b.2) ∧
      (∑ b ∈ T, b.2) < ε ∧ (∀ x, G x ∈ graphRealization ⊤) ∧
      ∀ x, (∀ b ∈ T, x ∉ ball b.1 b.2) → G x = q x := by
  classical
  let S := L.image fun x => (x,r)
  have hc {b : UnitSphere × ℝ} (hb : b ∈ S) : b.1 ∈ L ∧ b.2 = r := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
    exact ⟨hx,rfl⟩
  have hd : (↑S : Set (UnitSphere × ℝ)).PairwiseDisjoint (fun b => closedBall b.1 b.2) := by
    intro a ha b hb' hne
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb'
    exact closedBall_disjoint_closedBall (hsep _ hx _ hy (fun he => hne (he ▸ rfl)))
  choose g hg heq using fun b : S => (hc b.property).2.symm ▸ hfill b.val.1 (hc b.property).1
  let f (b : UnitSphere × ℝ) := if h : b ∈ S then g ⟨b,h⟩ else F
  have hfg {b} (h : b ∈ S) : f b = g ⟨b,h⟩ := dite_eq_left h
  obtain ⟨G,hG,hout⟩ := paste_ball_fillings F S f hd (fun b h => (hfg h).symm ▸ heq ⟨b,h⟩)
  have hpos (b) (h : b ∈ B ∪ S) : 0 < b.2 := (Finset.mem_union.mp h).elim (hb b) (fun h => (hc h).2.symm ▸ hr)
  have hs : ∑ b ∈ S, b.2 = L.card * r := by
    rw [Finset.sum_image (by intro a _ b _ he; exact congrArg Prod.fst he)]
    simp
  have hrad : (∑ b ∈ B ∪ S, b.2) < min (1/2) (ε/2) := by
    have H := Finset.sum_union_inter (s₁ := B) (s₂ := S) (f := fun b : UnitSphere × ℝ => b.2)
    have hn : 0 ≤ ∑ b ∈ B ∩ S, b.2 := Finset.sum_nonneg fun b h => (hb b (Finset.mem_inter.mp h).1).le
    linarith
  obtain ⟨T,ht,hdis,hcov,hmass⟩ := merge_sphere_caps _ hpos ((lt_min_iff.mp hrad).1)
  refine ⟨T,G,ht,hdis,by linarith [(lt_min_iff.mp hrad).2],?_,?_⟩
  · intro x
    by_cases h : ∃ b ∈ S, x ∈ closedBall b.1 b.2
    · obtain ⟨b,hm,hx⟩ := h
      rw [hG b hm hx,hfg hm]
      exact hg ⟨b,hm⟩ hx
    · have ho (b) (hb : b ∈ S) : x ∉ ball b.1 b.2 := fun hx => h ⟨b,hb,ball_subset_closedBall hx⟩
      rw [hout x ho]
      exact hF x (fun a ha => ho (a,r) (Finset.mem_image_of_mem _ ha))
  · intro x hx
    have ho (b) (hb' : b ∈ B ∪ S) : x ∉ ball b.1 b.2 := by
      intro hm
      obtain ⟨t,ht,hxt⟩ := mem_iUnion₂.mp (hcov (mem_iUnion₂.mpr ⟨b,hb',hm⟩))
      exact hx t ht hxt
    exact (hout x (fun b h => ho b (Finset.mem_union_right _ h))).trans
      (he x (fun b h => ho b (Finset.mem_union_left _ h)))

/-- Small inner caps about all cyclic centers cannot all have fillable
boundaries after the forest patches on their complement have been filled. -/
theorem exists_unfillable_core_cap (C : SpherePalette 5) {α : ℝ} (hα : 0 < α) (hcut : 5*α < 1)
    (L : Finset UnitSphere) (hL : ∀ x, x ∉ L → (persistentGraph C x).IsAcyclic)
    (R : UnitSphere → ℝ) (hR : ∀ x, 0 < R x) (hpatch : ∀ x, PairPatch C x (R x)) :
    ∃ δ > 0, ∀ {r : ℝ}, 0 < r → (L.card*r < δ) →
      (∀ a ∈ L, ∀ b ∈ L, a ≠ b → r+r < dist a b) → ∀ {ε : ℝ}, 0 < ε →
      ∀ᶠ n in atTop, ∃ (p : UnitSphere) (B : Finset (UnitSphere × ℝ)) (F : C(UnitSphere,Fin 5 → ℝ)),
        p ∈ L ∧ ¬ CapFills p r F ∧ (∀ b ∈ B, 0 < b.2) ∧
        (↑B : Set (UnitSphere × ℝ)).PairwiseDisjoint (fun b => closedBall b.1 b.2) ∧ (∑ b ∈ B, b.2) < ε ∧
        (∀ x, (∀ a ∈ L, x ∉ ball a r) → F x ∈ graphRealization ⊤) ∧
        (∀ x, (∀ b ∈ B, x ∉ ball b.1 b.2) → F x = sphereThreshold C n hcut x) ∧
        ∀ a ∈ L, ∀ x ∈ closedBall a (R a/2), (∀ b ∈ B, x ∉ ball b.1 b.2) →
          F x ∈ graphRealization (persistentGraph C a) := by
  classical
  obtain ⟨d,hd,hdef⟩ := sphere_graph_defect C hα hcut
  let δ := (min (1/2) (d/2))/2
  have hδ : 0 < δ := half_pos (lt_min (by norm_num) (half_pos hd))
  refine ⟨δ,hδ,?_⟩
  intro r hr hr' hsep ε hε
  let K := (⋃ a ∈ L, ball a r)ᶜ
  have hK : IsCompact K := (isOpen_iUnion (fun a => isOpen_iUnion (fun _ => isOpen_ball (x := a) (ε := r)))).isClosed_compl.isCompact
  have hforest (x) (hx : x ∈ K) : (persistentGraph C x).IsAcyclic := hL x (fun h =>
    hx (mem_iUnion₂.mpr ⟨x,h,mem_ball_self hr⟩))
  filter_upwards [hdef,forest_patches_on_compact C hK hforest L R hR hpatch hα hcut (lt_min hδ hε)] with n h hn
  obtain ⟨B,F,hb,hdis,hs,hF,he,hgraph⟩ := hn
  have hF' (x) (hx : ∀ a ∈ L, x ∉ ball a r) := hF (show x ∈ K from fun hm => by
    obtain ⟨a,ha,hxa⟩ := mem_iUnion₂.mp hm
    exact hx a ha hxa)
  have hnfill : ∃ p ∈ L, ¬ CapFills p r F := by
    by_contra! hfill
    obtain ⟨T,G,ht,hdis',hmass,hval,hagree⟩ := fill_core_caps L hr hsep B hb F _ hF' he hfill
      (ε := d) (by have h₁ : (∑ b ∈ B, b.2) < min (1/2) (d/2)/2 := (lt_min_iff.mp hs).1
                   change L.card*r < min (1/2) (d/2)/2 at hr'
                   linarith)
    exact h T G ht hdis' hmass hval hagree
  obtain ⟨p,hp,hno⟩ := hnfill
  exact ⟨p,B,F,hp,hno,hb,hdis,(lt_min_iff.mp hs).2,hF',he,hgraph⟩

end Lemmata.ThreeSpaceNine
