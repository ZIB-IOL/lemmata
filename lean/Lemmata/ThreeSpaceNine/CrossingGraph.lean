module

public import Lemmata.ThreeSpaceNine.GraphCuts
public import Mathlib.Topology.UrysohnsLemma

/-!
Adapted from OpenAI's plane-coloring formalization, revision
3344da59991ed94f9ba711217b29c1d760badfa6, under the Apache License 2.0.
The generic finite-graph and fiber-separation results are extracted for
use on spherical annuli and ported to the archive module system.
-/

@[expose] public section

namespace Lemmata.ThreeSpaceNine
noncomputable section

open scoped Classical
open Set Topology ContinuousMap
universe u v w

/-- Finite closed-cover pasting, with the actual glued continuous map. -/
def closedCoverMap {X : Type u} {Y : Type v} {ι : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [Finite ι]
    (S : ι → Set X) (hS : ∀i,IsClosed (S i)) (hc : ⋃i,S i=univ)
    (f : ∀i,C(S i,Y))
    (hf : ∀i j x (hi : x∈S i) (hj : x∈S j), f i ⟨x,hi⟩=f j ⟨x,hj⟩) : C(X,Y) where
  toFun := Set.liftCover S (fun i => f i) hf hc
  continuous_toFun := (locallyFinite_of_finite S).continuous hc hS (fun i => by
    rw [continuousOn_iff_continuous_domRestrict]
    simpa +unfoldPartialApp only [Set.domRestrict,Set.liftCover_coe] using (f i).continuous)
@[simp] lemma closedCoverMap_apply {X : Type u} {Y : Type v} {ι : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [Finite ι]
    (S : ι → Set X) (hS : ∀i,IsClosed (S i)) (hc : ⋃i,S i=univ)
    (f : ∀i,C(S i,Y))
    (hf : ∀i j x (hi : x∈S i) (hj : x∈S j), f i ⟨x,hi⟩=f j ⟨x,hj⟩)
    {i : ι} (x : S i) : closedCoverMap S hS hc f hf x=f i x := by
  change Set.liftCover S (fun i => f i) hf hc x=f i x
  exact Set.liftCover_coe x

/-- The compact contact partition used in the manuscript's annular-crossing proof.
This reuses Mathlib's Hausdorff component quotient and its profinite separation theorem. -/
lemma compact_component_partition {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {I O : Set X} (hI : IsCompact I) (hO : IsCompact O)
    (hno : ∀x∈I, Disjoint (connectedComponent x) O) :
    ∃Z₁ Z₂ : Set X, IsCompact Z₁ ∧ IsCompact Z₂ ∧ Disjoint Z₁ Z₂ ∧
      Z₁∪Z₂=univ ∧ I⊆Z₁ ∧ O⊆Z₂ := by
  let q : X → ConnectedComponents X := ConnectedComponents.mk
  have hq : Continuous q := ConnectedComponents.continuous_coe
  have hid : Disjoint (q '' I) (q '' O) := by
    apply disjoint_left.mpr
    rintro z ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have hxy : y∈connectedComponent x := ConnectedComponents.coe_eq_coe'.mp he
    exact Set.disjoint_left.mp (hno x hx) hxy hy
  have hsub : q '' I⊆(q '' O)ᶜ := Set.disjoint_left.mp hid
  obtain ⟨C,hC,hIC,hCO⟩ := exists_clopen_of_closed_subset_open
    (hI.image hq).isClosed (hO.image hq).isClosed.isOpen_compl hsub
  refine ⟨q ⁻¹' C,q ⁻¹' Cᶜ,(hC.isClosed.preimage hq).isCompact,
    (hC.compl.isClosed.preimage hq).isCompact,?_,?_,?_,?_⟩
  · exact disjoint_compl_right.preimage q
  · simp only [←preimage_union,union_compl_self,preimage_univ]
  · intro x hx
    exact hIC ⟨x,hx,rfl⟩
  · intro x hx hxc
    exact hCO hxc ⟨x,hx,rfl⟩

/-- A compact connected fiber joins both designated boundary sets. -/
def FiberCrosses {X : Type u} {Y : Type v} [TopologicalSpace X]
    (f : X → Y) (A B : Set X) (b : Y) : Prop :=
  ∃K : Set X, IsCompact K ∧ IsConnected K ∧ K⊆f ⁻¹' {b} ∧
    (K∩A).Nonempty ∧ (K∩B).Nonempty
lemma fiberCrosses_symm {X : Type u} {Y : Type v} [TopologicalSpace X]
    {f : X → Y} {A B : Set X} {b : Y} (h : FiberCrosses f A B b) : FiberCrosses f B A b := by
  obtain ⟨K,hK,hC,hf,hA,hB⟩ := h
  exact ⟨K,hK,hC,hf,hB,hA⟩
lemma compact_fiber_partition {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [T2Space X] [T1Space Y]
    (f : C(X,Y)) {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (b : Y)
    (hn : ¬FiberCrosses f A B b) :
    ∃K₀ K₁ : Set X, IsCompact K₀ ∧ IsCompact K₁ ∧ Disjoint K₀ K₁ ∧
      K₀∪K₁=f ⁻¹' {b} ∧ Disjoint K₀ B ∧ Disjoint K₁ A := by
  let F : Set X := f ⁻¹' {b}
  have hF : IsClosed F := isClosed_singleton.preimage f.continuous
  let : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  let I : Set F := Subtype.val ⁻¹' A
  let O : Set F := Subtype.val ⁻¹' B
  have hI : IsCompact I := (hA.preimage continuous_subtype_val).isCompact
  have hO : IsCompact O := (hB.preimage continuous_subtype_val).isCompact
  have hno : ∀x∈I,Disjoint (connectedComponent x) O := by
    intro x hx
    apply disjoint_left.mpr
    intro y hy hOy
    apply hn
    refine ⟨Subtype.val '' connectedComponent x,
      isClosed_connectedComponent.isCompact.image continuous_subtype_val,
      isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,?_,?_,?_⟩
    · rintro z ⟨w,hw,rfl⟩; exact w.property
    · exact ⟨x.val,⟨⟨x,mem_connectedComponent,rfl⟩,hx⟩⟩
    · exact ⟨y.val,⟨⟨y,hy,rfl⟩,hOy⟩⟩
  obtain ⟨Z₀,Z₁,hZ₀,hZ₁,hd,hcov,hIZ,hOZ⟩ := compact_component_partition hI hO hno
  refine ⟨Subtype.val '' Z₀,Subtype.val '' Z₁,hZ₀.image continuous_subtype_val,
    hZ₁.image continuous_subtype_val,?_,?_,?_,?_⟩
  · apply disjoint_left.mpr
    rintro x ⟨y,hy,rfl⟩ ⟨z,hz,he⟩
    have hh : z=y := Subtype.ext he
    subst z
    exact disjoint_left.mp hd hy hz
  · rw [←image_union,hcov]
    ext x
    constructor
    · rintro ⟨y,_,rfl⟩; exact y.property
    · intro hx; exact ⟨⟨x,hx⟩,mem_univ _,rfl⟩
  · apply disjoint_left.mpr
    rintro z ⟨x,hx,rfl⟩ hz
    exact disjoint_left.mp hd hx (hOZ hz)
  · apply disjoint_left.mpr
    rintro z ⟨x,hx,rfl⟩ hz
    exact disjoint_left.mp hd (hIZ hz) hx

/-- All finitely many non-crossing bad fibers can simultaneously be separated,
 with the prescribed inner/outer closed sets on opposite sides. -/
theorem finite_fiber_separation {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [T2Space X] [T1Space Y]
    (f : C(X,Y)) {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B)
    (S : Finset Y) (hn : ∀b∈S,¬FiberCrosses f A B b) :
    ∃C₀ C₁ : Set X, IsCompact C₀ ∧ IsCompact C₁ ∧ Disjoint C₀ C₁ ∧
      A⊆C₀ ∧ B⊆C₁ ∧ f ⁻¹' (↑S : Set Y)⊆C₀∪C₁ := by
  choose K₀ K₁ hK using (fun b : S => compact_fiber_partition f hA hB b.val (hn b.val b.property))
  let Z₀ : Set X := ⋃b : S,K₀ b
  let Z₁ : Set X := ⋃b : S,K₁ b
  have hz₀ : IsCompact Z₀ := isCompact_iUnion fun b => (hK b).1
  have hz₁ : IsCompact Z₁ := isCompact_iUnion fun b => (hK b).2.1
  have hsub₀ (b : S) : K₀ b⊆f ⁻¹' {b.val} := by
    rw [←(hK b).2.2.2.1]; exact subset_union_left
  have hsub₁ (b : S) : K₁ b⊆f ⁻¹' {b.val} := by
    rw [←(hK b).2.2.2.1]; exact subset_union_right
  have h01 : Disjoint Z₀ Z₁ := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨b,hb⟩ := mem_iUnion.mp hx
    obtain ⟨c,hc⟩ := mem_iUnion.mp hy
    have he : b=c := Subtype.ext ((hsub₀ b hb).symm.trans (hsub₁ c hc))
    subst c
    exact disjoint_left.mp (hK b).2.2.1 hb hc
  have h0B : Disjoint Z₀ B := by
    apply disjoint_left.mpr
    intro x hx hB
    obtain ⟨b,hb⟩ := mem_iUnion.mp hx
    exact disjoint_left.mp (hK b).2.2.2.2.1 hb hB
  have h1A : Disjoint Z₁ A := by
    apply disjoint_left.mpr
    intro x hx hA
    obtain ⟨b,hb⟩ := mem_iUnion.mp hx
    exact disjoint_left.mp (hK b).2.2.2.2.2 hb hA
  refine ⟨A∪Z₀,B∪Z₁,hA.isCompact.union hz₀,hB.isCompact.union hz₁,?_,subset_union_left,subset_union_left,?_⟩
  · exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hd,h1A.symm⟩,
      disjoint_union_right.mpr ⟨h0B,h01⟩⟩
  · intro x hx
    let b : S := ⟨f x,hx⟩
    have hh : x∈K₀ b∪K₁ b := by rw [(hK b).2.2.2.1]; rfl
    rcases hh with hh|hh
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨b,hh⟩))
    · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨b,hh⟩))

/-- Patch a map across separated bad fibers. Only the intervening values need lie in
 a contractible subspace; the map is kept on one closed set and made constant on the other. -/
theorem contractible_patch {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] [NormalSpace X] (D : Set Y) [ContractibleSpace D]
    (f : C(X,Y)) {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B)
    (hg : ∀x,x∉A → x∉B → f x∈D) :
    ∃a : D, ∃g : C(X,Y), EqOn g (fun _ => a.val) A ∧ EqOn g f B ∧
      ∀x,g x=f x ∨ g x∈D := by
  obtain ⟨t,htB,htA,ht⟩ := exists_continuous_zero_one_of_isClosed hB hA hd.symm
  obtain ⟨a,⟨H⟩⟩ := id_nullhomotopic D
  let S : Fin 3 → Set X := ![{x | t x≤1/3},{x | 1/3≤t x ∧ t x≤2/3},{x | 2/3≤t x}]
  have hS : ∀i,IsClosed (S i) := by
    intro i
    fin_cases i
    · exact isClosed_le t.continuous continuous_const
    · exact (isClosed_le continuous_const t.continuous).inter
        (isClosed_le t.continuous continuous_const)
    · exact isClosed_le continuous_const t.continuous
  have hc : ⋃i,S i=univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    by_cases h0 : t x≤1/3
    · exact ⟨0,h0⟩
    by_cases h1 : t x≤2/3
    · exact ⟨1,⟨(not_le.mp h0).le,h1⟩⟩
    · exact ⟨2,(not_le.mp h1).le⟩
  have hgood (x : S 1) : f x.val∈D := by
    apply hg
    · intro hx
      have he : t x.val=1 := htA hx
      have hh : t x.val≤2/3 := x.property.2
      linarith
    · intro hx
      have he : t x.val=0 := htB hx
      have hh : 1/3≤t x.val := x.property.1
      linarith
  have hτmem (x : S 1) : 3*t x.val-1∈unitInterval := by
    constructor
    · linarith [x.property.1]
    · linarith [x.property.2]
  let τ : C(S 1,unitInterval) := ⟨fun x => ⟨3*t x.val-1,hτmem x⟩,
    ((continuous_const.mul (t.continuous.comp continuous_subtype_val)).sub continuous_const).subtype_mk hτmem⟩
  let φ₁ : C(S 1,Y) := ⟨fun x => (H (τ x,⟨f x.val,hgood x⟩)).val,
    continuous_subtype_val.comp (H.continuous.comp (τ.continuous.prodMk
      ((f.continuous.comp continuous_subtype_val).subtype_mk hgood)))⟩
  let φ : ∀i,C(S i,Y) := fun i => Fin.cases (f.restrict (S 0))
    (fun j => Fin.cases φ₁ (fun j => ContinuousMap.const (S j.succ.succ) a.val) j) i
  have h01 (x : X) (h0 : x∈S 0) (h1 : x∈S 1) : φ 0 ⟨x,h0⟩=φ 1 ⟨x,h1⟩ := by
    have he : t x=1/3 := le_antisymm h0 h1.1
    have hτ : τ ⟨x,h1⟩=0 := by apply Subtype.ext; change 3*t x-1=0; rw [he]; norm_num
    change f x=(H (τ ⟨x,h1⟩,⟨f x,hgood ⟨x,h1⟩⟩)).val
    rw [hτ]
    exact congrArg Subtype.val (H.map_zero_left ⟨f x,hgood ⟨x,h1⟩⟩) |>.symm
  have h12 (x : X) (h1 : x∈S 1) (h2 : x∈S 2) : φ 1 ⟨x,h1⟩=φ 2 ⟨x,h2⟩ := by
    have he : t x=2/3 := le_antisymm h1.2 h2
    have hτ : τ ⟨x,h1⟩=1 := by apply Subtype.ext; change 3*t x-1=1; rw [he]; norm_num
    change (H (τ ⟨x,h1⟩,⟨f x,hgood ⟨x,h1⟩⟩)).val=a.val
    rw [hτ]
    exact congrArg Subtype.val (H.map_one_left ⟨f x,hgood ⟨x,h1⟩⟩)
  have hφ : ∀i j x (hi : x∈S i) (hj : x∈S j),φ i ⟨x,hi⟩=φ j ⟨x,hj⟩ := by
    intro i j x hi hj
    fin_cases i <;> fin_cases j
    · rfl
    · exact h01 x hi hj
    · have h0 : t x≤1/3 := hi; have h2 : 2/3≤t x := hj; linarith
    · exact (h01 x hj hi).symm
    · rfl
    · exact h12 x hi hj
    · have h0 : t x≤1/3 := hj; have h2 : 2/3≤t x := hi; linarith
    · exact (h12 x hj hi).symm
    · rfl
  refine ⟨a,closedCoverMap S hS hc φ hφ,?_,?_,?_⟩
  · intro x hx
    have hx2 : x∈S 2 := by change 2/3≤t x; rw [htA hx]; norm_num
    exact closedCoverMap_apply S hS hc φ hφ ⟨x,hx2⟩
  · intro x hx
    have hx0 : x∈S 0 := by change t x≤1/3; rw [htB hx]; norm_num
    exact closedCoverMap_apply S hS hc φ hφ ⟨x,hx0⟩
  · intro x
    obtain ⟨i,hi⟩ := iUnion_eq_univ_iff.mp hc x
    rw [closedCoverMap_apply S hS hc φ hφ ⟨x,hi⟩]
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (H (τ ⟨x,hi⟩,⟨f x,hgood ⟨x,hi⟩⟩)).property
    · exact Or.inr a.property

/-- Edges whose midpoint fibers contain a compact continuum joining the two boundaries. -/
def crossingGraph {X : Type u} {V : Type v} [TopologicalSpace X]
    (f : X → V → ℝ) (A B : Set X) : SimpleGraph V where
  Adj i j := i≠j ∧ FiberCrosses f A B (graphEdgePoint i j (1/2))
  symm := ⟨by
    intro i j h
    refine ⟨h.1.symm,?_⟩
    have he : graphEdgePoint j i (1/2)=graphEdgePoint i j (1/2) := by
      convert graphEdgePoint_swap j i (1/2) using 1; norm_num
    rw [he]; exact h.2⟩
  loopless := ⟨by intro i h; exact h.1 rfl⟩
/-- If the crossing edges form a forest, the boundary map can be patched to a constant
 on the inner closed set, unchanged on the outer closed set. This replaces the graph-word
 and winding detour for the existential interface-cycle producer. -/
theorem graph_forest_patch {X : Type u} {V : Type v} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Fintype V] [Nonempty V]
    (f : C(X,GraphSpace (⊤ : SimpleGraph V))) {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B)
    (hforest : (crossingGraph (fun x => (f x).val) A B).IsAcyclic) :
    ∃a : GraphSpace (⊤ : SimpleGraph V), ∃g : C(X,GraphSpace (⊤ : SimpleGraph V)),
      EqOn g (fun _ => a) A ∧ EqOn g f B := by
  let G := crossingGraph (fun x => (f x).val) A B
  obtain ⟨T,hGT,_,hT⟩ := SimpleGraph.connected_top.exists_isTree_le_of_le_of_isAcyclic
    (show G≤⊤ from le_top) hforest
  let f₀ : C(X,V → ℝ) := ⟨fun x => (f x).val,continuous_subtype_val.comp f.continuous⟩
  let S : Finset (V → ℝ) := ((Finset.univ : Finset (V×V)).filter
    (fun a => a.1≠a.2 ∧ ¬T.Adj a.1 a.2)).image (fun a => graphEdgePoint a.1 a.2 (1/2))
  have hn : ∀b∈S,¬FiberCrosses f₀ A B b := by
    intro b hb
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hb
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hij
    intro hh
    exact hij.2 (hGT ⟨hij.1,hh⟩)
  obtain ⟨C₀,C₁,hC₀,hC₁,hCd,hAC,hBC,hSC⟩ := finite_fiber_separation f₀ hA hB hd S hn
  let : ContractibleSpace (GraphCutSpace T) := graphCut_contractible hT
  have hg : ∀x,x∉C₀ → x∉C₁ → f₀ x∈graphCutRealization T := by
    intro x hx₀ hx₁
    refine ⟨(f x).property,?_⟩
    intro i j hij hTij he
    have hm : f₀ x∈S := Finset.mem_image.mpr ⟨(i,j),by simp [hij,hTij],he.symm⟩
    rcases hSC hm with hh|hh
    · exact hx₀ hh
    · exact hx₁ hh
  obtain ⟨a,g,hgA,hgB,hgR⟩ := contractible_patch (graphCutRealization T) f₀ hC₀.isClosed hC₁.isClosed hCd hg
  have hgr (x : X) : g x∈graphRealization (⊤ : SimpleGraph V) := by
    rcases hgR x with hh|hh
    · rw [hh]; exact (f x).property
    · exact hh.1
  let g' : C(X,GraphSpace (⊤ : SimpleGraph V)) := ⟨fun x => ⟨g x,hgr x⟩,g.continuous.subtype_mk hgr⟩
  refine ⟨⟨a.val,a.property.1⟩,g',?_,?_⟩
  · intro x hx
    apply Subtype.ext
    exact hgA (hAC hx)
  · intro x hx
    apply Subtype.ext
    exact hgB (hBC hx)

end
end Lemmata.ThreeSpaceNine
