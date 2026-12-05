module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Tactic.Linarith

/-!
Adapted from OpenAI's Lean formalization of plane coloring, revision
3344da59991ed94f9ba711217b29c1d760badfa6, under the Apache License 2.0.
Selected simplex-realization lemmas from GraphRealization.lean are placed in
the entry namespace and ported to the archive module system.
-/

@[expose] public section

namespace Lemmata.ThreeSpaceNine
noncomputable section

open scoped Classical
open Set Topology ContinuousMap
universe u

/-- Standard affine vertices. These are the manuscript's probability-simplex coordinates. -/
def graphVertex {V : Type u} (i : V) : V → ℝ := fun j => if j=i then 1 else 0
/-- Affine parameterization of an edge, including its two vertices. -/
def graphEdgePoint {V : Type u} (i j : V) (t : ℝ) : V → ℝ :=
  (1-t) • graphVertex i + t • graphVertex j
/-- The geometric realization of a simple graph in its probability simplex.
The equal-endpoint option includes isolated vertices. -/
def graphRealization {V : Type u} (G : SimpleGraph V) : Set (V → ℝ) :=
  {p | ∃ i j, (i=j ∨ G.Adj i j) ∧ ∃ t ∈ Icc (0:ℝ) 1, p=graphEdgePoint i j t}
abbrev GraphSpace {V : Type u} (G : SimpleGraph V) := ↥(graphRealization G)
lemma graphEdgePoint_apply {V : Type u} (i j k : V) (t : ℝ) :
    graphEdgePoint i j t k = (1-t)*(if k=i then 1 else 0)+t*(if k=j then 1 else 0) := rfl
@[simp] lemma graphEdgePoint_zero {V : Type u} (i j : V) : graphEdgePoint i j 0=graphVertex i := by
  simp [graphEdgePoint]
@[simp] lemma graphEdgePoint_one {V : Type u} (i j : V) : graphEdgePoint i j 1=graphVertex j := by
  simp [graphEdgePoint]
@[simp] lemma graphEdgePoint_self {V : Type u} (i : V) (t : ℝ) : graphEdgePoint i i t=graphVertex i := by
  rw [graphEdgePoint,←add_smul]; simp
lemma graphEdgePoint_swap {V : Type u} (i j : V) (t : ℝ) :
    graphEdgePoint i j t=graphEdgePoint j i (1-t) := by
  simp [graphEdgePoint,add_comm]
lemma continuous_graphEdgePoint {V : Type u} (i j : V) : Continuous (graphEdgePoint i j) := by
  exact ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)
lemma graphVertex_mem {V : Type u} (G : SimpleGraph V) (i : V) : graphVertex i∈graphRealization G :=
  ⟨i,i,Or.inl rfl,0,by norm_num,by simp⟩
lemma graphEdgePoint_mem {V : Type u} {G : SimpleGraph V} {i j : V} (hij : i=j ∨ G.Adj i j)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : graphEdgePoint i j t∈graphRealization G :=
  ⟨i,j,hij,t,ht,rfl⟩
lemma graphRealization_mono {V : Type u} {G H : SimpleGraph V} (h : G≤H) :
    graphRealization G⊆graphRealization H := by
  rintro p ⟨i,j,hij,t,ht,rfl⟩
  exact ⟨i,j,hij.imp id (fun hh => h hh),t,ht,rfl⟩
lemma graphRealization_nonneg {V : Type u} {G : SimpleGraph V} {p : V → ℝ}
    (hp : p∈graphRealization G) (i : V) : 0≤p i := by
  obtain ⟨a,b,_,t,ht,rfl⟩ := hp
  rw [graphEdgePoint_apply]
  split_ifs <;> nlinarith [ht.1,ht.2]
lemma graphRealization_sum {V : Type u} [Fintype V] {G : SimpleGraph V} {p : V → ℝ}
    (hp : p∈graphRealization G) : ∑ i,p i=1 := by
  obtain ⟨a,b,_,t,_,rfl⟩ := hp
  simp [graphEdgePoint,graphVertex,Finset.sum_add_distrib]
lemma graphRealization_compact {V : Type u} [Finite V] (G : SimpleGraph V) :
    IsCompact (graphRealization G) := by
  have he : graphRealization G = ⋃ (i : V) (j : V) (_ : i=j ∨ G.Adj i j),
      graphEdgePoint i j '' Icc (0:ℝ) 1 := by
    ext p
    simp only [mem_iUnion,mem_image,graphRealization,mem_ofPred_eq]
    constructor
    · rintro ⟨i,j,hij,t,ht,rfl⟩; exact ⟨i,j,hij,t,ht,rfl⟩
    · rintro ⟨i,j,hij,t,ht,rfl⟩; exact ⟨i,j,hij,t,ht,rfl⟩
  rw [he]
  exact isCompact_iUnion fun i => isCompact_iUnion fun j => isCompact_iUnion fun _ =>
    isCompact_Icc.image (continuous_graphEdgePoint i j)
lemma graphRealization_closed {V : Type u} [Finite V] (G : SimpleGraph V) :
    IsClosed (graphRealization G) := (graphRealization_compact G).isClosed
instance graphSpace_compact {V : Type u} [Finite V] (G : SimpleGraph V) : CompactSpace (GraphSpace G) :=
  isCompact_iff_compactSpace.mp (graphRealization_compact G)
lemma graphRealization_singleton {V : Type u} [Subsingleton V] (G : SimpleGraph V) (a : V) :
    graphRealization G={graphVertex a} := by
  ext p
  constructor
  · rintro ⟨i,j,_,t,_,rfl⟩
    simp [Subsingleton.elim i a,Subsingleton.elim j a]
  · rintro rfl
    exact graphVertex_mem G a

lemma graphRealization_of_two_support {V : Type u} [Fintype V]
    {G : SimpleGraph V} {p : V → ℝ} (hn : ∀i,0≤p i) (hs : ∑i,p i=1)
    {a b : V} (hab : a=b ∨ G.Adj a b) (hsupp : ∀j,j≠a → j≠b → p j=0) :
    p∈graphRealization G := by
  by_cases he : a=b
  · subst b
    have ha : p a=1 := by
      have hh : ∑i,p i=p a := Finset.sum_eq_single a (fun i _ hi => hsupp i hi hi) (by simp)
      linarith
    have hp : p=graphVertex a := by
      funext i
      by_cases hi : i=a
      · subst i; simp [graphVertex,ha]
      · simp [graphVertex,hi,hsupp i hi hi]
    rw [hp]; exact graphVertex_mem _ _
  · have he' : b≠a := Ne.symm he
    have hs' : p a+p b=1 := by
      have hh : ∑i∈({a,b} : Finset V),p i=∑i,p i := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
        exact hsupp i hi.1 hi.2
      simpa [he] using hh.trans hs
    refine ⟨a,b,hab,p b,⟨hn _,by linarith [hn a]⟩,?_⟩
    funext i
    rw [graphEdgePoint_apply]
    by_cases hi : i=a
    · subst i; simp [he]; linarith
    · by_cases hj : i=b
      · subst i; simp [he']
      · simp [hi,hj,hsupp i hi hj]

end
end Lemmata.ThreeSpaceNine
