module

public import Lemmata.ThreeSpaceNine.GraphSpace
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Topology.Homotopy.Contractible

/-!
Adapted from OpenAI's Lean formalization of plane coloring, revision
3344da59991ed94f9ba711217b29c1d760badfa6, under the Apache License 2.0.
The leaf retraction and contraction proofs from DiskExtension.lean are
placed in the entry namespace and ported to the archive module system.
-/

@[expose] public section

namespace Lemmata.ThreeSpaceNine
noncomputable section

open scoped Classical
open Set Topology ContinuousMap
universe u

/-- Linear transfer of a leaf coordinate along its unique incident edge. -/
def graphLeafMove {V : Type u} (v w : V) (t : ℝ) (p : V → ℝ) : V → ℝ :=
  p+(t*p v) • (graphVertex w-graphVertex v)
lemma continuous_graphLeafMove {V : Type u} (v w : V) :
    Continuous (fun tp : ℝ × (V → ℝ) => graphLeafMove v w tp.1 tp.2) := by
  apply continuous_pi
  intro i
  change Continuous (fun tp : ℝ × (V → ℝ) => tp.2 i + (tp.1 * tp.2 v) * (graphVertex w i-graphVertex v i))
  fun_prop
@[simp] lemma graphLeafMove_zero {V : Type u} (v w : V) (p : V → ℝ) : graphLeafMove v w 0 p=p := by
  simp [graphLeafMove]
lemma graphLeafMove_of_zero {V : Type u} (v w : V) (p : V → ℝ) (hp : p v=0) (t : ℝ) :
    graphLeafMove v w t p=p := by simp [graphLeafMove,hp]
lemma graphLeafMove_edge {V : Type u} {v w : V} (hvw : v≠w) (t s : ℝ) :
    graphLeafMove v w t (graphEdgePoint v w s)=graphEdgePoint v w (s+t*(1-s)) := by
  ext i
  by_cases hi : i=v
  · subst i; simp [graphLeafMove,graphEdgePoint,graphVertex,hvw]; ring
  · by_cases hj : i=w
    · subst i; simp [graphLeafMove,graphEdgePoint,graphVertex,hvw,Ne.symm hvw]
    · simp [graphLeafMove,graphEdgePoint,graphVertex,hi,hj,hvw]
lemma graphLeafMove_vertex {V : Type u} {v w : V} (hvw : v≠w) (t : ℝ) :
    graphLeafMove v w t (graphVertex v)=graphEdgePoint v w t := by
  simpa using graphLeafMove_edge hvw t 0
lemma graphLeafMove_mem {V : Type u} {G : SimpleGraph V} {v w : V}
    (hvw : G.Adj v w) (hleaf : ∀i,G.Adj v i → i=w)
    {p : V → ℝ} (hp : p∈graphRealization G) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    graphLeafMove v w t p∈graphRealization G := by
  obtain ⟨a,b,hab,s,hs,rfl⟩ := hp
  by_cases ha : a=v
  · subst a
    by_cases hb : b=v
    · subst b
      rw [graphEdgePoint_self,graphLeafMove_vertex hvw.ne]
      exact graphEdgePoint_mem (.inr hvw) ht
    · have : b=w := hleaf b (hab.resolve_left (Ne.symm hb))
      subst b
      rw [graphLeafMove_edge hvw.ne]
      apply graphEdgePoint_mem (.inr hvw)
      constructor
      · nlinarith [hs.1,hs.2,ht.1,ht.2]
      · nlinarith [hs.1,hs.2,ht.1,ht.2]
  · by_cases hb : b=v
    · subst b
      have haw : a=w := hleaf a ((hab.resolve_left ha).symm)
      subst a
      rw [graphEdgePoint_swap,graphLeafMove_edge hvw.ne]
      apply graphEdgePoint_mem (.inr hvw)
      constructor <;> nlinarith [hs.1,hs.2,ht.1,ht.2]
    · rw [graphLeafMove_of_zero v w _ (by simp [graphEdgePoint,graphVertex,Ne.symm ha,Ne.symm hb])]
      exact graphEdgePoint_mem hab hs
lemma graphLeafMove_one_at {V : Type u} {v w : V} (hvw : v≠w) (p : V → ℝ) :
    graphLeafMove v w 1 p v=0 := by
  simp [graphLeafMove,graphVertex,hvw]

def graphDrop {V : Type u} (v : V) (p : V → ℝ) : {i : V // i≠v} → ℝ := fun i => p i

def graphLift {V : Type u} (v : V) (p : {i : V // i≠v} → ℝ) : V → ℝ :=
  fun i => if hi : i≠v then p ⟨i,hi⟩ else 0
lemma continuous_graphDrop {V : Type u} (v : V) : Continuous (graphDrop v) :=
  continuous_pi fun i => continuous_apply i.val
lemma continuous_graphLift {V : Type u} (v : V) : Continuous (graphLift v) := by
  apply continuous_pi
  intro i
  by_cases hi : i≠v
  · simpa [graphLift,hi] using (continuous_apply (⟨i,hi⟩ : {i : V // i≠v}))
  · simpa [graphLift,hi] using (continuous_const : Continuous (fun _ : ({i : V // i≠v} → ℝ) => (0:ℝ)))
@[simp] lemma graphLift_drop {V : Type u} (v : V) (p : V → ℝ) (hp : p v=0) :
    graphLift v (graphDrop v p)=p := by
  ext i
  by_cases hi : i=v
  · subst i; simp [graphLift,hp]
  · simp [graphLift,graphDrop,hi]
@[simp] lemma graphDrop_lift {V : Type u} (v : V) (p : {i : V // i≠v} → ℝ) :
    graphDrop v (graphLift v p)=p := by
  ext i; simp [graphDrop,graphLift,i.property]
lemma graphDrop_vertex {V : Type u} {v a : V} (ha : a≠v) :
    graphDrop v (graphVertex a)=graphVertex (⟨a,ha⟩ : {i : V // i≠v}) := by
  ext i; simp [graphDrop,graphVertex,Subtype.ext_iff]
lemma graphDrop_edge {V : Type u} {v a b : V} (ha : a≠v) (hb : b≠v) (t : ℝ) :
    graphDrop v (graphEdgePoint a b t)=graphEdgePoint (⟨a,ha⟩ : {i : V // i≠v}) ⟨b,hb⟩ t := by
  ext i; simp [graphDrop,graphEdgePoint,graphVertex,Subtype.ext_iff]
lemma graphLift_vertex {V : Type u} (v : V) (a : {i : V // i≠v}) :
    graphLift v (graphVertex a)=graphVertex a.val := by
  ext i
  by_cases hi : i=v
  · subst i; simp [graphLift,graphVertex,Ne.symm a.property]
  · simp [graphLift,graphVertex,hi,Subtype.ext_iff]
lemma graphLift_edge {V : Type u} (v : V) (a b : {i : V // i≠v}) (t : ℝ) :
    graphLift v (graphEdgePoint a b t)=graphEdgePoint a.val b.val t := by
  ext i
  by_cases hi : i=v
  · subst i; simp [graphLift,graphEdgePoint,graphVertex,Ne.symm a.property,Ne.symm b.property]
  · simp [graphLift,graphEdgePoint,graphVertex,hi,Subtype.ext_iff]
lemma graphLift_mem {V : Type u} {G : SimpleGraph V} (v : V) {p : {i : V // i≠v} → ℝ}
    (hp : p∈graphRealization (G.induce {i | i≠v})) : graphLift v p∈graphRealization G := by
  obtain ⟨a,b,hab,t,ht,rfl⟩ := hp
  rw [graphLift_edge]
  exact graphEdgePoint_mem (hab.imp (congrArg Subtype.val) id) ht
lemma graphDrop_mem {V : Type u} {G : SimpleGraph V} (v : V) {p : V → ℝ}
    (hp : p∈graphRealization G) (hz : p v=0) :
    graphDrop v p∈graphRealization (G.induce {i | i≠v}) := by
  obtain ⟨a,b,hab,t,ht,rfl⟩ := hp
  by_cases ha : a=v
  · subst a
    by_cases hb : b=v
    · subst b
      simp [graphEdgePoint,graphVertex] at hz
    · have he : t=1 := by
        have : 1-t=0 := by simpa [graphEdgePoint,graphVertex,Ne.symm hb] using hz
        linarith
      subst t
      rw [graphEdgePoint_one,graphDrop_vertex hb]
      exact graphVertex_mem _ _
  · by_cases hb : b=v
    · subst b
      have he : t=0 := by simpa [graphEdgePoint,graphVertex,Ne.symm ha] using hz
      subst t
      rw [graphEdgePoint_zero,graphDrop_vertex ha]
      exact graphVertex_mem _ _
    · rw [graphDrop_edge ha hb]
      exact graphEdgePoint_mem (hab.imp (fun h => Subtype.ext h) id) ht

def graphLeafRetraction {V : Type u} {G : SimpleGraph V} {v w : V}
    (hvw : G.Adj v w) (hleaf : ∀i,G.Adj v i → i=w) :
    C(GraphSpace G, GraphSpace (G.induce {i | i≠v})) where
  toFun p := ⟨graphDrop v (graphLeafMove v w 1 p.val),
    graphDrop_mem v (graphLeafMove_mem hvw hleaf p.property (by norm_num))
      (graphLeafMove_one_at hvw.ne p.val)⟩
  continuous_toFun := (continuous_graphDrop v |>.comp
    ((continuous_graphLeafMove v w).comp (continuous_const.prodMk continuous_subtype_val))).subtype_mk _

def graphLeafInclusion {V : Type u} (G : SimpleGraph V) (v : V) :
    C(GraphSpace (G.induce {i | i≠v}), GraphSpace G) where
  toFun p := ⟨graphLift v p.val,graphLift_mem v p.property⟩
  continuous_toFun := ((continuous_graphLift v).comp continuous_subtype_val).subtype_mk _

def graphLeafHomotopy {V : Type u} {G : SimpleGraph V} {v w : V}
    (hvw : G.Adj v w) (hleaf : ∀i,G.Adj v i → i=w) :
    (ContinuousMap.id (GraphSpace G)).Homotopy
      ((graphLeafInclusion G v).comp (graphLeafRetraction hvw hleaf)) where
  toFun tp := ⟨graphLeafMove v w tp.1.val tp.2.val,
    graphLeafMove_mem hvw hleaf tp.2.property tp.1.property⟩
  continuous_toFun := ((continuous_graphLeafMove v w).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left p := by apply Subtype.ext; exact graphLeafMove_zero v w p.val
  map_one_left p := by
    apply Subtype.ext
    exact (graphLift_drop v _ (graphLeafMove_one_at hvw.ne p.val)).symm

private lemma graphTree_contractible_aux (n : ℕ) :
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), Fintype.card V=n →
      G.IsTree → ContractibleSpace (GraphSpace G) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V inst G hcard hG
    rcases subsingleton_or_nontrivial V with hSS|hNT
    · let := hSS
      obtain ⟨a⟩ := hG.nonempty
      let : Nonempty (GraphSpace G) := ⟨⟨graphVertex a,graphVertex_mem G a⟩⟩
      let : Subsingleton (GraphSpace G) := ⟨fun p q => Subtype.ext (by
        have hp := p.property
        have hq := q.property
        simp only [graphRealization_singleton G a,mem_singleton_iff] at hp hq
        exact hp.trans hq.symm)⟩
      infer_instance
    · let := hNT
      obtain ⟨v,hv⟩ := hG.exists_vert_degree_one_of_nontrivial
      obtain ⟨w,hvw,hleaf⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
      let W := {i : V // i≠v}
      let G' : SimpleGraph W := G.induce {i | i≠v}
      have hs : ({v}ᶜ : Set V)={i | i≠v} := by ext i; simp
      have hconn : G'.Connected := by
        have hh := hG.connected.induce_compl_singleton_of_degree_eq_one hv
        rwa [hs] at hh
      have hac : G'.IsAcyclic := hG.isAcyclic.induce _
      have hlt : Fintype.card W<n := by
        rw [←hcard]
        apply Fintype.card_lt_of_injective_not_surjective (Subtype.val : W → V) Subtype.val_injective
        intro hh
        obtain ⟨i,hi⟩ := hh v
        exact i.property hi
      let : ContractibleSpace (GraphSpace G') := ih _ hlt W G' rfl ⟨hconn,hac⟩
      have hn := ((id_nullhomotopic (GraphSpace G')).comp_left
        (graphLeafRetraction hvw hleaf)).comp_right (graphLeafInclusion G v)
      obtain ⟨a,ha⟩ := hn
      apply (contractible_iff_id_nullhomotopic _).mpr
      refine ⟨a,ContinuousMap.Homotopic.trans ⟨graphLeafHomotopy hvw hleaf⟩ ?_⟩
      simpa only [ContinuousMap.id_comp] using ha

/-- Genuine contraction of the geometric probability-simplex realization of a finite tree. -/
theorem graphTree_contractible {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) :
    ContractibleSpace (GraphSpace G) := graphTree_contractible_aux _ V G rfl hG

end
end Lemmata.ThreeSpaceNine
