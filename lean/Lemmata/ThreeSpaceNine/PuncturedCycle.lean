module

public import Lemmata.ThreeSpaceNine.GraphCuts
public import Lemmata.ThreeSpaceNine.SphereThreshold
public import Lemmata.ThreeSpaceNine.CycleGraphs

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Metric Set Topology ContinuousMap

/-- Deleting a label from the pentagon leaves edges of a path. Subtract
the deleted label modulo five to put the surviving edges in path order. -/
private theorem cut_pentagon_edges : ∀ a b i : Fin 5, a ≠ i → b ≠ i → {a,b} ∈ cycleEdges true →
    (SimpleGraph.pathGraph 5).Adj (a-i) (b-i) := by decide +kernel

theorem pentagon_tree_off_label (G : SimpleGraph (Fin 5)) (e : Equiv.Perm (Fin 5))
    (hG : ∀ i j, G.Adj (e i) (e j) → {i,j} ∈ cycleEdges true) (v : Fin 5) :
    ∃ T : SimpleGraph (Fin 5), T.IsTree ∧ ∀ i j, i ≠ v → j ≠ v → G.Adj i j → T.Adj i j := by
  let f : Equiv.Perm (Fin 5) := e.symm.trans (Equiv.subRight (e.symm v))
  let T := (SimpleGraph.pathGraph 5).comap f
  refine ⟨T,(SimpleGraph.Iso.comap f _).isTree_iff.mpr (SimpleGraph.isTree_pathGraph.mpr (by decide)),?_⟩
  intro i j hi hj hij
  apply cut_pentagon_edges (e.symm i) (e.symm j) (e.symm v) (e.symm.injective.ne hi) (e.symm.injective.ne hj)
  apply hG
  simpa only [e.apply_symm_apply] using hij

/-- A map into the pentagon which misses a vertex is null-homotopic in
the full graph. Reduce the missing coordinate to zero and renormalize.
Every point stays on its original edge during this deformation. -/
theorem graph_map_null_of_missing_vertex {X : Type*} [TopologicalSpace X] {G T : SimpleGraph (Fin 5)}
    (v : Fin 5) (hT : T.IsTree) (hsub : ∀ i j, i ≠ v → j ≠ v → G.Adj i j → T.Adj i j)
    (f : C(X,GraphSpace (⊤ : SimpleGraph (Fin 5)))) (hf : ∀ x, (f x).val ∈ graphRealization G)
    (hm : ∀ x, (f x).val v < 1) : f.Nullhomotopic := by
  classical
  let w (p : unitInterval × X) (i : Fin 5) := if i=v then (1-p.1.val)*(f p.2).val i else (f p.2).val i
  have hw (i) : Continuous (fun p => w p i) := by
    have hi : Continuous (fun p : unitInterval × X => (f p.2).val i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp (f.continuous.comp continuous_snd))
    by_cases h : i=v
    · have hfac : Continuous (fun p : unitInterval × X => (1:ℝ)-p.1.val) := by fun_prop
      simp only [w,ite_eq_left h]
      exact hfac.mul hi
    · simpa only [w,ite_eq_right h] using hi
  have hn (p i) : 0 ≤ w p i := by
    dsimp only [w]
    split_ifs
    · exact mul_nonneg (sub_nonneg.mpr p.1.property.2) (graphRealization_nonneg (hf _) _)
    · exact graphRealization_nonneg (hf _) _
  have hs (p) : 0 < ∑ i, w p i := by
    have H := graphRealization_sum (hf p.2)
    have h' : ∃ j ≠ v, 0 < (f p.2).val j := by
      by_contra! h
      have hh := Finset.sum_eq_single v (s := Finset.univ) (f := (f p.2).val)
        (fun j _ hj => le_antisymm (h j hj) (graphRealization_nonneg (hf _) _)) (by simp)
      linarith [hm p.2]
    obtain ⟨j,hj,hpos⟩ := h'
    exact Finset.sum_pos' (fun i _ => hn p i) ⟨j,Finset.mem_univ _,by simpa only [w,ite_eq_right hj] using hpos⟩
  let q (p : unitInterval × X) (i : Fin 5) := w p i / ∑ j, w p j
  have hc : Continuous q := continuous_pi fun i =>
    (hw i).div (continuous_finsetSum _ (fun j _ => hw j)) (fun p => (hs p).ne')
  have hnon (p i) : 0 ≤ q p i := div_nonneg (hn p i) (hs p).le
  have hsum (p) : ∑ i, q p i = 1 := by simp only [q,← Finset.sum_div,div_self (hs p).ne']
  have hz (p i) (h : (f p.2).val i = 0) : q p i = 0 := by simp [q,w,h]
  have hq (p) : q p ∈ graphRealization (⊤ : SimpleGraph (Fin 5)) := by
    obtain ⟨a,b,hab,t,ht,he⟩ := hf p.2
    exact graphRealization_of_two_support (hnon p) (hsum p) (hab.imp id (fun h => (show G ≤ ⊤ from le_top) h))
      (fun j hja hjb => hz p j (by rw [he]; simp [graphEdgePoint_apply,hja,hjb]))
  have h₀ (x) : q (0,x) = (f x).val := by
    have hw' (i) : w (0,x) i = (f x).val i := by simp [w]
    funext i
    simp only [q,hw',graphRealization_sum (hf x),div_one]
  have h₁ (x) : q (1,x) ∈ graphRealization T := by
    obtain ⟨a,b,hab,t,ht,he⟩ := hf x
    have hzv : q (1,x) v = 0 := by simp [q,w]
    have hout (j) (hja : j ≠ a) (hjb : j ≠ b) : q (1,x) j = 0 := hz _ _ (by rw [he]; simp [graphEdgePoint_apply,hja,hjb])
    by_cases ha : a=v
    · subst a
      exact graphRealization_of_two_support (hnon _) (hsum _) (a := b) (b := b) (Or.inl rfl)
        (fun j hj _ => by by_cases h : j=v; exact h ▸ hzv; exact hout j h hj)
    by_cases hb : b=v
    · subst b
      exact graphRealization_of_two_support (hnon _) (hsum _) (a := a) (b := a) (Or.inl rfl)
        (fun j hj _ => by by_cases h : j=v; exact h ▸ hzv; exact hout j hj h)
    exact graphRealization_of_two_support (hnon _) (hsum _) (hab.imp id (hsub a b ha hb)) hout
  let g : C(X,GraphSpace T) := ⟨fun x => ⟨q (1,x),h₁ x⟩,(hc.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let inc : C(GraphSpace T,GraphSpace (⊤ : SimpleGraph (Fin 5))) :=
    ⟨fun p => ⟨p.val,graphRealization_mono le_top p.property⟩,continuous_subtype_val.subtype_mk _⟩
  let H : f.Homotopy (inc.comp g) := {
    toFun := fun p => ⟨q p,hq p⟩
    continuous_toFun := hc.subtype_mk _
    map_zero_left := fun x => Subtype.ext (h₀ x)
    map_one_left := fun _ => rfl }
  let : ContractibleSpace (GraphSpace T) := graphTree_contractible hT
  obtain ⟨a,ha⟩ := ((id_nullhomotopic (GraphSpace T)).comp_left g).comp_right inc
  exact ⟨a,(show f.Homotopic (inc.comp g) from ⟨H⟩).trans (by simpa only [id_comp] using ha)⟩

end Lemmata.ThreeSpaceNine
