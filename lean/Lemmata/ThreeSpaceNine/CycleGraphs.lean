module

public import Lemmata.ThreeSpaceNine.PersistentPairLocal
public import Lemmata.ThreeSpaceNine.PersistentCycles

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal NNReal Topology

/-- The active labels of a canonical square or pentagon, respectively. -/
def cycleLabels (pentagon : Bool) : Finset (Fin 5) := if pentagon then Finset.univ else {0,1,2,3}

def cycleEdges (pentagon : Bool) : Finset (Finset (Fin 5)) :=
  if pentagon then {{0,1},{1,2},{2,3},{3,4},{4,0}} else {{0,1},{1,2},{2,3},{3,0}}

/-- Every edge of the specified labeled cycle is persistent. -/
def HasLabeledCycle (C : SpherePalette 5) (p : UnitSphere) (pentagon : Bool) : Prop :=
  ∀ i j : Fin 5, {i,j} ∈ cycleEdges pentagon → (persistentGraph C p).Adj i j

private theorem finite_cycle_support : ∀ b i, i ∈ cycleLabels b → ∃ j : Fin 5, {i,j} ∈ cycleEdges b := by decide +kernel

theorem cycleLabels_first_four : ∀ b (i : Fin 4), i.castSucc ∈ cycleLabels b := by decide +kernel

private theorem finite_common_neighbor : ∀ b i j, i ≠ j → i ∈ cycleLabels b → j ∈ cycleLabels b →
    {i,j} ∉ cycleEdges b → ∃ l : Fin 5, {i,l} ∈ cycleEdges b ∧ {j,l} ∈ cycleEdges b := by decide +kernel

theorem cycle_degree_le_two : ∀ b (c : Fin 5), (Finset.univ.filter fun j => {j,c} ∈ cycleEdges b).card ≤ 2 := by decide +kernel

theorem HasLabeledCycle.support {C : SpherePalette 5} {p : UnitSphere} {b : Bool} (h : HasLabeledCycle C p b)
    {i : Fin 5} (hi : i ∈ cycleLabels b) : p ∈ (surface.restrict (C.carrier i)).support := by
  obtain ⟨j,hj⟩ := finite_cycle_support b i hi
  exact ((h i j hj).2.supports (C.measurable i) (C.measurable j)).1

theorem HasLabeledCycle.outside {C : SpherePalette 5} {p : UnitSphere} {b : Bool} (h : HasLabeledCycle C p b)
    {i : Fin 5} (hi : i ∉ cycleLabels b) : p ∉ (surface.restrict (C.carrier i)).support := by
  cases b
  · have he : i=4 := by fin_cases i <;> simp_all [cycleLabels]
    subst i
    exact persistent_square_missing C p (Equiv.refl _) (h 0 1 (by decide)).2 (h 1 2 (by decide)).2
      (h 2 3 (by decide)).2 (h 3 0 (by decide)).2
  · simp [cycleLabels] at hi

theorem persistentGraph_no_triangle (C : SpherePalette 5) (p : UnitSphere) {x y z : Fin 5}
    (hxy : (persistentGraph C p).Adj x y) (hyz : (persistentGraph C p).Adj y z)
    (hzx : (persistentGraph C p).Adj z x) : False := by
  let f : Fin 3 → Fin 5 := ![x,y,z]
  have hinj : Function.Injective f := by
    have h₁ := hxy.1
    have h₂ := hyz.1
    have h₃ := hzx.1
    intro i j
    fin_cases i <;> fin_cases j <;> simp_all [f,Ne.symm]
  let g (i : Fin 3) : Fin 5 := i.castSucc.castSucc
  have hg : Function.Injective g := (Fin.castSucc_injective 4).comp (Fin.castSucc_injective 3)
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair g f hg hinj
  have he0 : e 0 = x := he 0
  have he1 : e 1 = y := he 1
  have he2 : e 2 = z := he 2
  exact persistent_triangle_impossible C p e (by simpa only [he0,he1] using hxy.2)
    (by simpa only [he1,he2] using hyz.2) (by simpa only [he2,he0] using hzx.2)

/-- A spherical persistent graph containing a square or a pentagon has
exactly its cycle edges, with the remaining square label isolated. -/
theorem HasLabeledCycle.adj_iff {C : SpherePalette 5} {p : UnitSphere} {b : Bool} (h : HasLabeledCycle C p b)
    (i j : Fin 5) : (persistentGraph C p).Adj i j ↔ {i,j} ∈ cycleEdges b := by
  refine ⟨fun hij => ?_,h i j⟩
  have hsup := hij.2.supports (C.measurable i) (C.measurable j)
  by_contra hn
  obtain ⟨l,hl₁,hl₂⟩ := finite_common_neighbor b i j hij.1
    (by by_contra hi; exact h.outside hi hsup.1) (by by_contra hj; exact h.outside hj hsup.2) hn
  exact persistentGraph_no_triangle C p hij (h j l hl₂) (h i l hl₁).symm

theorem isClosed_hasLabeledCycle (C : SpherePalette 5) (b : Bool) : IsClosed {p | HasLabeledCycle C p b} := by
  change IsClosed {p | ∀ i j : Fin 5, {i,j} ∈ cycleEdges b → i ≠ j ∧ PersistentPairAt (C.carrier i) (C.carrier j) p}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_const.inter (isClosed_persistentPairAt _ _)

end Lemmata.ThreeSpaceNine
