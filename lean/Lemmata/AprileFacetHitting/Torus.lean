module

public import Lemmata.AprileFacetHitting.Grid
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.Matroid.Rank.ENat

@[expose] public section

namespace Lemmata.AprileFacetHitting

open scoped Classical
open SimpleGraph

abbrev Port (m : ℕ) := Point (3*m+4) 6 × Fin 4

def turn {m : ℕ} (a : Port m) (k : Fin 4) : Port m := (a.1,a.2+k)

/-- The other end of the unique external edge at a port, with toroidal wraparound. -/
def mate {m : ℕ} (a : Port m) : Port m :=
  let (p,d) := a
  ((if d = 0 then (p.1+1,p.2) else if d = 1 then (p.1,p.2+1)
    else if d = 2 then (p.1-1,p.2) else (p.1,p.2-1)), d+2)

private theorem mate_mate {m : ℕ} (a : Port m) : mate (mate a) = a := by
  obtain ⟨⟨x,y⟩,d⟩ := a
  fin_cases d <;> simp +decide [mate]

/-- Replace every torus-grid point by a four-cycle. Its four ports, in cyclic
order, point east, north, west and south. -/
def expandedTorus (m : ℕ) : SimpleGraph (Port m) where
  Adj a c := c = turn a 1 ∨ c = turn a 3 ∨ c = mate a
  symm := ⟨by
    rintro a c (rfl|rfl|rfl)
    · right; left
      obtain ⟨p,d⟩ := a
      fin_cases d <;> simp +decide [turn]
    · left
      obtain ⟨p,d⟩ := a
      fin_cases d <;> simp +decide [turn]
    · exact Or.inr (Or.inr (mate_mate a).symm)⟩
  loopless := ⟨by
    rintro ⟨p,d⟩ (h|h|h) <;> have hh := congrArg Prod.snd h <;>
      fin_cases d <;> simp +decide [turn,mate] at hh⟩

theorem torus_cubic (m : ℕ) (a : Port m) :
    (expandedTorus m).degree a = 3 := by
  classical
  have hn : (expandedTorus m).neighborFinset a = {turn a 1,turn a 3,mate a} := by
    ext c
    rw [mem_neighborFinset]
    simp [expandedTorus]
  rw [← card_neighborFinset_eq_degree,hn]
  have ne (k l : Fin 4) (hk : k ≠ l) : a.2+k ≠ a.2+l := fun he => hk (add_left_cancel he)
  have t13 : turn a 1 ≠ turn a 3 := fun he => ne 1 3 (by decide) (congrArg Prod.snd he)
  have t12 : turn a 1 ≠ mate a := fun he => ne 1 2 (by decide) (congrArg Prod.snd he)
  have t32 : turn a 3 ≠ mate a := fun he => ne 3 2 (by decide) (congrArg Prod.snd he)
  simp [t13,t12,t32]

/-- The cyclomatic count of the concrete cubic graph. For a connected graph this
is the rank of its cographic matroid. -/
theorem torus_counts (m : ℕ) :
    Fintype.card (Port m) = 24*(3*m+4) ∧
    (expandedTorus m).edgeFinset.card = 36*(3*m+4) ∧
    (expandedTorus m).edgeFinset.card + 1 - Fintype.card (Port m) = 36*m+49 := by
  classical
  have hv : Fintype.card (Port m) = 24*(3*m+4) := by simp [Port,Point]; ring
  have he := (expandedTorus m).sum_degrees_eq_twice_card_edges
  simp only [torus_cubic,Finset.sum_const,Finset.card_univ,smul_eq_mul,hv] at he
  exact ⟨hv,by omega,by omega⟩

/-- All four ports lie over each selected grid point. -/
noncomputable def portShore {m : ℕ} (w : Choices 1 m) : Finset (Port m) :=
  Finset.univ.filter fun a => inShore w a.1

private theorem interior {m : ℕ} {w : Choices 1 m} {p : Point (3*m+4) 6} (hp : inShore w p) :
    0 < p.1.val ∧ p.1.val+1 < 3*m+4 ∧ 0 < p.2.val ∧ p.2.val+1 < 6 := by
  rcases hp with h | ⟨j,hj,⟨k,hk⟩ | ⟨i,hi,_⟩⟩ <;>
    (try simp only [band,chamber] at *) <;> omega

private theorem mate_step {m : ℕ} {w : Choices 1 m} (a : Port m) (ha : inShore w a.1) :
    (rectGrid (3*m+4) 6).Adj a.1 (mate a).1 := by
  obtain ⟨⟨x,y⟩,d⟩ := a
  obtain ⟨hx,hx',hy,hy'⟩ := interior ha
  change 0 < x.val at hx
  change x.val+1 < 3*m+4 at hx'
  change 0 < y.val at hy
  change y.val+1 < 6 at hy'
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  have hy0 : y ≠ 0 := fun h => by simp [h] at hy
  fin_cases d <;>
    simp +decide [mate,rectGrid,boxProd_adj,pathGraph_adj,Fin.val_add_one_of_lt' hx',
      Fin.val_add_one_of_lt' hy',Fin.val_sub_one_of_ne_zero hx0,Fin.val_sub_one_of_ne_zero hy0] <;> omega

/-- Pulling the grid certificate back along the port projection preserves the cut. -/
theorem port_cut {m : ℕ} {w z : Choices 1 m} (j : Fin 1) (i : Fin m)
    (hd : w (j,i) ≠ z (j,i)) :
    CutWitness (expandedTorus m) (portShore w) (portShore z) := by
  classical
  obtain ⟨D,⟨x,hx,hDx⟩,⟨y,hy,hDy⟩,hstep⟩ := grid_cut (W := 3*m+4) (H := 6)
    (by omega) (by omega) j i hd
  have mem (a : Port m) : a ∈ portShore w ∩ portShore z ↔
      a.1 ∈ gridShore w ∩ gridShore z := by simp [portShore]
  refine ⟨fun a => D a.1,⟨(x,0),(mem _).2 hx,hDx⟩,⟨(y,0),(mem _).2 hy,hDy⟩,?_⟩
  rintro a ha c hc (rfl|rfl|rfl)
  · rfl
  · rfl
  · have hw := (Finset.mem_inter.mp ((mem _).1 ha)).1
    exact hstep _ ((mem _).1 ha) _ ((mem _).1 hc) (mate_step a ((mem_gridShore _ _).mp hw))

private theorem port_unique {m : ℕ} (w z : Choices 1 m) (T : TreesOf (expandedTorus m))
    (hw : Tight T.1 (portShore w)) (hz : Tight T.1 (portShore z)) : w = z := by
  funext ⟨j,i⟩
  by_contra hd
  exact incompatible_of_cut T.2.1 T.2.2.isAcyclic (port_cut j i hd) hw hz

theorem port_fractional (m : ℕ) (a : TreesOf (expandedTorus m) → ℝ)
    (ha : FractionalCover (fun (w : Choices 1 m) (T : TreesOf (expandedTorus m)) =>
      Tight T.1 (portShore w)) a) : (2 : ℝ)^m ≤ ∑ T, a T := by
  simpa [Choices] using fractional_packing port_unique ha

theorem port_integral (m : ℕ) (C : Finset (TreesOf (expandedTorus m)))
    (hc : Hits (fun (w : Choices 1 m) (T : TreesOf (expandedTorus m)) =>
      Tight T.1 (portShore w)) C) : 2^m ≤ C.card := by
  simpa [Choices] using integral_packing port_unique hc

/-- Complementing both the base and the flat preserves tightness of the rank row. -/
theorem dual_tight {α : Type*} [Finite α] {M : Matroid α} {B X : Set α}
    (hB : M.IsBase B) (hX : X ⊆ M.E) :
    (B ∩ X).encard = M.eRk X ↔
      ((M.E \ B) ∩ (M.E \ X)).encard = M✶.eRk (M.E \ X) := by
  have hBD := hB.compl_isBase_dual
  have left : M.IsBasis (B ∩ X) X ↔ (B ∩ X).encard = M.eRk X := by
    rw [Matroid.isBasis_iff_indep_encard_eq_of_finite (Set.toFinite _) hX]
    simp [hB.indep.subset Set.inter_subset_left, Set.inter_subset_right]
  have right : M✶.IsBasis ((M.E \ B) ∩ (M.E \ X)) (M.E \ X) ↔
      ((M.E \ B) ∩ (M.E \ X)).encard = M✶.eRk (M.E \ X) := by
    rw [Matroid.isBasis_iff_indep_encard_eq_of_finite (Set.toFinite _) (by simp)]
    simp [hBD.indep.subset Set.inter_subset_left, Set.inter_subset_right]
  exact left.symm.trans ((hB.inter_isBasis_iff_compl_inter_isBasis_dual hX).trans right)

end Lemmata.AprileFacetHitting
