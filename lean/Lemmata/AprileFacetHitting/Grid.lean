module

public import Lemmata.AprileFacetHitting.Incidence
public import Lemmata.PlanarSteinerXC.Objects

@[expose] public section

namespace Lemmata.AprileFacetHitting

open scoped Classical
open SimpleGraph

abbrev Point (W H : ℕ) := Fin W × Fin H
abbrev Choices (b m : ℕ) := Fin b × Fin m → Bool

/-- A rectangle with the ordinary unit horizontal and vertical edges. -/
def rectGrid (W H : ℕ) : SimpleGraph (Point W H) := (pathGraph W).boxProd (pathGraph H)

def band (j y : ℕ) : Prop := 5*j + 1 ≤ y ∧ y ≤ 5*j + 4

def chamber (k x : ℕ) : Prop := 3*k + 1 ≤ x ∧ x ≤ 3*k + 2

/-- The two-column spine, the four-row chambers, and one two-row gate in each gap. -/
def inShore {b m W H : ℕ} (w : Choices b m) (p : Point W H) : Prop :=
  (1 ≤ p.1.val ∧ p.1.val ≤ 2 ∧ 1 ≤ p.2.val ∧ p.2.val < 5*b) ∨
    ∃ j : Fin b, band j p.2 ∧
      ((∃ k : Fin (m+1), chamber k p.1) ∨
       ∃ i : Fin m, p.1.val = 3*i.val + 3 ∧
         (if w (j,i) then p.2.val ≤ 5*j.val + 2 else 5*j.val + 3 ≤ p.2.val))

noncomputable def gridShore {b m W H : ℕ} (w : Choices b m) : Finset (Point W H) :=
  Finset.univ.filter (inShore w)

@[simp] theorem mem_gridShore {b m W H : ℕ} (w : Choices b m) (p : Point W H) :
    p ∈ gridShore w ↔ inShore w p := by simp [gridShore]

private theorem gate_row {b m W H : ℕ} {w : Choices b m} {p : Point W H}
    {j : Fin b} {i : Fin m} (hp : inShore w p) (hx : p.1.val = 3*i.val + 3)
    (hy : band j p.2) :
    if w (j,i) then p.2.val ≤ 5*j.val+2 else 5*j.val+3 ≤ p.2.val := by
  rcases hp with hs | ⟨k,hk,hc | ⟨l,hl,hbit⟩⟩
  · omega
  · obtain ⟨l,hl⟩ := hc
    unfold chamber at hl
    omega
  · have hj : k = j := Fin.ext (by unfold band at hk hy; omega)
    have hi : l = i := Fin.ext (by omega)
    simpa [hj,hi] using hbit

/-- A different choice removes the entire gap column in the common band. -/
private theorem gap_empty {b m W H : ℕ} {w z : Choices b m} {p : Point W H}
    {j : Fin b} {i : Fin m} (hd : w (j,i) ≠ z (j,i))
    (hw : inShore w p) (hz : inShore z p) (hy : band j p.2) :
    p.1.val ≠ 3*i.val+3 := by
  intro hx
  have hw' := gate_row hw hx hy
  have hz' := gate_row hz hx hy
  cases a : w (j,i) <;> cases c : z (j,i) <;> simp_all <;> omega

/-- The two chambers flanking a differing gate lie in different parts of the intersection. -/
theorem grid_cut {b m W H : ℕ} (hW : 3*m+4 ≤ W) (hH : 5*b+1 ≤ H)
    {w z : Choices b m} (j : Fin b) (i : Fin m) (hd : w (j,i) ≠ z (j,i)) :
    CutWitness (rectGrid W H) (gridShore w) (gridShore z) := by
  classical
  let D := fun p : Point W H => 3*i.val+3 < p.1.val ∧ band j p.2
  let p : Point W H := (⟨3*i.val+4, by omega⟩, ⟨5*j.val+1,by omega⟩)
  let q : Point W H := (⟨1,by omega⟩, ⟨5*j.val+1,by omega⟩)
  have hp (w' : Choices b m) : inShore w' p := by
    exact Or.inr ⟨j, by simp [p,band], Or.inl ⟨⟨i.val+1,by omega⟩,by simp [p,chamber]; omega⟩⟩
  have hq (w' : Choices b m) : inShore w' q := by
    left
    dsimp [q]
    omega
  refine ⟨D,⟨p,by simp [hp],by simp [p,D,band]⟩,
    ⟨q,by simp [hq],by simp [q,D]⟩,?_⟩
  have step (a c : Point W H) (hac : (rectGrid W H).Adj a c)
      (hc : inShore w c) (hc' : inShore z c) (ha : D a) : D c := by
    have dist : a.1.val ≤ c.1.val+1 ∧ c.1.val ≤ a.1.val+1 ∧
        a.2.val ≤ c.2.val+1 ∧ c.2.val ≤ a.2.val+1 := by
      simp only [rectGrid,boxProd_adj,pathGraph_adj] at hac
      rcases hac with ⟨h|h,e⟩ | ⟨h|h,e⟩ <;> simp_all <;> omega
    obtain ⟨hax,hay⟩ := ha
    have hcy : band j c.2 := by
      rcases hc with hs | ⟨k,hk,-⟩
      · omega
      · have hkj : k = j := Fin.ext (by unfold band at hk hay; omega)
        simpa [hkj] using hk
    have hn := gap_empty hd hc hc' hcy
    exact ⟨by omega,hcy⟩
  intro a ha c hc hac
  simp only [Finset.mem_inter, mem_gridShore] at ha hc
  exact ⟨step a c hac hc.1 hc.2, step c a hac.symm ha.1 ha.2⟩

/-- At most one of these concrete subtour rows is tight at each tree of the rectangle. -/
theorem grid_unique {b m W H : ℕ} (hW : 3*m+4 ≤ W) (hH : 5*b+1 ≤ H)
    (w z : Choices b m) (T : TreesOf (rectGrid W H))
    (hw : Tight T.1 (gridShore w)) (hz : Tight T.1 (gridShore z)) : w = z := by
  funext ⟨j,i⟩
  by_contra hd
  exact incompatible_of_cut T.2.1 T.2.2.isAcyclic (grid_cut hW hH j i hd) hw hz

/-- Fractional mass for these rows in the actual rectangular-grid tree incidence system. -/
theorem rectangle_fractional {b m W H : ℕ} (hW : 3*m+4 ≤ W) (hH : 5*b+1 ≤ H)
    (a : TreesOf (rectGrid W H) → ℝ)
    (ha : FractionalCover (fun (w : Choices b m) (T : TreesOf (rectGrid W H)) =>
      Tight T.1 (gridShore w)) a) :
    (2 : ℝ)^(b*m) ≤ ∑ T, a T := by
  simpa [Choices] using fractional_packing (grid_unique hW hH) ha

/-- Integral size for the same concrete rectangular-grid tree rows. -/
theorem rectangle_integral {b m W H : ℕ} (hW : 3*m+4 ≤ W) (hH : 5*b+1 ≤ H)
    (C : Finset (TreesOf (rectGrid W H)))
    (hc : Hits (fun (w : Choices b m) (T : TreesOf (rectGrid W H)) =>
      Tight T.1 (gridShore w)) C) : 2^(b*m) ≤ C.card := by
  simpa [Choices] using integral_packing (grid_unique hW hH) hc

/-- A square contains a two-dimensional array of independent choices. -/
theorem square_fractional (n : ℕ) (hn : 4 ≤ n)
    (a : TreesOf (PlanarSteinerXC.grid n) → ℝ)
    (ha : FractionalCover (fun (w : Choices ((n-1)/5) ((n-4)/3))
      (T : TreesOf (PlanarSteinerXC.grid n)) => Tight T.1 (gridShore w)) a) :
    (2 : ℝ)^(((n-1)/5)*((n-4)/3)) ≤ ∑ T, a T :=
  rectangle_fractional (by omega) (by omega) a ha

/-- Height six already permits one bit per three columns. -/
theorem strip_fractional (m : ℕ) (a : TreesOf (rectGrid (3*m+4) 6) → ℝ)
    (ha : FractionalCover (fun (w : Choices 1 m) (T : TreesOf (rectGrid (3*m+4) 6)) =>
      Tight T.1 (gridShore w)) a) : (2 : ℝ)^m ≤ ∑ T, a T := by
  simpa using rectangle_fractional (b := 1) (m := m) (by omega) (by omega) a ha

end Lemmata.AprileFacetHitting
