module

public import Lemmata.ThreeSpaceColoring.Statement
public import Mathlib.Tactic
public import Mathlib.Analysis.Real.Cardinality

/-! # The truncated-octahedral cells of the body-centered cubic lattice -/

@[expose] public section

namespace Lemmata.ThreeSpaceColoring

open Set Metric

/-- An integer center of the body-centered cubic lattice has all coordinates
of the same parity. -/
def latticeParity (c : Fin 3 → ℤ) := ∀ j, c j % 2 = c 2 % 2

noncomputable def latticePoint (c : Fin 3 → ℤ) : Space := WithLp.toLp 2 (fun j => (c j : ℝ))

/-- The open Voronoi cell in coordinates with lattice spacing two. -/
def openCell (w : Space) : Prop := (∀ j, |w j| < 1) ∧ ∑ j, |w j| < 3/2

/-- Avoiding half-integral planes with normals of nonzero coordinate sum
suffices to avoid the cell boundaries. -/
def latticeGeneric (x : Space) := ∀ a : Fin 3 → ℤ, ∑ j, a j ≠ 0 →
  ∀ n : ℤ, 2 * ∑ j, (a j : ℝ)*x j ≠ n

/-- A common translation along the diagonal makes any finite configuration generic. -/
theorem exists_generic_shift (s : Finset Space) (d : ℝ) :
    ∃ t : ℝ, ∀ x ∈ s, latticeGeneric (d • x + WithLp.toLp 2 (fun _ => t)) := by
  classical
  let bad (p : {x // x ∈ s} × (Fin 3 → ℤ) × ℤ) :=
    ((p.2.2 : ℝ)/2 - ∑ j, (p.2.1 j : ℝ)*(d*p.1.val j)) / (∑ j, (p.2.1 j : ℝ))
  have he : ∃ t : ℝ, t ∉ range bad := by
    by_contra! h
    have H := countable_range bad
    rw [eq_univ_of_forall h] at H
    exact not_countable_univ H
  obtain ⟨t,ht⟩ := he
  refine ⟨t,fun x hx a ha n hh => ht ⟨(⟨x,hx⟩,a,n),?_⟩⟩
  have ha' : ∑ j, (a j : ℝ) ≠ 0 := by exact_mod_cast ha
  change ((n:ℝ)/2 - ∑ j, (a j:ℝ)*(d*x j))/(∑ j,(a j:ℝ)) = t
  apply (div_eq_iff ha').mpr
  change 2 * ∑ j, (a j:ℝ)*(d*x j+t) = n at hh
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul] at hh
  linarith

private theorem generic_half {x : Space} (hx : latticeGeneric x) (j : Fin 3) (n : ℤ) :
    x j ≠ (n:ℝ) := by
  classical
  let a : Fin 3 → ℤ := Pi.single j 1
  have ha : ∑ k, a k ≠ 0 := by simp [a,Pi.single_apply]
  have H := hx a ha (2*n)
  intro he
  apply H
  simp [a,Pi.single_apply,he]

private theorem openCell_of_generic (x : Space) (hx : latticeGeneric x) :
    ∃ c : Fin 3 → ℤ, latticeParity c ∧ openCell (x - latticePoint c) := by
  classical
  let c (j : Fin 3) : ℤ := 2*⌊(x j+1)/2⌋
  let u (j : Fin 3) : ℝ := x j - c j
  have hu (j) : -1 < u j ∧ u j < 1 := by
    have h1 := Int.floor_le ((x j+1)/2)
    have h2 := Int.lt_floor_add_one ((x j+1)/2)
    have hn := generic_half hx j (c j-1)
    dsimp [u,c] at *
    push_cast at *
    constructor <;> (first | linarith | exact lt_of_le_of_ne (by linarith) (by intro h; apply hn; linarith))
  have hne (j) : u j ≠ 0 := sub_ne_zero.mpr (generic_half hx j (c j))
  let a (j : Fin 3) : ℤ := if 0 < u j then 1 else -1
  have hpar (j) : a j % 2 = 1 := by dsimp [a]; split <;> decide
  have ha : ∑ j, a j ≠ 0 := by
    rw [Fin.sum_univ_three]
    have h0 := hpar 0; have h1 := hpar 1; have h2 := hpar 2
    omega
  have hs (j) : (a j:ℝ)*u j = |u j| := by
    by_cases h : 0 < u j <;> simp [a,h,abs_of_pos,abs_of_nonpos (not_lt.mp ‹_›)]
  have hsum : ∑ j, |u j| ≠ 3/2 := by
    intro he
    apply hx a ha (3+2*(∑ j, a j*c j))
    push_cast
    have h (j) : (a j:ℝ)*x j = |u j| + (a j:ℝ)*c j := by rw [← hs]; dsimp [u]; ring
    simp_rw [h,Finset.sum_add_distrib,he]
    ring
  rcases lt_or_gt_of_ne hsum with h | h
  · exact ⟨c,fun j => by simp [c],(fun j => abs_lt.mpr (hu j)),h⟩
  · let b (j : Fin 3) := c j + a j
    have hb (j) : |x j - (b j : ℝ)| = 1-|u j| := by
      change |x j - ((c j+a j : ℤ):ℝ)| = _
      rw [Int.cast_add,← sub_sub]
      change |u j - (a j:ℝ)| = _
      by_cases hj : 0 < u j
      · simp [a,hj,abs_of_pos hj,abs_of_nonpos (by linarith [(hu j).2] : u j - 1 ≤ 0)]
      · have hh : u j < 0 := lt_of_le_of_ne (not_lt.mp hj) (hne j)
        simp [a,hj,abs_of_neg hh,abs_of_nonneg (by linarith [(hu j).1] : 0 ≤ u j+1)]
        ring
    refine ⟨b,fun j => by simp [b,c,Int.add_emod,hpar],?_,?_⟩
    · intro j
      change |x j-(b j:ℝ)| < 1
      rw [hb]
      linarith [abs_pos.mpr (hne j)]
    · change ∑ j, |x j-(b j:ℝ)| < 3/2
      simp only [hb,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      norm_num
      linarith

theorem lattice_cell_exists {x : Space} (hx : latticeGeneric x) :
    ∃ c : Fin 3 → ℤ, latticeParity c ∧ openCell (x - latticePoint c) :=
  openCell_of_generic x hx

end Lemmata.ThreeSpaceColoring
