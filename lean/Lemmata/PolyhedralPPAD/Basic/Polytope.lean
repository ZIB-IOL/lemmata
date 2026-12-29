module

public import Lemmata.PolyhedralPPAD.Basic.VariationalInequality

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The two polytope classes of the foundational theorem

Manuscript: Theorem `thm:core`, parts (1) and (2).

1. `MatchingInstance`: the fractional perfect matching polytope `P_H` of a linear
   three-partite three-uniform hypergraph in which every vertex has degree three except one
   vertex of degree two in each part, together with a supplied integral perfect matching.
2. `FullInstance`: a full-dimensional polytope `{x ∈ [0,1]^n : |∑_{i∈S} x_i − 1| ≤ ζ}` for a
   family of sets of size at most three in which each coordinate occurs at most three times,
   with a supplied rational point of slack at least `ζ/4` in every inequality.

All data are finite and rational; the polytopes are given by their explicit inequalities on
the `n` coordinates, with no auxiliary variables.
-/

open Finset

namespace Lemmata.PolyhedralPPAD

/-- A three-partite three-uniform hypergraph on `Fin nv` with edges `Fin ne`. -/
structure Hypergraph3 where
  nv : ℕ
  ne : ℕ
  edge : Fin ne → Finset (Fin nv)
  part : Fin nv → Fin 3

namespace Hypergraph3

variable (H : Hypergraph3)

/-- Degree of a vertex. -/
def deg (v : Fin H.nv) : ℕ := (univ.filter fun e => v ∈ H.edge e).card

/-- Every edge has exactly one vertex in each part. -/
def Tripartite : Prop := ∀ e (c : Fin 3), ((H.edge e).filter fun v => H.part v = c).card = 1

/-- Two distinct edges share at most one vertex. -/
def Linear : Prop := ∀ e e', e ≠ e' → (H.edge e ∩ H.edge e').card ≤ 1

/-- Every vertex has degree three, except exactly one vertex of degree two in each part. -/
def DegreeProfile : Prop :=
  (∀ v, H.deg v = 2 ∨ H.deg v = 3) ∧
  ∀ c : Fin 3, (univ.filter fun v => H.part v = c ∧ H.deg v = 2).card = 1

/-- The fractional perfect matching polytope `P_H ⊆ [0,1]^E`. -/
def matchingPolytope : Set (Fin H.ne → ℝ) :=
  {x | x ∈ cube (Fin H.ne) ∧ ∀ v, ∑ e ∈ univ.filter (fun e => v ∈ H.edge e), x e = 1}

/-- An integral perfect matching, as a zero-one edge indicator. -/
def IsPerfectMatching (m : Fin H.ne → Bool) : Prop :=
  ∀ v, (univ.filter fun e => m e = true ∧ v ∈ H.edge e).card = 1

end Hypergraph3

/-- Class (1) of `thm:core`. -/
structure MatchingInstance where
  H : Hypergraph3
  M : Matching (Fin H.ne)
  /-- The supplied integral perfect matching. -/
  pm : Fin H.ne → Bool
  tripartite : H.Tripartite
  linear : H.Linear
  degrees : H.DegreeProfile
  pm_ok : H.IsPerfectMatching pm

/-- The underlying instance of Problem `prob:vi`. -/
def MatchingInstance.toVI (A : MatchingInstance) : VIInstance :=
  ⟨A.H.ne, A.H.matchingPolytope, A.M⟩

/-- Class (2) of `thm:core`. -/
structure FullInstance where
  n : ℕ
  sets : List (Finset (Fin n))
  ζ : ℚ
  M : Matching (Fin n)
  /-- The supplied strict point. -/
  x0 : Fin n → ℚ
  card_le : ∀ S ∈ sets, S.card ≤ 3
  occ_le : ∀ i, (sets.filter fun S => i ∈ S).length ≤ 3
  ζ_pos : 0 < ζ
  /-- Slack at least `ζ/4` in the box inequalities. -/
  strict_box : ∀ i, ζ / 4 ≤ x0 i ∧ x0 i ≤ 1 - ζ / 4
  /-- Slack at least `ζ/4` in the row inequalities `|∑_S x − 1| ≤ ζ`. -/
  strict_rows : ∀ S ∈ sets, |∑ i ∈ S, x0 i - 1| ≤ ζ - ζ / 4

namespace FullInstance

variable (A : FullInstance)

/-- The polytope `{x ∈ [0,1]^n : |∑_{i∈S} x_i − 1| ≤ ζ for all S}`. -/
def polytope : Set (Fin A.n → ℝ) :=
  {x | x ∈ cube (Fin A.n) ∧ ∀ S ∈ A.sets, |∑ i ∈ S, x i - 1| ≤ (A.ζ : ℝ)}

def toVI : VIInstance := ⟨A.n, A.polytope, A.M⟩

lemma polytope_subset_cube : A.polytope ⊆ cube (Fin A.n) := fun _ hx => hx.1

end FullInstance

lemma Hypergraph3.matchingPolytope_subset_cube (H : Hypergraph3) :
    H.matchingPolytope ⊆ cube (Fin H.ne) := fun _ hx => hx.1

lemma Hypergraph3.matchingPolytope_convex (H : Hypergraph3) : Convex ℝ H.matchingPolytope := by
  intro x hx y hy a b ha hb hab
  refine ⟨cube_convex hx.1 hy.1 ha hb hab, fun v => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hx.2 v,
    hy.2 v, mul_one, hab]

lemma FullInstance.polytope_convex (A : FullInstance) : Convex ℝ A.polytope := by
  intro x hx y hy a b ha hb hab
  refine ⟨cube_convex hx.1 hy.1 ha hb hab, fun S hS => ?_⟩
  have e : ∑ i ∈ S, (a • x + b • y) i - 1 = a * (∑ i ∈ S, x i - 1) + b * (∑ i ∈ S, y i - 1) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    linear_combination hab
  rw [e]
  calc |a * (∑ i ∈ S, x i - 1) + b * (∑ i ∈ S, y i - 1)|
      ≤ a * |∑ i ∈ S, x i - 1| + b * |∑ i ∈ S, y i - 1| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * A.ζ + b * A.ζ := by
        gcongr
        · exact hx.2 S hS
        · exact hy.2 S hS
    _ = A.ζ := by rw [← add_mul, hab, one_mul]

end Lemmata.PolyhedralPPAD
