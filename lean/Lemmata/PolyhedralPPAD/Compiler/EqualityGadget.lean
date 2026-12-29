module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The three-colour equality gadget

Manuscript: Lemma `lem:gadget` and Figure `fig:gadget`.

Vertices `(c, i)`, `c, i ∈ ℤ/3`. Internal edges `e(i,j) = {(0,i), (1,j), (2,i+j)}` for
`(i,j) ≠ (0,0)`; three external edges, the one of class `c` through `(c,0)`.
A point of the fractional perfect matching polytope assigns `x(i,j) ≥ 0` to internal edges and
`ext c ≥ 0` to external ones with every vertex row summing to one.

* `gadget_ext_eq`: in every such point the three external values agree;
* `gadget_attains`: every common value `t ∈ [0,1]` is attained, by the mixture of the
  integral matchings `{j = i+1}` (value `0`) and `{j = i ≠ 0}` (value `1`);
* `gadget_linear`, `gadget_degree`: the internal edges form a linear hypergraph, every vertex
  has internal degree two at `(c,0)` and three elsewhere (checked by evaluation).
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Gadget

abbrev Z3 := ZMod 3

/-- The vertex of class `c` of the internal edge `(i,j)`. -/
def vert (c : Fin 3) (ij : Z3 × Z3) : Z3 :=
  match c with
  | 0 => ij.1
  | 1 => ij.2
  | 2 => ij.1 + ij.2

/-- Internal edges are indexed by `(i,j) ≠ (0,0)`. -/
def internal : Finset (Z3 × Z3) := univ.erase (0, 0)

/-- Row of vertex `(c, v)`: internal edges through it plus the external edge at `v = 0`. -/
def row (x : Z3 × Z3 → ℝ) (ext : Fin 3 → ℝ) (c : Fin 3) (v : Z3) : ℝ :=
  ∑ ij ∈ internal.filter (fun ij => vert c ij = v), x ij + if v = 0 then ext c else 0

/-- The perfect matching constraints of the gadget. -/
def Feasible (x : Z3 × Z3 → ℝ) (ext : Fin 3 → ℝ) : Prop :=
  (∀ ij, 0 ≤ x ij) ∧ (∀ c, 0 ≤ ext c) ∧ ∀ c v, row x ext c v = 1

/-- Summing the rows of class `c`: `3 = (sum over internal edges) + ext c`. -/
lemma class_sum (x : Z3 × Z3 → ℝ) (ext : Fin 3 → ℝ) (c : Fin 3) :
    ∑ v, row x ext c v = ∑ ij ∈ internal, x ij + ext c := by
  unfold row
  rw [sum_add_distrib, Finset.sum_fiberwise]
  simp

/-- `lem:gadget`: the three external values agree. -/
theorem gadget_ext_eq {x : Z3 × Z3 → ℝ} {ext : Fin 3 → ℝ} (h : Feasible x ext) (c c' : Fin 3) :
    ext c = ext c' := by
  have hc := class_sum x ext c
  have hc' := class_sum x ext c'
  simp only [h.2.2] at hc hc'
  linarith

/-- Rows over `ℕ`, for checking integral matchings by evaluation. -/
def rowN (x : Z3 × Z3 → ℕ) (ext : ℕ) (c : Fin 3) (v : Z3) : ℕ :=
  ∑ ij ∈ internal.filter (fun ij => vert c ij = v), x ij + if v = 0 then ext else 0

/-- The integral matching `{j = i + 1}`, external value zero. -/
def m0N : Z3 × Z3 → ℕ := fun ij => if ij.2 = ij.1 + 1 then 1 else 0

/-- The integral matching `{j = i ≠ 0}`, external value one. -/
def m1N : Z3 × Z3 → ℕ := fun ij => if ij.2 = ij.1 ∧ ij.1 ≠ 0 then 1 else 0

lemma rowN_m0 : ∀ c v, rowN m0N 0 c v = 1 := by unfold rowN m0N internal vert; decide
lemma rowN_m1 : ∀ c v, rowN m1N 1 c v = 1 := by unfold rowN m1N internal vert; decide

def m0 : Z3 × Z3 → ℝ := fun ij => (m0N ij : ℝ)
def m1 : Z3 × Z3 → ℝ := fun ij => (m1N ij : ℝ)

lemma row_cast (x : Z3 × Z3 → ℕ) (e : ℕ) (c : Fin 3) (v : Z3) :
    row (fun ij => (x ij : ℝ)) (fun _ => (e : ℝ)) c v = (rowN x e c v : ℝ) := by
  unfold row rowN; push_cast; rfl

lemma row_m0 (c : Fin 3) (v : Z3) : row m0 (fun _ => 0) c v = 1 := by
  show row (fun ij => (m0N ij : ℝ)) (fun _ => 0) c v = 1
  have := row_cast m0N 0 c v; rw [rowN_m0, Nat.cast_one] at this; simpa only [Nat.cast_zero] using this

lemma row_m1 (c : Fin 3) (v : Z3) : row m1 (fun _ => 1) c v = 1 := by
  show row (fun ij => (m1N ij : ℝ)) (fun _ => 1) c v = 1
  have := row_cast m1N 1 c v; rw [rowN_m1, Nat.cast_one] at this; simpa only [Nat.cast_one] using this

lemma row_mix (t : ℝ) (c : Fin 3) (v : Z3) :
    row (fun ij => (1 - t) * m0 ij + t * m1 ij) (fun _ => t) c v
      = (1 - t) * row m0 (fun _ => 0) c v + t * row m1 (fun _ => 1) c v := by
  unfold row
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  split_ifs <;> (try dsimp only) <;> ring

/-- `lem:gadget`: every common value `t ∈ [0,1]` is attained; `t ∈ {0,1}` integrally. -/
theorem gadget_attains {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Feasible (fun ij => (1 - t) * m0 ij + t * m1 ij) (fun _ => t) := by
  refine ⟨fun ij => ?_, fun _ => h0, fun c v => ?_⟩
  · unfold m0 m1 m0N m1N; dsimp only; split_ifs <;> push_cast <;> nlinarith
  · rw [row_mix, row_m0, row_m1]; ring

/-- The vertex set of an internal edge. -/
def edgeVerts (ij : Z3 × Z3) : Finset (Fin 3 × Z3) := univ.image fun c => (c, vert c ij)

/-- Internal edges form a linear hypergraph. -/
theorem gadget_linear : ∀ e ∈ internal, ∀ e' ∈ internal, e ≠ e' →
    (edgeVerts e ∩ edgeVerts e').card ≤ 1 := by
  unfold internal edgeVerts vert; decide

/-- Internal degrees: two at `(c,0)`, three elsewhere. -/
theorem gadget_degree : ∀ c : Fin 3, ∀ v : Z3,
    (internal.filter fun ij => vert c ij = v).card = if v = 0 then 2 else 3 := by
  unfold internal vert; decide

end Lemmata.PolyhedralPPAD.Gadget
