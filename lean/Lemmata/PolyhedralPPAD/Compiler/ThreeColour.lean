module

public import Lemmata.PolyhedralPPAD.Compiler.Hypergraph
public import Lemmata.PolyhedralPPAD.Compiler.EqualityGadget
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The three-colour construction

Manuscript: Section 8, "Equality with three colours".

Input: an *occurrence system* `S`. Each variable `v` has `d v ≥ 1` occurrences `(v, i)`,
`i : Fin (d v)`, and each occurrence lies in a row `rowOf (v,i)`. A point `p : V → ℝ` solves
`S` if `p ∈ [0,1]^V` and every row sums to one, counting occurrences with multiplicity.

Output: the hypergraph `H S`.
* Vertices: three copies `(r, c)` of every row, one per class `c : Fin 3`, and the nine
  vertices `(c, i) ∈ Fin 3 × ℤ/3` of each gadget `(o, f)`, `f = 0, 1` being the two families.
* Edges: occurrence edges `(o, c)`, which meet the row copy `(rowOf o, c)`, gadget `(o, 0)` at
  `(c+1, 0)` and gadget `(g₂ o c, 1)` at `(c+2, 0)`; and the eight internal edges of every
  gadget. Family `0` makes `x_{o,0}, x_{o,1}, x_{o,2}` agree. Family `1` joins
  `x_{o,0}, x_{nxt o,1}, x_{o,2}`, where `nxt` is the cyclic successor among the occurrences
  of the same variable.

Proved: every point of `P_H` restricts to a solution (`rep_sol`), all copies agree
(`occ_eq_rep`), and every solution extends (`ext_mem`, integrally if integral). `H` is
three-partite (`tripartite`) and linear (`linear`). Degrees are the row sizes at row copies
and three at gadget vertices (`deg_row`, `deg_gadget`). The edge count is
`19 · #occurrences` (`card_edges`).
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Compiler

open Lemmata.PolyhedralPPAD.Gadget

/-- An occurrence system. -/
structure OccSystem (V R : Type) [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq R] where
  d : V → ℕ
  d_pos : ∀ v, 0 < d v
  rowOf : (Σ v, Fin (d v)) → R

namespace OccSystem

variable {V R : Type} [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq R] (S : OccSystem V R)

/-- Occurrences. -/
abbrev Occ := Σ v : V, Fin (S.d v)

instance (v : V) : NeZero (S.d v) := ⟨(S.d_pos v).ne'⟩

instance : DecidableEq S.Occ := inferInstance

/-- Solutions: `p ∈ [0,1]^V` and every row sums to one. -/
def Sol (p : V → ℝ) : Prop :=
  (∀ v, 0 ≤ p v ∧ p v ≤ 1) ∧ ∀ r, ∑ o ∈ univ.filter (fun o : S.Occ => S.rowOf o = r), p o.1 = 1

/-- Cyclic successor among the occurrences of a variable. -/
def nxt : Equiv.Perm S.Occ := Equiv.sigmaCongrRight fun v => finRotate (S.d v)

/-- The family-one gadget of an occurrence edge. -/
def g₂ (o : S.Occ) (c : Fin 3) : S.Occ := if c = 1 then S.nxt.symm o else o

/-- Vertices of `H S`. -/
abbrev VH := (R × Fin 3) ⊕ (S.Occ × Fin 2 × Fin 3 × ZMod 3)

instance : DecidableEq S.VH := inferInstance

/-- Internal gadget edges. -/
abbrev Inner := {ij : ZMod 3 × ZMod 3 // ij ≠ (0, 0)}

/-- Edges of `H S`. -/
abbrev EH := (S.Occ × Fin 3) ⊕ (S.Occ × Fin 2 × Inner)

/-- Vertex of class `c` of internal edge `ij`. -/
def ivert (c : Fin 3) (ij : ZMod 3 × ZMod 3) : ZMod 3 := vert c ij

def edge : S.EH → Finset S.VH
  | .inl (o, c) => {.inl (S.rowOf o, c), .inr (o, 0, c + 1, 0), .inr (S.g₂ o c, 1, c + 2, 0)}
  | .inr (o, f, ij) => {.inr (o, f, 0, ij.1.1), .inr (o, f, 1, ij.1.2),
      .inr (o, f, 2, ij.1.1 + ij.1.2)}

def part : S.VH → Fin 3
  | .inl (_, c) => c
  | .inr (_, _, c, _) => c

/-- The hypergraph. -/
def H : HG S.VH S.EH := ⟨S.edge, S.part⟩

@[simp] lemma part_inl (r : R) (c : Fin 3) : S.part (.inl (r, c)) = c := rfl
@[simp] lemma part_inr (o : S.Occ) (f : Fin 2) (c : Fin 3) (i : ZMod 3) :
    S.part (.inr (o, f, c, i)) = c := rfl

/-! ### Incidence at gadget vertices -/

/-- External edge of gadget `(o, f)` at class `c'`. -/
def extEdge (o : S.Occ) : Fin 2 → Fin 3 → S.Occ × Fin 3
  | 0, c' => (o, c' - 1)
  | 1, c' => if c' = 0 then (S.nxt o, 1) else if c' = 1 then (o, 2) else (o, 0)

lemma mem_edge_occ_gadget (o' : S.Occ) (c'' : Fin 3) (o : S.Occ) (f : Fin 2) (c : Fin 3)
    (i : ZMod 3) :
    (.inr (o, f, c, i) : S.VH) ∈ S.edge (.inl (o', c'')) ↔
      i = 0 ∧ S.extEdge o f c = (o', c'') := by
  simp only [edge, mem_insert, mem_singleton, reduceCtorEq, false_or, Sum.inr.injEq,
    Prod.mk.injEq]
  unfold extEdge g₂
  fin_cases f <;> fin_cases c <;> fin_cases c'' <;>
    simp (config := { decide := true }) [Prod.mk.injEq, eq_comm]
    <;> (try rw [Equiv.eq_symm_apply])
    <;> tauto

lemma mem_edge_inner_gadget (o' : S.Occ) (f' : Fin 2) (ij : Inner) (o : S.Occ) (f : Fin 2)
    (c : Fin 3) (i : ZMod 3) :
    (.inr (o, f, c, i) : S.VH) ∈ S.edge (.inr (o', f', ij)) ↔
      o' = o ∧ f' = f ∧ vert c ij.1 = i := by
  simp only [edge, mem_insert, mem_singleton, Sum.inr.injEq, Prod.mk.injEq]
  fin_cases c <;> simp (config := { decide := true }) [vert, eq_comm] <;> tauto

lemma mem_edge_row (r : R) (c : Fin 3) (e : S.EH) :
    (.inl (r, c) : S.VH) ∈ S.edge e ↔ ∃ o, e = .inl (o, c) ∧ S.rowOf o = r := by
  rcases e with ⟨o', c''⟩ | ⟨o', f', ij⟩
  · simp only [edge, mem_insert, mem_singleton, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq,
      or_false]
    aesop
  · simp only [edge, mem_insert, mem_singleton, reduceCtorEq, or_self, false_iff, not_exists,
      not_and]
    intro o h; cases h

/-- Internal values of gadget `(o, f)`, extended by zero at `(0,0)`. -/
def xin (x : S.EH → ℝ) (o : S.Occ) (f : Fin 2) : ZMod 3 × ZMod 3 → ℝ :=
  fun ij => if h : ij ≠ (0, 0) then x (.inr (o, f, ⟨ij, h⟩)) else 0

/-- External values of gadget `(o, f)`. -/
def xex (x : S.EH → ℝ) (o : S.Occ) (f : Fin 2) : Fin 3 → ℝ :=
  fun c => x (.inl (S.extEdge o f c))

lemma sum_inner (g : ZMod 3 × ZMod 3 → ℝ) (c : Fin 3) (i : ZMod 3) :
    ∑ ij : Inner, (if vert c ij.1 = i then g ij.1 else 0) =
      ∑ ij ∈ internal.filter (fun ij => vert c ij = i), g ij := by
  rw [sum_filter]
  unfold internal
  exact (sum_subtype (univ.erase ((0 : ZMod 3), (0 : ZMod 3))) (p := fun ij => ij ≠ (0, 0))
    (fun ij => by simp) (fun ij => if vert c ij = i then g ij else 0)).symm

/-- Vertex sums at gadget vertices are the rows of the gadget. -/
lemma gadget_sum (x : S.EH → ℝ) (o : S.Occ) (f : Fin 2) (c : Fin 3) (i : ZMod 3) :
    ∑ e ∈ univ.filter (fun e => (.inr (o, f, c, i) : S.VH) ∈ S.edge e), x e =
      row (S.xin x o f) (S.xex x o f) c i := by
  rw [sum_filter, Fintype.sum_sum_type]
  unfold row
  rw [add_comm]
  congr 1
  · -- internal edges
    rw [Fintype.sum_prod_type, sum_eq_single o]
    · rw [Fintype.sum_prod_type, sum_eq_single f]
      · rw [← sum_inner]
        refine sum_congr rfl fun ij _ => ?_
        simp only [mem_edge_inner_gadget, true_and]
        unfold xin
        rw [dif_pos ij.2]
      · intro f' _ hf
        exact sum_eq_zero fun ij _ => by simp [mem_edge_inner_gadget, hf]
      · simp
    · intro o' _ ho
      exact sum_eq_zero fun fij _ => by
        obtain ⟨f', ij⟩ := fij; simp [mem_edge_inner_gadget, ho]
    · simp
  · -- external edge
    have : ∀ e : S.Occ × Fin 3, ((.inr (o, f, c, i) : S.VH) ∈ S.edge (.inl e)) ↔
        i = 0 ∧ S.extEdge o f c = e := fun e => mem_edge_occ_gadget S e.1 e.2 o f c i
    simp only [this]
    unfold xex
    by_cases hi : i = 0
    · simp only [hi, true_and, if_true]
      rw [sum_ite_eq]; simp
    · simp [hi]

/-- Vertex sums at row copies. -/
lemma row_sum (x : S.EH → ℝ) (r : R) (c : Fin 3) :
    ∑ e ∈ univ.filter (fun e => (.inl (r, c) : S.VH) ∈ S.edge e), x e =
      ∑ o ∈ univ.filter (fun o : S.Occ => S.rowOf o = r), x (.inl (o, c)) := by
  rw [sum_filter, Fintype.sum_sum_type, sum_filter]
  have h2 : ∑ e : S.Occ × Fin 2 × Inner,
      (if (.inl (r, c) : S.VH) ∈ S.edge (.inr e) then x (.inr e) else 0) = 0 :=
    sum_eq_zero fun e _ => by
      rw [if_neg]; rw [mem_edge_row]; rintro ⟨o, h, _⟩; cases h
  rw [h2, add_zero, Fintype.sum_prod_type, sum_comm, sum_eq_single c]
  · refine sum_congr rfl fun o _ => ?_
    by_cases h : S.rowOf o = r
    · rw [if_pos ((S.mem_edge_row r c _).2 ⟨o, rfl, h⟩), if_pos h]
    · rw [if_neg, if_neg h]
      rw [mem_edge_row]; rintro ⟨o', h', h''⟩
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
      obtain ⟨rfl, -⟩ := h'; exact h h''
  · intro c' _ hc
    exact sum_eq_zero fun o _ => by
      rw [if_neg]; rw [mem_edge_row]; rintro ⟨o', h', -⟩
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
      exact hc h'.2
  · simp

/-! ### Points of `P_H` restrict to solutions -/

/-- Representative value of a variable: its occurrence `0`, class `0`. -/
def rep (x : S.EH → ℝ) (v : V) : ℝ := x (.inl (⟨v, 0⟩, 0))

lemma gadget_feasible {x : S.EH → ℝ} (hx : x ∈ S.H.poly) (o : S.Occ) (f : Fin 2) :
    Feasible (S.xin x o f) (S.xex x o f) := by
  refine ⟨fun ij => ?_, fun c => (hx.1 _).1, fun c i => ?_⟩
  · unfold xin; split_ifs
    · exact (hx.1 _).1
    · exact le_rfl
  · rw [← gadget_sum]; exact hx.2 _

lemma nxt_mk (v : V) (k : ℕ) (hk : k + 1 < S.d v) :
    S.nxt ⟨v, ⟨k, by omega⟩⟩ = ⟨v, ⟨k + 1, hk⟩⟩ := by
  simp only [nxt, Equiv.sigmaCongrRight_apply, Sigma.mk.injEq, heq_eq_eq, true_and]
  rw [finRotate_apply]
  ext
  rw [Fin.val_add]
  simp only [Fin.val_one']
  rw [Nat.one_mod_eq_one.mpr (by omega), Nat.mod_eq_of_lt hk]

/-- All copies of a variable agree on `P_H`. -/
theorem occ_eq_rep {x : S.EH → ℝ} (hx : x ∈ S.H.poly) (o : S.Occ) (c : Fin 3) :
    x (.inl (o, c)) = S.rep x o.1 := by
  have g0 := fun o => gadget_ext_eq (S.gadget_feasible hx o 0)
  have g1 := fun o => gadget_ext_eq (S.gadget_feasible hx o 1)
  -- within an occurrence
  have hc : ∀ o (c : Fin 3), x (.inl (o, c)) = x (.inl (o, 0)) := by
    intro o c
    have := g0 o (c + 1) 1
    simp only [xex, extEdge] at this
    simpa using this
  -- along `nxt`
  have hn : ∀ o, x (.inl (S.nxt o, 0)) = x (.inl (o, 0)) := by
    intro o
    have := g1 o 0 2
    simp only [xex, extEdge] at this
    rw [← hc (S.nxt o) 1]
    simpa using this
  rw [hc o c]
  obtain ⟨v, ⟨k, hk⟩⟩ := o
  unfold rep
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← nxt_mk S v k hk, hn]
    exact ih (by omega)

theorem rep_sol {x : S.EH → ℝ} (hx : x ∈ S.H.poly) : S.Sol (S.rep x) := by
  refine ⟨fun v => hx.1 _, fun r => ?_⟩
  have : ∑ e ∈ univ.filter (fun e => (.inl (r, 0) : S.VH) ∈ S.edge e), x e = 1 := hx.2 (.inl (r, 0))
  rw [row_sum] at this
  rw [← this]
  exact sum_congr rfl fun o _ => (S.occ_eq_rep hx o 0).symm

/-! ### Generic facts about the polytope -/

lemma nxt_fst (o : S.Occ) : (S.nxt o).1 = o.1 := rfl

lemma extEdge_fst (o : S.Occ) (f : Fin 2) (c : Fin 3) : (S.extEdge o f c).1.1 = o.1 := by
  unfold extEdge
  fin_cases f <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> split_ifs <;> rfl

lemma edge_nonempty (e : S.EH) : (S.edge e).Nonempty := by
  rcases e with ⟨o, c⟩ | ⟨o, f, ij⟩ <;> simp [edge]

/-- Nonnegativity and the vertex equations already give membership. -/
lemma mem_poly_of {x : S.EH → ℝ} (h0 : ∀ e, 0 ≤ x e)
    (h1 : ∀ v, ∑ e ∈ univ.filter (fun e => v ∈ S.edge e), x e = 1) : x ∈ S.H.poly := by
  refine ⟨fun e => ⟨h0 e, ?_⟩, h1⟩
  obtain ⟨v, hv⟩ := S.edge_nonempty e
  rw [← h1 v]
  exact single_le_sum (fun e _ => h0 e) (by simp [hv])

/-- A zero-one point of `P_H` is a perfect matching. -/
lemma isPM_of {x : S.EH → ℝ} (hx : x ∈ S.H.poly) (h01 : ∀ e, x e = 0 ∨ x e = 1) :
    S.H.IsPM (fun e => decide (x e = 1)) := by
  intro v
  have hv : ∑ e ∈ univ.filter (fun e => v ∈ S.edge e), x e = 1 := hx.2 v
  have : ∑ e ∈ univ.filter (fun e => v ∈ S.edge e), x e =
      ((univ.filter fun e => decide (x e = 1) = true ∧ v ∈ S.H.edge e).card : ℝ) := by
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter, sum_filter]
    refine sum_congr rfl fun e _ => ?_
    show _ = if decide (x e = 1) = true ∧ v ∈ S.edge e then ((1 : ℕ) : ℝ) else 0
    rcases h01 e with h | h <;> simp [h]
  rw [this] at hv
  exact_mod_cast hv

/-! ### Solutions extend -/

/-- The extension of a variable assignment. -/
def ext (p : V → ℝ) : S.EH → ℝ
  | .inl (o, _) => p o.1
  | .inr (o, _, ij) => (1 - p o.1) * m0 ij.1 + p o.1 * m1 ij.1

lemma xin_ext (p : V → ℝ) (o : S.Occ) (f : Fin 2) :
    S.xin (S.ext p) o f = fun ij => (1 - p o.1) * m0 ij + p o.1 * m1 ij := by
  funext ij
  unfold xin
  split_ifs with h
  · rfl
  · push_neg at h; subst h
    simp [m0, m1, m0N, m1N]

lemma xex_ext (p : V → ℝ) (o : S.Occ) (f : Fin 2) :
    S.xex (S.ext p) o f = fun _ => p o.1 := by
  funext c
  unfold xex
  rw [← S.extEdge_fst o f c]
  rfl

lemma ext_nonneg {p : V → ℝ} (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) (e : S.EH) : 0 ≤ S.ext p e := by
  rcases e with ⟨o, c⟩ | ⟨o, f, ij⟩
  · exact (hp _).1
  · exact (gadget_attains (hp o.1).1 (hp o.1).2).1 ij.1

theorem ext_mem {p : V → ℝ} (hp : S.Sol p) : S.ext p ∈ S.H.poly := by
  refine S.mem_poly_of (S.ext_nonneg hp.1) fun v => ?_
  rcases v with ⟨r, c⟩ | ⟨o, f, c, i⟩
  · rw [row_sum]; exact hp.2 r
  · rw [gadget_sum, xin_ext, xex_ext]
    exact (gadget_attains (hp.1 o.1).1 (hp.1 o.1).2).2.2 c i

theorem rep_ext (p : V → ℝ) : S.rep (S.ext p) = p := rfl

theorem ext_01 {p : V → ℝ} (hp : ∀ v, p v = 0 ∨ p v = 1) (e : S.EH) :
    S.ext p e = 0 ∨ S.ext p e = 1 := by
  rcases e with ⟨o, c⟩ | ⟨o, f, ij⟩
  · exact hp _
  · change (1 - p o.1) * m0 ij.1 + p o.1 * m1 ij.1 = 0 ∨
      (1 - p o.1) * m0 ij.1 + p o.1 * m1 ij.1 = 1
    unfold m0 m1 m0N m1N
    rcases hp o.1 with h | h <;> rw [h] <;> split_ifs <;> norm_num

/-! ### Degrees -/

lemma deg_eq_sum (v : S.VH) :
    (S.H.deg v : ℝ) = ∑ e ∈ univ.filter (fun e => v ∈ S.edge e), (fun _ => (1 : ℝ)) e := by
  unfold HG.deg; rw [card_eq_sum_ones, Nat.cast_sum]; simp; rfl

theorem deg_row (r : R) (c : Fin 3) :
    S.H.deg (.inl (r, c)) = (univ.filter fun o : S.Occ => S.rowOf o = r).card := by
  have := S.deg_eq_sum (.inl (r, c))
  rw [row_sum] at this
  have h2 : ((univ.filter fun o : S.Occ => S.rowOf o = r).card : ℝ) =
      ∑ o ∈ univ.filter (fun o : S.Occ => S.rowOf o = r), (1 : ℝ) := by simp
  exact_mod_cast this.trans h2.symm

theorem deg_gadget (o : S.Occ) (f : Fin 2) (c : Fin 3) (i : ZMod 3) :
    S.H.deg (.inr (o, f, c, i)) = 3 := by
  have := S.deg_eq_sum (.inr (o, f, c, i))
  rw [gadget_sum] at this
  have h : row (S.xin (fun _ => 1) o f) (S.xex (fun _ => 1) o f) c i = 3 := by
    unfold row
    have hd := gadget_degree c i
    rw [sum_congr rfl (g := fun _ => (1 : ℝ)) (fun ij hij => by
      unfold xin; rw [dif_pos (mem_erase.1 (mem_filter.1 hij).1).1])]
    rw [sum_const, nsmul_eq_mul, mul_one, hd]
    have : S.xex (fun _ => (1 : ℝ)) o f c = 1 := rfl
    rw [this]
    split_ifs <;> norm_num
  rw [h] at this
  exact_mod_cast this

/-! ### Three-partite and linear -/

theorem tripartite : S.H.Tripartite := by
  intro e c'
  rcases e with ⟨o, c⟩ | ⟨o, f, ij⟩
  · show ((S.edge (.inl (o, c))).filter fun v => S.part v = c').card = 1
    simp only [edge]
    fin_cases c <;> fin_cases c' <;>
      simp (config := { decide := true }) [filter_insert, filter_singleton]
  · show ((S.edge (.inr (o, f, ij))).filter fun v => S.part v = c').card = 1
    simp only [edge]
    fin_cases c' <;> simp (config := { decide := true }) [filter_insert, filter_singleton]

lemma extEdge_inj (o : S.Occ) (f : Fin 2) {c c' : Fin 3}
    (h : S.extEdge o f c = S.extEdge o f c') : c = c' := by
  unfold extEdge at h
  fin_cases f <;> fin_cases c <;> fin_cases c' <;>
    simp_all (config := { decide := true })

theorem linear : S.H.Linear := by
  intro e e' hne
  refine card_le_one.2 fun a ha b hb => ?_
  rw [mem_inter] at ha hb
  rcases e with ⟨o, c⟩ | ⟨o, f, ij⟩ <;> rcases e' with ⟨o', c'⟩ | ⟨o', f', ij'⟩
  · -- two occurrence edges share only row vertices
    have key : ∀ w, w ∈ S.edge (.inl (o, c)) → w ∈ S.edge (.inl (o', c')) →
        w = .inl (S.rowOf o, c) := by
      intro w h1 h2
      rcases w with ⟨r, k⟩ | ⟨o'', f'', k, i⟩
      · rw [mem_edge_row] at h1
        obtain ⟨o1, h, h'⟩ := h1
        simp only [Sum.inl.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [h']
      · rw [mem_edge_occ_gadget] at h1 h2
        exact absurd (by rw [← h1.2, h2.2]) hne
    rw [key a ha.1 ha.2, key b hb.1 hb.2]
  · -- occurrence edge and internal edge: one vertex of the gadget at most
    have hga : ∀ w, w ∈ S.edge (.inl (o, c)) → w ∈ S.edge (.inr (o', f', ij')) →
        ∃ k, w = .inr (o', f', k, 0) ∧ S.extEdge o' f' k = (o, c) := by
      intro w h1 h2
      rcases w with ⟨r, k⟩ | ⟨o'', f'', k, i⟩
      · rw [mem_edge_row] at h2; obtain ⟨_, h, _⟩ := h2; cases h
      · rw [mem_edge_occ_gadget] at h1
        rw [mem_edge_inner_gadget] at h2
        obtain ⟨rfl, rfl, -⟩ := h2
        exact ⟨k, by rw [h1.1], h1.2⟩
    obtain ⟨k, rfl, hk⟩ := hga a ha.1 ha.2
    obtain ⟨k', rfl, hk'⟩ := hga b hb.1 hb.2
    rw [S.extEdge_inj o' f' (hk.trans hk'.symm)]
  · have hga : ∀ w, w ∈ S.edge (.inl (o', c')) → w ∈ S.edge (.inr (o, f, ij)) →
        ∃ k, w = .inr (o, f, k, 0) ∧ S.extEdge o f k = (o', c') := by
      intro w h1 h2
      rcases w with ⟨r, k⟩ | ⟨o'', f'', k, i⟩
      · rw [mem_edge_row] at h2; obtain ⟨_, h, _⟩ := h2; cases h
      · rw [mem_edge_occ_gadget] at h1
        rw [mem_edge_inner_gadget] at h2
        obtain ⟨rfl, rfl, -⟩ := h2
        exact ⟨k, by rw [h1.1], h1.2⟩
    obtain ⟨k, rfl, hk⟩ := hga a ha.2 ha.1
    obtain ⟨k', rfl, hk'⟩ := hga b hb.2 hb.1
    rw [S.extEdge_inj o f (hk.trans hk'.symm)]
  · -- two internal edges
    have hg : ∀ w, w ∈ S.edge (.inr (o, f, ij)) → w ∈ S.edge (.inr (o', f', ij')) →
        o' = o ∧ f' = f ∧ ∃ k i, w = .inr (o, f, k, i) ∧ (k, i) ∈ edgeVerts ij.1 ∩ edgeVerts ij'.1 := by
      intro w h1 h2
      rcases w with ⟨r, k⟩ | ⟨o'', f'', k, i⟩
      · rw [mem_edge_row] at h2; obtain ⟨_, h, _⟩ := h2; cases h
      · rw [mem_edge_inner_gadget] at h1 h2
        obtain ⟨rfl, rfl, h1⟩ := h1
        obtain ⟨rfl, rfl, h2⟩ := h2
        refine ⟨rfl, rfl, k, i, rfl, ?_⟩
        simp only [mem_inter, edgeVerts, mem_image, mem_univ, true_and, Prod.mk.injEq]
        exact ⟨⟨k, rfl, h1⟩, ⟨k, rfl, h2⟩⟩
    obtain ⟨rfl, rfl, k, i, rfl, hki⟩ := hg a ha.1 ha.2
    obtain ⟨-, -, k', i', rfl, hki'⟩ := hg b hb.1 hb.2
    have hne' : ij.1 ≠ ij'.1 := fun h => hne (by rw [Subtype.ext h])
    have := card_le_one.1 (gadget_linear _ (by simp [internal, ij.2]) _
      (by simp [internal, ij'.2]) hne') _ hki _ hki'
    simp only [Prod.mk.injEq] at this
    rw [this.1, this.2]

/-! ### Size -/

theorem card_edges : Fintype.card S.EH = 19 * Fintype.card S.Occ := by
  have : Fintype.card Inner = 8 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_prod, ZMod.card]
  simp only [EH, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, this]
  ring

/-! ### Ports and the gain -/

/-- Port edge of a variable. -/
def port (v : V) : S.EH := .inl (⟨v, 0⟩, 0)

lemma port_inj : Function.Injective S.port := by
  intro v w h
  simp only [port, Sum.inl.injEq, Prod.mk.injEq] at h
  exact congrArg Sigma.fst h.1

open Classical in
/-- The matching of the compiled instance: `port v ← port w` whenever `v ← w` in `Mv`. -/
noncomputable def lift (Mv : Matching V) : Matching S.EH where
  src e := if h : ∃ v, S.port v = e then (Mv.src h.choose).map S.port else none
  inj e e' j h h' := by
    split_ifs at h h' with h1 h2
    · simp only [Option.map_eq_some_iff] at h h'
      obtain ⟨a, ha, rfl⟩ := h
      obtain ⟨a', ha', hae⟩ := h'
      have := S.port_inj hae; subst this
      have := Mv.inj _ _ _ ha ha'
      rw [← h1.choose_spec, ← h2.choose_spec, this]
  sq_zero e j h := by
    split_ifs at h with h1
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    have hz := Mv.sq_zero _ _ ha
    have hex : ∃ v, S.port v = S.port a := ⟨a, rfl⟩
    rw [dif_pos hex]
    have : hex.choose = a := S.port_inj hex.choose_spec
    rw [this, hz]; rfl

lemma lift_apply_port (Mv : Matching V) (x : S.EH → ℝ) (v : V) :
    (S.lift Mv).apply x (S.port v) = Mv.apply (S.rep x) v := by
  have hex : ∃ w, S.port w = S.port v := ⟨v, rfl⟩
  have hc : hex.choose = v := S.port_inj hex.choose_spec
  unfold Matching.apply lift
  simp only [dif_pos hex, hc]
  rcases Mv.src v with _ | w <;> rfl

lemma lift_src_other (Mv : Matching V) (e : S.EH) (he : ∀ v, S.port v ≠ e) :
    (S.lift Mv).src e = none := by
  show (if h : ∃ v, S.port v = e then (Mv.src h.choose).map S.port else none) = none
  rw [dif_neg (fun ⟨v, hv⟩ => he v hv)]

lemma lift_apply_other (Mv : Matching V) (x : S.EH → ℝ) (e : S.EH) (he : ∀ v, S.port v ≠ e) :
    (S.lift Mv).apply x e = 0 := by
  unfold Matching.apply
  rw [lift_src_other _ _ _ he]

/-- The compiled gain is exactly the gain of the representatives. -/
theorem Gain_lift (Mv : Matching V) (x z : S.EH → ℝ) :
    Gain (S.lift Mv) x z = Gain Mv (S.rep x) (S.rep z) := by
  unfold Gain dot
  classical
  rw [← sum_subset (subset_univ (univ.image S.port))]
  · rw [sum_image (fun v _ w _ h => S.port_inj h)]
    refine sum_congr rfl fun v _ => ?_
    rw [lift_apply_port]; rfl
  · intro e _ he
    rw [lift_apply_other]
    · ring
    · intro v hv; exact he (mem_image.2 ⟨v, mem_univ _, hv⟩)

end OccSystem

end Lemmata.PolyhedralPPAD.Compiler
