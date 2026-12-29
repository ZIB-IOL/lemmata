module

public import Lemmata.PolyhedralPPAD.Compiler.ThreeColour

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The three-colour construction with relaxed rows

Manuscript: proof of `thm:core`, part 2: "If every row holds within `e`, the class sums of a
gadget show that its three external values differ by at most `6e`, and a chain of at most `2n`
gadgets brings all copies of a variable within `12ne` of each other. … For a comparison
replace exactly the components that change by exact solutions and leave all other coordinates
as they are; this is feasible since the components share no rows."

* `polyR ζ`: the box and `|∑_{e ∋ v} x_e − 1| ≤ ζ` at every vertex.
* `gadget_close`: the external values of a gadget differ by at most `6ζ`.
* `occ_close`: every copy is within `12Nζ` of the representative (`N` occurrences).
* `rep_rows`: the representatives satisfy every row within `(1 + 3·12N)ζ` if rows have at
  most three occurrences.
* Owners: a map `own` from variables to components such that each row lies in one component.
  `repl x p` takes `ext p` on the edges of the changed components and `x` elsewhere.
  `repl_mem`: if `p` is bounded on the changed components and satisfies their rows, then
  `repl x p ∈ polyR ζ`; `rep_repl` reads it back.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Compiler

open Lemmata.PolyhedralPPAD.Gadget

namespace OccSystem

variable {V R : Type} [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq R] (S : OccSystem V R)

/-- The relaxed polytope. -/
def polyR (ζ : ℝ) : Set (S.EH → ℝ) :=
  {x | (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
    ∀ v, |∑ e ∈ univ.filter (fun e => v ∈ S.edge e), x e - 1| ≤ ζ}

variable {S}

lemma polyR_of_poly {x : S.EH → ℝ} (hx : x ∈ S.H.poly) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    x ∈ S.polyR ζ :=
  ⟨fun e => hx.1 e, fun v => by
    rw [show ∑ e ∈ univ.filter (fun e => v ∈ S.edge e), x e = 1 from hx.2 v]
    simpa using hζ⟩

/-- `lem:gadget` with relaxed rows. -/
lemma gadget_ext_close {x : ZMod 3 × ZMod 3 → ℝ} {ext : Fin 3 → ℝ} {ζ : ℝ}
    (h : ∀ c v, |row x ext c v - 1| ≤ ζ) (c c' : Fin 3) : |ext c - ext c'| ≤ 6 * ζ := by
  have hc := class_sum x ext c
  have hc' := class_sum x ext c'
  have e : ext c - ext c' = ∑ v, (row x ext c v - 1) - ∑ v, (row x ext c' v - 1) := by
    simp only [sum_sub_distrib]; linarith
  rw [e]
  have b : ∀ c, |∑ v, (row x ext c v - 1)| ≤ 3 * ζ := fun c =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun v _ => h c v).trans (by simp))
  have := abs_sub (∑ v, (row x ext c v - 1)) (∑ v, (row x ext c' v - 1))
  linarith [b c, b c']

lemma gadget_close {x : S.EH → ℝ} {ζ : ℝ} (hx : x ∈ S.polyR ζ) (o : S.Occ) (f : Fin 2)
    (c c' : Fin 3) : |S.xex x o f c - S.xex x o f c'| ≤ 6 * ζ :=
  gadget_ext_close (fun c i => by rw [← gadget_sum]; exact hx.2 _) c c'

/-- **Copies are close to the representative.** -/
theorem occ_close {x : S.EH → ℝ} {ζ : ℝ} (hx : x ∈ S.polyR ζ) (o : S.Occ) (c : Fin 3) :
    |x (.inl (o, c)) - S.rep x o.1| ≤ 12 * (o.2.val + 1) * ζ := by
  have hζ : 0 ≤ ζ := (abs_nonneg _).trans (hx.2 (.inl (S.rowOf o, 0)))
  have hc : ∀ o (c : Fin 3), |x (.inl (o, c)) - x (.inl (o, 0))| ≤ 6 * ζ := by
    intro o c
    have := gadget_close hx o 0 (c + 1) 1
    simp only [xex, extEdge] at this
    simpa using this
  have hn : ∀ o, |x (.inl (S.nxt o, 0)) - x (.inl (o, 0))| ≤ 12 * ζ := by
    intro o
    have h1 := gadget_close hx o 1 0 2
    simp only [xex, extEdge] at h1
    have h2 := hc (S.nxt o) 1
    simp only [ite_true, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      ite_false] at h1
    have := abs_sub_le (x (.inl (S.nxt o, 0))) (x (.inl (S.nxt o, 1))) (x (.inl (o, 0)))
    rw [abs_sub_comm] at h2
    linarith
  have key : ∀ (v : V) (k : ℕ) (hk : k < S.d v),
      |x (.inl (⟨v, ⟨k, hk⟩⟩, 0)) - S.rep x v| ≤ 12 * k * ζ := by
    intro v k
    induction k with
    | zero => intro hk; simp [rep]
    | succ k ih =>
      intro hk
      have := hn ⟨v, ⟨k, by omega⟩⟩
      rw [nxt_mk S v k hk] at this
      have := abs_sub_le (x (.inl (⟨v, ⟨k + 1, hk⟩⟩, 0))) (x (.inl (⟨v, ⟨k, by omega⟩⟩, 0)))
        (S.rep x v)
      have := ih (by omega)
      push_cast; linarith
  obtain ⟨v, ⟨k, hk⟩⟩ := o
  have h1 := hc ⟨v, ⟨k, hk⟩⟩ c
  have h2 := key v k hk
  have := abs_sub_le (x (.inl (⟨v, ⟨k, hk⟩⟩, c))) (x (.inl (⟨v, ⟨k, hk⟩⟩, 0))) (S.rep x v)
  simp only
  linarith

lemma occ_close' {x : S.EH → ℝ} {ζ : ℝ} (hx : x ∈ S.polyR ζ) (o : S.Occ) (c : Fin 3) :
    |x (.inl (o, c)) - S.rep x o.1| ≤ 12 * Fintype.card S.Occ * ζ := by
  have hζ : 0 ≤ ζ := (abs_nonneg _).trans (hx.2 (.inl (S.rowOf o, 0)))
  refine (occ_close hx o c).trans ?_
  have : o.2.val + 1 ≤ Fintype.card S.Occ := by
    have h1 : o.2.val + 1 ≤ S.d o.1 := o.2.isLt
    have h2 : S.d o.1 ≤ Fintype.card S.Occ := by
      rw [Fintype.card_sigma]
      have := single_le_sum (f := fun v => Fintype.card (Fin (S.d v)))
        (fun _ _ => Nat.zero_le _) (mem_univ o.1)
      simpa using this
    omega
  have : ((o.2.val : ℝ) + 1) ≤ Fintype.card S.Occ := by exact_mod_cast this
  nlinarith

/-- **The representatives satisfy the rows approximately.** -/
theorem rep_rows {x : S.EH → ℝ} {ζ : ℝ} (hx : x ∈ S.polyR ζ)
    (hsz : ∀ r, (univ.filter fun o : S.Occ => S.rowOf o = r).card ≤ 3) (r : R) :
    |∑ o ∈ univ.filter (fun o : S.Occ => S.rowOf o = r), S.rep x o.1 - 1| ≤
      (1 + 36 * Fintype.card S.Occ) * ζ := by
  have hζ : 0 ≤ ζ := (abs_nonneg _).trans (hx.2 (.inl (r, 0)))
  have hv := hx.2 (.inl (r, 0))
  rw [row_sum] at hv
  have hd : |∑ o ∈ univ.filter (fun o : S.Occ => S.rowOf o = r), S.rep x o.1 -
      ∑ o ∈ univ.filter (fun o : S.Occ => S.rowOf o = r), x (.inl (o, 0))| ≤
      36 * Fintype.card S.Occ * ζ := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (g := fun _ => 12 * Fintype.card S.Occ * ζ) fun o _ => ?_).trans ?_
    · rw [abs_sub_comm]; exact occ_close' hx o 0
    · rw [sum_const, nsmul_eq_mul]
      have : ((univ.filter fun o : S.Occ => S.rowOf o = r).card : ℝ) ≤ 3 := by
        exact_mod_cast hsz r
      have : (0 : ℝ) ≤ 12 * Fintype.card S.Occ * ζ := by positivity
      nlinarith
  have := abs_sub_le (∑ o ∈ univ.filter (fun o : S.Occ => S.rowOf o = r), S.rep x o.1)
    (∑ o ∈ univ.filter (fun o : S.Occ => S.rowOf o = r), x (.inl (o, 0))) 1
  linarith

/-! ### Replacing components -/

section Owners

variable {C : Type} (own : V → C)

/-- The owner of an edge: the owner of the variable of its occurrence. -/
def eown : S.EH → C
  | .inl (o, _) => own o.1
  | .inr (o, _, _) => own o.1

variable (S) in
/-- Every row lies in one component. -/
def RowsOwned : Prop := ∀ o o' : S.Occ, S.rowOf o = S.rowOf o' → own o.1 = own o'.1

variable (ch : C → Prop) [DecidablePred ch]

/-- `ext p` on the changed components, `x` elsewhere. -/
def repl (x : S.EH → ℝ) (p : V → ℝ) : S.EH → ℝ :=
  fun e => if ch (eown own e) then S.ext p e else x e

lemma rep_repl (x : S.EH → ℝ) (p : V → ℝ) (v : V) :
    S.rep (repl own ch x p) v = if ch (own v) then p v else S.rep x v := by
  unfold rep repl eown; rfl

lemma ext_le_one {p : V → ℝ} {v : V} (hp : 0 ≤ p v ∧ p v ≤ 1) (o : S.Occ) (ho : o.1 = v)
    (f : Fin 2) (ij : Inner) : S.ext p (.inr (o, f, ij)) ≤ 1 := by
  subst ho
  show (1 - p o.1) * m0 ij.1 + p o.1 * m1 ij.1 ≤ 1
  unfold m0 m1 m0N m1N
  split_ifs <;> push_cast <;> nlinarith [hp.1, hp.2]

/-- **Replacing components preserves the relaxed polytope.** -/
theorem repl_mem {x : S.EH → ℝ} {ζ : ℝ} (hζ : 0 ≤ ζ) (hx : x ∈ S.polyR ζ)
    (hown : RowsOwned S own) {p : V → ℝ} (hp : ∀ v, ch (own v) → 0 ≤ p v ∧ p v ≤ 1)
    (hrow : ∀ o : S.Occ, ch (own o.1) →
      ∑ o' ∈ univ.filter (fun o' : S.Occ => S.rowOf o' = S.rowOf o), p o'.1 = 1) :
    repl own ch x p ∈ S.polyR ζ := by
  refine ⟨fun e => ?_, fun v => ?_⟩
  · unfold repl
    split_ifs with h
    · rcases e with ⟨o, c⟩ | ⟨o, f, ij⟩
      · exact hp o.1 h
      · exact ⟨(gadget_attains (hp o.1 h).1 (hp o.1 h).2).1 ij.1,
          ext_le_one (hp o.1 h) o rfl f ij⟩
    · exact hx.1 e
  · -- all edges at a vertex have one owner
    rcases v with ⟨r, c⟩ | ⟨o, f, c, i⟩
    · by_cases h : ∃ o, S.rowOf o = r ∧ ch (own o.1)
      · obtain ⟨o0, ho0, hch⟩ := h
        have e1 : ∑ e ∈ univ.filter (fun e => (.inl (r, c) : S.VH) ∈ S.edge e),
            repl own ch x p e =
            ∑ e ∈ univ.filter (fun e => (.inl (r, c) : S.VH) ∈ S.edge e), S.ext p e := by
          refine sum_congr rfl fun e he => ?_
          obtain ⟨o', rfl, ho'⟩ := (S.mem_edge_row r c e).1 (mem_filter.1 he).2
          have : ch (own o'.1) := by rw [hown o' o0 (ho'.trans ho0.symm)]; exact hch
          simp only [repl, eown, this, ite_true]
        rw [e1, row_sum]
        have : ∑ o ∈ univ.filter (fun o : S.Occ => S.rowOf o = r), S.ext p (.inl (o, c)) = 1 := by
          rw [← ho0]; exact hrow o0 hch
        rw [this]; simpa using hζ
      · push Not at h
        have e1 : ∑ e ∈ univ.filter (fun e => (.inl (r, c) : S.VH) ∈ S.edge e),
            repl own ch x p e =
            ∑ e ∈ univ.filter (fun e => (.inl (r, c) : S.VH) ∈ S.edge e), x e := by
          refine sum_congr rfl fun e he => ?_
          obtain ⟨o', rfl, ho'⟩ := (S.mem_edge_row r c e).1 (mem_filter.1 he).2
          simp only [repl, eown, h o' ho', ite_false]
        rw [e1]; exact hx.2 _
    · have howner : ∀ e ∈ univ.filter (fun e => (.inr (o, f, c, i) : S.VH) ∈ S.edge e),
          eown own e = own o.1 := by
        intro e he
        have he' := (mem_filter.1 he).2
        rcases e with ⟨o', c''⟩ | ⟨o', f', ij⟩
        · obtain ⟨-, hx'⟩ := (S.mem_edge_occ_gadget o' c'' o f c i).1 he'
          show own o'.1 = own o.1
          rw [← S.extEdge_fst o f c, hx']
        · obtain ⟨rfl, -, -⟩ := (S.mem_edge_inner_gadget o' f' ij o f c i).1 he'
          rfl
      by_cases h : ch (own o.1)
      · have e1 : ∑ e ∈ univ.filter (fun e => (.inr (o, f, c, i) : S.VH) ∈ S.edge e),
            repl own ch x p e =
            ∑ e ∈ univ.filter (fun e => (.inr (o, f, c, i) : S.VH) ∈ S.edge e), S.ext p e :=
          sum_congr rfl fun e he => by
            have : ch (eown own e) := by rw [howner e he]; exact h
            simp only [repl, this, ite_true]
        rw [e1, gadget_sum, xin_ext, xex_ext,
          (gadget_attains (hp o.1 h).1 (hp o.1 h).2).2.2 c i]
        simpa using hζ
      · have e1 : ∑ e ∈ univ.filter (fun e => (.inr (o, f, c, i) : S.VH) ∈ S.edge e),
            repl own ch x p e =
            ∑ e ∈ univ.filter (fun e => (.inr (o, f, c, i) : S.VH) ∈ S.edge e), x e :=
          sum_congr rfl fun e he => by
            have : ¬ ch (eown own e) := by rw [howner e he]; exact h
            simp only [repl, this, ite_false]
        rw [e1]; exact hx.2 _

end Owners

end OccSystem

end Lemmata.PolyhedralPPAD.Compiler
