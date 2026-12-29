module

public import Lemmata.PolyhedralPPAD.Compiler.Assemble

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Padding to the degree profile

Manuscript: proof of `thm:core`, part (1), first paragraph.

Given a row system with rows of size one to three, add fresh variables `u, v, c, d` with the
rows `u+v=1`, `u+v+c=1`, `u+v+d=1`, which force `c = d = 0`. Pad every row of size two by `c`
and every singleton by `c` and `d`. In addition, give every variable `x` a complement `x̄`
with the row `x + x̄ + c = 1`; this makes every variable occur, which the three-colour
construction needs, and costs one row per variable. Afterwards every row has size three
except `u+v=1`.

`padCompile` composes this with `Compilable.compile`; `padDecode` reads off the original
variables. `padCompile_sound` is the soundness of the compiler for arbitrary row systems
with rows of size one to three and an integral solution, and `padCompile_card` bounds the
dimension.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Compiler.Pad

open RowSys

variable (S : RowSys)

abbrev V' := S.V ⊕ S.V ⊕ Fin 4
abbrev R' := S.R ⊕ S.V ⊕ Fin 3
abbrev Slot := Σ r : S.R, Fin (3 - S.size r)
abbrev O' := S.O ⊕ Slot S ⊕ (S.V × Fin 3) ⊕ Fin 8

/-- Special occurrences: `u v | u v c | u v d`, with `u = 0, v = 1, c = 2, d = 3`. -/
def spVar : Fin 8 → Fin 4 := ![0, 1, 0, 1, 2, 0, 1, 3]
def spRow : Fin 8 → Fin 3 := ![0, 0, 1, 1, 1, 2, 2, 2]

def var' : O' S → V' S
  | .inl o => .inl (S.var o)
  | .inr (.inl ⟨_, k⟩) => .inr (.inr (if k.val = 0 then 2 else 3))
  | .inr (.inr (.inl (v, j))) =>
      if j = 0 then .inl v else if j = 1 then .inr (.inl v) else .inr (.inr 2)
  | .inr (.inr (.inr j)) => .inr (.inr (spVar j))

def row' : O' S → R' S
  | .inl o => .inl (S.row o)
  | .inr (.inl ⟨r, _⟩) => .inl r
  | .inr (.inr (.inl (v, _))) => .inr (.inl v)
  | .inr (.inr (.inr j)) => .inr (.inr (spRow j))

/-- The padded row system. -/
abbrev pad : RowSys where
  V := V' S
  R := R' S
  O := O' S
  var := var' S
  row := row' S

/-! ### Row sums of the padded system -/

variable {S}

lemma sum_orig {β : Type} [AddCommMonoid β] (g : O' S → β) (r : S.R) :
    ∑ o ∈ univ.filter (fun o => row' S o = .inl r), g o =
      ∑ o ∈ univ.filter (fun o => S.row o = r), g (.inl o) +
        ∑ k : Fin (3 - S.size r), g (.inr (.inl ⟨r, k⟩)) := by
  rw [sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, sum_filter]
  simp only [row', Sum.inl.injEq, reduceCtorEq, if_false, sum_const_zero, add_zero]
  congr 1
  rw [Fintype.sum_sigma, sum_eq_single r]
  · simp
  · intro r' _ hr; simp [hr]
  · simp

lemma sum_comp {β : Type} [AddCommMonoid β] (g : O' S → β) (v : S.V) :
    ∑ o ∈ univ.filter (fun o => row' S o = .inr (.inl v)), g o =
      g (.inr (.inr (.inl (v, 0)))) + g (.inr (.inr (.inl (v, 1)))) +
        g (.inr (.inr (.inl (v, 2)))) := by
  rw [sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [row', reduceCtorEq, if_false, sum_const_zero, zero_add, add_zero, Sum.inr.injEq,
    Sum.inl.injEq]
  have : ∀ s : Slot S, (if (Sum.inl s.1 : R' S) = .inr (.inl v) then g (.inr (.inl s)) else 0) = 0 :=
    fun s => by simp
  rw [Fintype.sum_prod_type, sum_eq_single v]
  · simp [Fin.sum_univ_three]
  · intro w _ hw; simp [hw]
  · simp

lemma sum_sp {β : Type} [AddCommMonoid β] (g : O' S → β) (t : Fin 3) :
    ∑ o ∈ univ.filter (fun o => row' S o = .inr (.inr t)), g o =
      ∑ j : Fin 8, if spRow j = t then g (.inr (.inr (.inr j))) else 0 := by
  rw [sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [row', reduceCtorEq, if_false, sum_const_zero, zero_add, Sum.inr.injEq]

/-! ### Solutions -/

/-- Special variable `k`. -/
abbrev sp (k : Fin 4) : V' S := .inr (.inr k)

lemma sp_rows {p : V' S → ℝ} (hp : (pad S).Sol p) :
    p (sp 0) + p (sp 1) = 1 ∧ p (sp 0) + p (sp 1) + p (sp 2) = 1 ∧
      p (sp 0) + p (sp 1) + p (sp 3) = 1 := by
  have h := fun t => hp.2 (.inr (.inr t))
  have e := fun t => sum_sp (S := S) (fun o => p (var' S o)) t
  refine ⟨?_, ?_, ?_⟩
  · have := (e 0).symm.trans (h 0)
    simpa [Fin.sum_univ_eight, spRow, spVar, var'] using this
  · have := (e 1).symm.trans (h 1)
    simpa [Fin.sum_univ_eight, spRow, spVar, var', add_assoc] using this
  · have := (e 2).symm.trans (h 2)
    simpa [Fin.sum_univ_eight, spRow, spVar, var', add_assoc] using this

lemma cd_zero {p : V' S → ℝ} (hp : (pad S).Sol p) : p (sp 2) = 0 ∧ p (sp 3) = 0 := by
  obtain ⟨h0, h1, h2⟩ := sp_rows hp
  constructor <;> linarith

/-- The decoder of the padding: the original variables. -/
def restrict (p : V' S → ℝ) : S.V → ℝ := fun v => p (.inl v)

theorem restrict_sol {p : V' S → ℝ} (hp : (pad S).Sol p) : S.Sol (restrict p) := by
  refine ⟨fun v => hp.1 _, fun r => ?_⟩
  have h := hp.2 (.inl r)
  have e := sum_orig (S := S) (fun o => p (var' S o)) r
  have hz : ∑ k : Fin (3 - S.size r), p (var' S (.inr (.inl ⟨r, k⟩))) = 0 := by
    refine sum_eq_zero fun k _ => ?_
    simp only [var']
    split_ifs
    · exact (cd_zero hp).1
    · exact (cd_zero hp).2
  rw [hz, add_zero] at e
  have := e.symm.trans h
  simpa [restrict, var'] using this

/-- Extension of an original solution: complements, `u = 1`, `v = c = d = 0`. -/
def extend (q : S.V → ℝ) : V' S → ℝ
  | .inl v => q v
  | .inr (.inl v) => 1 - q v
  | .inr (.inr k) => if k = 0 then 1 else 0

theorem extend_sol {q : S.V → ℝ} (hq : S.Sol q) : (pad S).Sol (extend q) := by
  refine ⟨fun v => ?_, fun r' => ?_⟩
  · rcases v with v | v | k
    · exact hq.1 v
    · exact ⟨by simp [extend]; exact (hq.1 v).2, by simp [extend]; exact (hq.1 v).1⟩
    · simp only [extend]; split_ifs <;> norm_num
  · rcases r' with r | v | t
    · show ∑ o ∈ univ.filter (fun o => row' S o = .inl r), extend q (var' S o) = 1
      rw [sum_orig]
      have hz : ∑ k : Fin (3 - S.size r), extend q (var' S (.inr (.inl ⟨r, k⟩))) = 0 :=
        sum_eq_zero fun k _ => by simp only [var', extend]; split_ifs <;> simp_all
      rw [hz, add_zero]
      simpa [var', extend] using hq.2 r
    · show ∑ o ∈ univ.filter (fun o => row' S o = .inr (.inl v)), extend q (var' S o) = 1
      rw [sum_comp]
      simp [var', extend]
    · show ∑ o ∈ univ.filter (fun o => row' S o = .inr (.inr t)), extend q (var' S o) = 1
      rw [sum_sp]
      fin_cases t <;> simp [Fin.sum_univ_eight, spRow, spVar, var', extend]

theorem restrict_extend (q : S.V → ℝ) : restrict (extend q) = q := rfl

/-! ### Sizes and coverage -/

lemma size_pad (r' : R' S) (hS : ∀ r, S.size r ≤ 3) :
    (pad S).size r' = if r' = .inr (.inr 0) then 2 else 3 := by
  unfold RowSys.size
  rw [card_eq_sum_ones]
  rcases r' with r | v | t
  · show ∑ o ∈ univ.filter (fun o => row' S o = .inl r), 1 = _
    rw [sum_orig]
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, reduceCtorEq,
      if_false]
    show S.size r + (3 - S.size r) = 3
    have := hS r; omega
  · show ∑ o ∈ univ.filter (fun o => row' S o = .inr (.inl v)), 1 = _
    rw [sum_comp]; simp
  · show ∑ o ∈ univ.filter (fun o => row' S o = .inr (.inr t)), 1 = _
    rw [sum_sp]
    fin_cases t <;> simp [Fin.sum_univ_eight, spRow]

lemma covers : (pad S).Covers := by
  rintro (v | v | k)
  · exact ⟨.inr (.inr (.inl (v, 0))), by simp [pad, var']⟩
  · exact ⟨.inr (.inr (.inl (v, 1))), by simp [pad, var']⟩
  · fin_cases k
    · exact ⟨.inr (.inr (.inr 0)), rfl⟩
    · exact ⟨.inr (.inr (.inr 1)), rfl⟩
    · exact ⟨.inr (.inr (.inr 4)), rfl⟩
    · exact ⟨.inr (.inr (.inr 7)), rfl⟩

lemma card_padOcc (hS : ∀ r, 1 ≤ S.size r) :
    Fintype.card (O' S) ≤ 3 * Fintype.card S.O + 3 * Fintype.card S.V + 8 := by
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fintype.card_prod]
  have hR : ∑ r : S.R, (3 - S.size r) ≤ 2 * Fintype.card S.O := by
    calc ∑ r : S.R, (3 - S.size r) ≤ ∑ r : S.R, 2 * S.size r :=
          sum_le_sum fun r _ => by have := hS r; omega
      _ = 2 * Fintype.card S.O := by
          rw [← mul_sum]
          congr 1
          unfold RowSys.size
          rw [← card_univ, ← card_eq_sum_card_fiberwise (fun o _ => mem_univ (S.row o))]
  omega

end Pad

/-! ### The compiler for arbitrary row systems -/

open Pad

/-- Input of the compiler: a row system with rows of size one to three, a matching on its
variables and an integral solution. -/
structure CompilerInput where
  S : RowSys
  Mv : Matching S.V
  size_pos : ∀ r, 1 ≤ S.size r
  size_le : ∀ r, S.size r ≤ 3
  p0 : S.V → Bool
  p0_sol : S.Sol fun v => if p0 v then 1 else 0

namespace CompilerInput

variable (I : CompilerInput)

/-- The integral solution of the padded system. -/
def p0' : V' I.S → Bool
  | .inl v => I.p0 v
  | .inr (.inl v) => !I.p0 v
  | .inr (.inr k) => decide (k = 0)

lemma p0'_eq : (fun v => if I.p0' v then (1 : ℝ) else 0) =
    extend (fun v => if I.p0 v then 1 else 0) := by
  funext v
  rcases v with v | v | k
  · rfl
  · by_cases h : I.p0 v <;> simp [p0', extend, h]
  · by_cases h : k = 0 <;> simp [p0', extend, h]

/-- The padded system as compiler input for the three-colour construction. -/
noncomputable def toCompilable : Compilable where
  S := pad I.S
  Mv := Reindex.push ⟨Sum.inl, Sum.inl_injective⟩ I.Mv
  covers := covers
  sizes r := by rw [size_pad r I.size_le]; split_ifs <;> simp
  two := by
    rw [card_eq_one]
    refine ⟨(.inr (.inr 0) : (pad I.S).R), ?_⟩
    ext r
    rw [mem_filter, size_pad r I.size_le, Finset.mem_singleton]
    by_cases h : r = (.inr (.inr 0) : (pad I.S).R)
    · simp only [h, if_true, mem_univ, true_and]
    · simp only [h, if_false, mem_univ, true_and]; norm_num
  p0 := I.p0'
  p0_sol := by
    have := extend_sol I.p0_sol
    rw [← p0'_eq] at this
    exact this

/-- The compiled instance of class (1). -/
noncomputable def build : MatchingInstance := I.toCompilable.compile

/-- The decoder. -/
noncomputable def decode (x : Fin I.build.H.ne → ℝ) : I.S.V → ℝ :=
  restrict (I.toCompilable.decode x)

theorem build_card : I.build.H.ne ≤ 19 * (3 * Fintype.card I.S.O + 3 * Fintype.card I.S.V + 8) := by
  rw [show I.build.H.ne = 19 * Fintype.card (O' I.S) from I.toCompilable.compile_card]
  have := card_padOcc I.size_pos
  omega

/-- **Soundness of the compiler.** At a point of `P_H` with normalized gap at most `ρ`, the
decoded assignment solves the row system, and its gain against every solution is at most
`ρ · n`. -/
theorem sound {x : Fin I.build.H.ne → ℝ} {ρ : ℝ}
    (hx : x ∈ I.build.H.matchingPolytope)
    (hgap : GapLE I.build.H.matchingPolytope I.build.M x ρ) :
    I.S.Sol (I.decode x) ∧
      ∀ q, I.S.Sol q → Gain I.Mv (I.decode x) q ≤ ρ * I.build.H.ne := by
  obtain ⟨hs, hg⟩ := I.toCompilable.compile_sound hx hgap
  refine ⟨restrict_sol hs, fun q hq => ?_⟩
  have := hg (extend q) (extend_sol hq)
  have e : Gain I.toCompilable.Mv (I.toCompilable.decode x) (extend q) =
      Gain I.Mv (I.decode x) q := Reindex.Gain_push _ _ _ _
  rw [e] at this
  rw [show (I.build.H.ne : ℝ) = 19 * Fintype.card (O' I.S) by
    exact_mod_cast I.toCompilable.compile_card]
  exact this

end CompilerInput

end Lemmata.PolyhedralPPAD.Compiler
