module

public import Lemmata.PolyhedralPPAD.Compiler.ThreeColour
public import Lemmata.PolyhedralPPAD.Basic.Ranked

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Row systems and the assembled matching instance

Manuscript: Section 8, "Equality with three colours" and the proof of `thm:core`, part (1).

A *row system* has variables `V`, rows `R` and occurrences `O`; occurrence `o` puts the
variable `var o` into the row `row o`. Its solutions are the points `p ∈ [0,1]^V` at which
every row sums to one, with multiplicity. Together with a matching matrix `Mv` on `V` it is
a variational inequality on the solution set.

`compile` turns a row system whose rows have size two or three, exactly one row having size
two, and which has an integral solution, into a `MatchingInstance`. `decode` reads a
variable assignment off a point of `P_H`. The soundness theorem `compile_sound` is the
whole content of the compiler: at every point of `P_H` with normalized gap at most `ρ`,
the decoded assignment is a solution and its unnormalized gain against every solution is
at most `ρ · n`, where `n = 19 · |O|` (`compile_card`).
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Compiler

/-- A row system. -/
structure RowSys where
  V : Type
  R : Type
  O : Type
  [fV : Fintype V]
  [dV : DecidableEq V]
  [fR : Fintype R]
  [dR : DecidableEq R]
  [fO : Fintype O]
  [dO : DecidableEq O]
  [rV : Ranked V]
  [rR : Ranked R]
  [rO : Ranked O]
  var : O → V
  row : O → R

attribute [instance] RowSys.fV RowSys.dV RowSys.fR RowSys.dR RowSys.fO RowSys.dO RowSys.rV
  RowSys.rR RowSys.rO

namespace RowSys

variable (S : RowSys)

def Sol (p : S.V → ℝ) : Prop :=
  (∀ v, 0 ≤ p v ∧ p v ≤ 1) ∧ ∀ r, ∑ o ∈ univ.filter (fun o => S.row o = r), p (S.var o) = 1

/-- Number of occurrences in a row. -/
def size (r : S.R) : ℕ := (univ.filter fun o => S.row o = r).card

/-- Every variable occurs. -/
def Covers : Prop := ∀ v, ∃ o, S.var o = v

/-- Fibre size. -/
def d (v : S.V) : ℕ := Fintype.card {o // S.var o = v}

/-- The occurrences of `v`, in increasing rank (`Ranked.ordEquiv`): an explicit numbering. -/
def fibreEquiv (v : S.V) : Fin (S.d v) ≃ {o // S.var o = v} :=
  (finCongr (by rw [d, Fintype.card_subtype])).trans
    ((Ranked.ordEquiv (univ.filter fun o => S.var o = v)).trans
      (Equiv.subtypeEquivRight fun o => by simp))

/-- Occurrences in the per-variable indexing of `OccSystem`. -/
def occEquiv : (Σ v, Fin (S.d v)) ≃ S.O :=
  (Equiv.sigmaCongrRight fun v => S.fibreEquiv v).trans (Equiv.sigmaFiberEquiv S.var)

lemma var_occEquiv (o : Σ v, Fin (S.d v)) : S.var (S.occEquiv o) = o.1 :=
  (S.fibreEquiv o.1 o.2).2

/-- The `OccSystem` of a covering row system. -/
noncomputable def toOcc (h : S.Covers) : OccSystem S.V S.R where
  d := S.d
  d_pos v := by
    obtain ⟨o, ho⟩ := h v
    exact Fintype.card_pos_iff.2 ⟨⟨o, ho⟩⟩
  rowOf o := S.row (S.occEquiv o)

variable {S}

lemma toOcc_rowsum (h : S.Covers) (f : S.O → ℝ) (r : S.R) :
    ∑ o ∈ univ.filter (fun o : (S.toOcc h).Occ => (S.toOcc h).rowOf o = r), f (S.occEquiv o) =
      ∑ o ∈ univ.filter (fun o => S.row o = r), f o := by
  rw [sum_filter, sum_filter]
  exact S.occEquiv.sum_comp (fun o => if S.row o = r then f o else 0)

lemma toOcc_sol (h : S.Covers) {p : S.V → ℝ} : (S.toOcc h).Sol p ↔ S.Sol p := by
  refine and_congr Iff.rfl (forall_congr' fun r => ?_)
  have heq : ∑ o ∈ univ.filter (fun o : (S.toOcc h).Occ => (S.toOcc h).rowOf o = r), p o.1 =
      ∑ o ∈ univ.filter (fun o => S.row o = r), p (S.var o) :=
    (sum_congr rfl fun o _ => congrArg p (S.var_occEquiv o).symm).trans
      (toOcc_rowsum h (fun o => p (S.var o)) r)
  show _ = (1 : ℝ) ↔ _
  constructor <;> intro h' <;> linarith

lemma toOcc_size (h : S.Covers) (r : S.R) :
    (univ.filter fun o : (S.toOcc h).Occ => (S.toOcc h).rowOf o = r).card = S.size r := by
  have := toOcc_rowsum h (fun _ => (1 : ℝ)) r
  simp only [sum_const, nsmul_eq_mul, mul_one] at this
  exact_mod_cast this

lemma card_occ (h : S.Covers) : Fintype.card (S.toOcc h).Occ = Fintype.card S.O :=
  Fintype.card_congr S.occEquiv

/-! ### The compilable class and the assembled instance -/

end RowSys

/-- A row system ready for the three-colour construction, with a matching on its variables. -/
structure Compilable where
  S : RowSys
  Mv : Matching S.V
  covers : S.Covers
  sizes : ∀ r, S.size r = 2 ∨ S.size r = 3
  two : (univ.filter fun r => S.size r = 2).card = 1
  /-- An integral solution. -/
  p0 : S.V → Bool
  p0_sol : S.Sol fun v => if p0 v then 1 else 0

namespace Compilable

variable (A : Compilable)

noncomputable abbrev T : OccSystem A.S.V A.S.R := A.S.toOcc A.covers

noncomputable abbrev G : HG A.T.VH A.T.EH := A.T.H

lemma degreeProfile : A.G.DegreeProfile := by
  have hdeg : ∀ v, A.G.deg v = 2 ↔ ∃ r c, v = .inl (r, c) ∧ A.S.size r = 2 := by
    intro v
    rcases v with ⟨r, c⟩ | ⟨o, f, c, i⟩
    · rw [OccSystem.deg_row, RowSys.toOcc_size]
      constructor
      · intro h; exact ⟨r, c, rfl, h⟩
      · rintro ⟨r', c', h, h'⟩
        simp only [Sum.inl.injEq, Prod.mk.injEq] at h
        rw [h.1]; exact h'
    · rw [OccSystem.deg_gadget]
      constructor
      · intro h; norm_num at h
      · rintro ⟨r, c', h, -⟩; cases h
  refine ⟨fun v => ?_, fun c => ?_⟩
  · rcases v with ⟨r, c⟩ | ⟨o, f, c, i⟩
    · rw [OccSystem.deg_row, RowSys.toOcc_size]; exact A.sizes r
    · right; exact OccSystem.deg_gadget _ _ _ _ _
  · rw [← A.two]
    let emb : A.S.R ↪ A.T.VH := ⟨fun r => .inl (r, c), fun r r' h => by
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h; exact h.1⟩
    have : (univ.filter fun v => A.G.part v = c ∧ A.G.deg v = 2) =
        (univ.filter fun r => A.S.size r = 2).map emb := by
      ext v
      rw [mem_filter, mem_map, hdeg]
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hc, r, c', rfl, hr⟩
        exact ⟨r, hr, by subst hc; rfl⟩
      · rintro ⟨r, hr, rfl⟩
        exact ⟨rfl, r, c, rfl, hr⟩
    rw [this, card_map]

/-- The integral starting point on `P_H`. -/
noncomputable def x0 : A.T.EH → ℝ := A.T.ext fun v => if A.p0 v then 1 else 0

lemma x0_mem : A.x0 ∈ A.G.poly := A.T.ext_mem ((RowSys.toOcc_sol A.covers).2 A.p0_sol)

lemma x0_01 (e : A.T.EH) : A.x0 e = 0 ∨ A.x0 e = 1 :=
  A.T.ext_01 (fun v => by by_cases h : A.p0 v <;> simp [h]) e

/-- The assembled instance of class (1) of `thm:core`. -/
noncomputable def compile : MatchingInstance where
  H := A.G.toH3
  M := Reindex.matching A.G.eE (A.T.lift A.Mv)
  pm := fun e => decide (A.x0 (A.G.eE.symm e) = 1)
  tripartite := HG.toH3_tripartite A.T.tripartite
  linear := HG.toH3_linear A.T.linear
  degrees := HG.toH3_degreeProfile A.degreeProfile
  pm_ok := HG.toH3_pm (A.T.isPM_of A.x0_mem A.x0_01)

/-- The decoder: representatives of the variables. -/
noncomputable def decode (x : Fin A.compile.H.ne → ℝ) : A.S.V → ℝ := A.T.rep (A.G.pull x)

theorem compile_card : A.compile.H.ne = 19 * Fintype.card A.S.O := by
  show Fintype.card A.T.EH = _
  rw [OccSystem.card_edges, RowSys.card_occ]

/-- Every solution of the row system lifts to `P_H`, and the lift decodes back to it. -/
noncomputable def lift (q : A.S.V → ℝ) : Fin A.compile.H.ne → ℝ := fun e => A.T.ext q (A.G.eE.symm e)

theorem lift_mem {q : A.S.V → ℝ} (hq : A.S.Sol q) : A.lift q ∈ A.compile.H.matchingPolytope := by
  have : A.G.pull (A.lift q) = A.T.ext q := by
    funext e; simp [HG.pull, lift]
  have h2 : A.G.pull (A.lift q) ∈ A.G.poly := by
    rw [this]; exact A.T.ext_mem ((RowSys.toOcc_sol A.covers).2 hq)
  exact HG.toH3_poly.2 h2

theorem decode_lift (q : A.S.V → ℝ) : A.decode (A.lift q) = q := by
  have : A.G.pull (A.lift q) = A.T.ext q := by
    funext e; simp [HG.pull, lift]
  unfold decode; rw [this]; rfl

/-- The gain of the compiled instance is the gain of the decoded assignments. -/
theorem Gain_compile (x z : Fin A.compile.H.ne → ℝ) :
    Gain A.compile.M x z = Gain A.Mv (A.decode x) (A.decode z) := by
  exact (Reindex.Gain_matching A.G.eE (A.T.lift A.Mv) x z).trans
    (OccSystem.Gain_lift A.T A.Mv _ _)

/-- **Soundness of the compiler.** -/
theorem compile_sound {x : Fin A.compile.H.ne → ℝ} {ρ : ℝ}
    (hx : x ∈ A.compile.H.matchingPolytope)
    (hgap : GapLE A.compile.H.matchingPolytope A.compile.M x ρ) :
    A.S.Sol (A.decode x) ∧
      ∀ q, A.S.Sol q → Gain A.Mv (A.decode x) q ≤ ρ * (19 * Fintype.card A.S.O) := by
  have hx' : A.G.pull x ∈ A.G.poly := HG.toH3_poly.1 hx
  refine ⟨(RowSys.toOcc_sol A.covers).1 (A.T.rep_sol hx'), fun q hq => ?_⟩
  have h := hgap _ (A.lift_mem hq)
  rw [gain_eq, Gain_compile, decode_lift] at h
  rw [Fintype.card_fin, compile_card] at h
  rcases Nat.eq_zero_or_pos (Fintype.card A.S.O) with h0 | h0
  · -- no occurrences: then no variables, and every gain vanishes
    have hV : IsEmpty A.S.V := ⟨fun v => by
      obtain ⟨o, -⟩ := A.covers v
      exact (Fintype.card_eq_zero_iff.1 h0).false o⟩
    rw [h0]
    simp [Gain, dot]
  · have hn : (0 : ℝ) < ((19 * Fintype.card A.S.O : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hn] at h
    push_cast at h
    exact h

end Compilable

end Lemmata.PolyhedralPPAD.Compiler
