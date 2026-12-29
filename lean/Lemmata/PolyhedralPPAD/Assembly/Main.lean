module

public import Lemmata.PolyhedralPPAD.Assembly.Sound
public import Lemmata.PolyhedralPPAD.Lookup.Inst
public import Lemmata.PolyhedralPPAD.Graph.Transcript

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The End-of-Line reduction (class (1) of `thm:core`)

Manuscript: `thm:core`, part 1 (hardness for the fractional perfect matching polytope of a
linear three-partite three-uniform hypergraph), together with "Every answer can be decoded to
a solution of the End-of-Line instance".

For an `EndOfLine` instance `E` the construction is fully explicit.

* `graph E`, `recip E`, `vs E`: the local graph of the transcript (`lem:graph`).
* `encE E = stdEncN (graph E) (numE E)`: the tensor Reed–Solomon ⊗ Walsh encoding over the
  explicit `F_{2^t}`, with the explicit bit numbering `numE`.
* `QE E = quad (encE E) (progA m) (recip E)`: the row system of the two lookups and the pin,
  with the integer matrix of the directions (`eq:gainlift`).
* `instE E = (QE E).build`: the class (1) matching instance, with a supplied integral perfect
  matching.
* `decE E x`: the label decoded from the first lookup of the representatives of `x`, read as
  the register of the transcript.

`eol_reduction` is the statement `∃ ρ > 0, ∀ E, ∀ x ∈ P_H, gap_{P_H}(x; M) ≤ ρ →
E.IsSolution (decE E x)`. The threshold is `rho = eps0 / (2 C3)`. It is fixed before `E`, and
it depends only on the absolute constants of `lem:logical` and on the size weight of the field
program.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Asm

open Lookup Coding LG Compiler
open _root_.Lemmata.PolyhedralPPAD.Field

variable (E : EndOfLine)

/-- The explicit numbering of the label bits `Fin (L−1) ⊕ (Fin n ⊕ (Fin cc_S ⊕ Fin cc_P))` of
the transcript graph, block by block (`finSumFinEquiv`). -/
def bitsEquiv : Bits (graph E) ≃ Fin ((graph E).L - 1 + (E.n + (cc E.S + cc E.P))) :=
  (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

lemma card_bitsE : Fintype.card (Bits (graph E)) = (graph E).L - 1 + (E.n + (cc E.S + cc E.P)) := by
  rw [Fintype.card_congr (bitsEquiv E), Fintype.card_fin]

/-- The numbering as an embedding into `Fin |Bits|`. -/
def numE : Bits (graph E) ↪ Fin (Fintype.card (Bits (graph E))) :=
  ((bitsEquiv E).trans (finCongr (card_bitsE E).symm)).toEmbedding

/-- The numbering in closed form: stage bit `j ↦ j`; register bit `i ↦ (L−1) + i`; cell `c` of
`S ↦ (L−1) + n + c`; cell `c` of `P ↦ (L−1) + n + cc_S + c`. -/
theorem numE_val (b : Bits (graph E)) : (numE E b).val = match b with
    | Sum.inl j => j.val
    | Sum.inr (Sum.inl i) => (graph E).L - 1 + i.val
    | Sum.inr (Sum.inr (Sum.inl c)) => (graph E).L - 1 + (E.n + c.val)
    | Sum.inr (Sum.inr (Sum.inr c)) => (graph E).L - 1 + (E.n + (cc E.S + c.val)) := by
  rcases b with j | i | c | c <;> rfl

/-- **The encoding of the transcript graph**: `stdEnc` with the explicit bit numbering `numE`. -/
noncomputable def encE : Enc (graph E) := stdEncN (graph E) (numE E)

/-- The assembled row system with its integer matrix. -/
noncomputable def QE : QuadInput := quad (encE E) (progA (encE E).m) (recip E)

/-- **The class (1) instance** of `E`. -/
noncomputable abbrev instE : MatchingInstance := (QE E).build

/-- **The decoder.** -/
noncomputable def decE (x : Fin (instE E).H.ne → ℝ) : Fin E.n → Bool :=
  match Field.dec ((encE E).toCode (recip E)) (Ob ((QE E).decode x ∘ Sum.inl) false) with
  | some v => decode E v.1
  | none => fun _ => false

/-- **End-of-Line reduces to the normalized gap on matching polytopes** (`thm:core`, part 1,
soundness and decoding). There is one absolute `ρ > 0` such that, for every End-of-Line
instance `E`, every point of the matching polytope of `instE E` with normalized gap at most
`ρ` decodes to a solution of `E`. -/
theorem eol_reduction : ∃ ρ : ℝ, 0 < ρ ∧ ∀ (E : EndOfLine) (x : Fin (instE E).H.ne → ℝ),
    x ∈ (instE E).H.matchingPolytope → GapLE (instE E).H.matchingPolytope (instE E).M x ρ →
    E.IsSolution (decE E x) := by
  refine ⟨rho, rho_pos, fun E x hx hgap => ?_⟩
  obtain ⟨hs, hg⟩ := (QE E).sound hx hgap
  obtain ⟨v, hv, hend⟩ := quad_sound (encE E) (recip E) hs hg
  unfold decE
  split
  · rename_i w hw
    have : w = v := Option.some.inj (hw.symm.trans hv)
    subst this
    exact lem_graph E w hend
  · rename_i hw
    exact absurd (hw.symm.trans hv) (by simp)

/-- The class (1) structure of the instance: a linear three-partite hypergraph with the degree
profile of `thm:core`, and a supplied integral perfect matching. -/
theorem instE_class1 :
    (instE E).H.Tripartite ∧ (instE E).H.Linear ∧ (instE E).H.DegreeProfile ∧
      (instE E).H.IsPerfectMatching (instE E).pm :=
  ⟨(instE E).tripartite, (instE E).linear, (instE E).degrees, (instE E).pm_ok⟩

/-- The size: `n ≤ C3 · K · m`, with the absolute `C3` and `K` the replication factor. -/
theorem instE_card :
    ((instE E).H.ne : ℝ) ≤ C3 * (Kc (encE E) (progA (encE E).m) (recip E) * (encE E).m) := by
  have h := card_le (encE E) (progA (encE E).m) (recip E)
  rw [bnd_eq (encE E).m_pos] at h
  exact h

end Lemmata.PolyhedralPPAD.Asm
