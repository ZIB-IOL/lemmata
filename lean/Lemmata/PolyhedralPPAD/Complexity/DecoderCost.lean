module

public import Lemmata.PolyhedralPPAD.Complexity.Decoders

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Cost of the two decoders on the bit-stack machine

Level III, decoding. Combining

* `polyTabDec`: `tabDec` is computed by a finite bit-stack program in time polynomial in the
  encoded length of (table, witness) (Mathlib's `TM2ComputableInPolyTime` via `certificate`);
* `tabDec_tableE`, `tabDec_tableF`: on the tables of the reductions it is the sign decoder;
* `tableE_size`, `tableF_size`: the encoded tables have length `≤ C · sz(E)^d`;
* `eol_reduction_sign`, `eol_reduction_full_sign`: the sign decoders are sound,

gives **`decode_matching_cost`**, **`decode_full_cost`**: one fixed program that, from the
table of `E` and any rational witness of gap at most `ρ`, outputs a solution of `E`, in time
polynomial in `|table| + |witness|`, with `|table|` polynomial in `sz(E)`.

`TableObligation` expresses the extra hypothesis needed to use an arbitrary table here.
The uniform construction in `PDBinCore.lean` uses explicit coordinate numberings.
-/

namespace Lemmata.PolyhedralPPAD.Asm

open Lookup Coding LG Compiler Complexity Superstring.BitCode Size

lemma card_V_le_m {Γ : LocalGraph} (𝔈 : Enc Γ) : Fintype.card 𝔈.V ≤ 𝔈.m := by
  show _ ≤ Fintype.card (Sites 𝔈.F 𝔈.κ × 𝔈.V)
  rw [Fintype.card_prod]
  have : Nonempty (Sites 𝔈.F 𝔈.κ) := instNonemptySites _ _
  exact Nat.le_mul_of_pos_left _ Fintype.card_pos

lemma bitSize_term {n : ℕ} (b : Bool) (k : Fin n) : bitSize ((b, (k : ℕ)) : Term) ≤ n + 1 := by
  simp only [bitSize_prod, bitSize_nat]
  have : bitSize b = 1 := rfl
  omega

lemma bitSize_toList_map {α β : Type} [Fintype α] [Coded β] (f : α → β) (M : ℕ)
    (h : ∀ a, bitSize (f a) ≤ M) :
    bitSize ((Finset.univ : Finset α).toList.map f) ≤ 1 + Fintype.card α * (M + 1) := by
  have := bitSize_map_le (Finset.univ : Finset α).toList f M (fun a _ => h a)
  rwa [Finset.length_toList, Finset.card_univ] at this

lemma bitSize_finRange_map {β : Type} [Coded β] (n : ℕ) (f : Fin n → β) (M : ℕ)
    (h : ∀ a, bitSize (f a) ≤ M) : bitSize ((List.finRange n).map f) ≤ 1 + n * (M + 1) := by
  have := bitSize_map_le (List.finRange n) f M (fun a _ => h a)
  rwa [List.length_finRange] at this

variable (E : EndOfLine)

/-- The explicit size bound of `tableE`. -/
def bndE (n L F V ne : ℕ) : ℕ := 1 + n * ((1 + V * ((1 + (64 * L * F) * (ne + 2) + 1) + 2)) + 1)

theorem tableE_size_le : bitSize (tableE E) ≤ bndE E.n (graph E).L (Fintype.card (encE E).F)
    (Fintype.card (encE E).V) (instE E).H.ne := by
  unfold tableE rowE bndE
  refine bitSize_finRange_map _ _ _ fun j => ?_
  refine bitSize_toList_map _ _ fun w => ?_
  simp only [bitSize_prod]
  have hb : ∀ b : Bool, bitSize b = 1 := fun _ => rfl
  have hq : bitSize (qE E ((encE E).site (reg E j)) w) ≤ 1 + (64 * (graph E).L *
      Fintype.card (encE E).F) * ((instE E).H.ne + 2) + 1 := by
    unfold qE
    simp only [bitSize_prod, hb]
    have := bitSize_toList_map (α := Branch (graph E) × (encE E).F)
      (fun βa => (decide ((encE E).χ βa.2 w = 1), (idxE E (yT E βa.1 ((encE E).site (reg E j)) βa.2) : ℕ)))
      ((instE E).H.ne + 1) (fun βa => bitSize_term _ _)
    rw [Fintype.card_prod, card_branch] at this
    linarith
  rw [hb]
  omega

/-- The explicit size bound of `tableF`. -/
def bndF (n V nF : ℕ) : ℕ := 1 + n * ((1 + V * ((1 + 2 * (nF + 2) + 1) + 2)) + 1)

theorem tableF_size_le : bitSize (tableF E) ≤ bndF E.n (Fintype.card (encE E).V) (instF E).n := by
  unfold tableF rowF bndF
  refine bitSize_finRange_map _ _ _ fun j => ?_
  refine bitSize_toList_map _ _ fun w => ?_
  simp only [bitSize_prod]
  have hb : ∀ b : Bool, bitSize b = 1 := fun _ => rfl
  have ht := bitSize_term true (idxF E (yO E ((encE E).eK.symm ((encE E).site (reg E j), w))))
  unfold qF
  simp only [bitSize_prod, bitSize_cons, bitSize_nil, hb] at ht ⊢
  omega

lemma poly_n : PolyN fun E => E.n := PolyN.mono PolyN.sz fun E => by unfold Size.sz; omega

lemma poly_cardF : PolyN fun E => Fintype.card (encE E).F :=
  PolyN.mono poly_m fun _ => card_F_le_m _

lemma poly_cardV : PolyN fun E => Fintype.card (encE E).V :=
  PolyN.mono poly_m fun _ => card_V_le_m _

/-- **The encoded table of class (1) has polynomial length.** -/
theorem tableE_size : PolyN fun E => bitSize (tableE E) := by
  refine PolyN.mono ?_ tableE_size_le
  unfold bndE
  have h1 := poly_n; have h2 := poly_L; have h3 := poly_cardF; have h4 := poly_cardV
  have h5 := poly_nE
  polyN

/-- **The encoded table of class (2) has polynomial length.** -/
theorem tableF_size : PolyN fun E => bitSize (tableF E) := by
  refine PolyN.mono ?_ tableF_size_le
  unfold bndF
  have h1 := poly_n; have h4 := poly_cardV; have h5 := poly_nF
  polyN

/-! ### The decoders with their cost -/

/-- **Class (1): decoding cost.** A fixed polynomial-time bit-stack program `tabDec`, run on
the table of `E` and a rational witness of gap at most `ρ`, outputs a solution of `E`; the
table has polynomial length. -/
theorem decode_matching_cost : Poly tabDec ∧ PolyN (fun E => bitSize (tableE E)) ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (E : EndOfLine) (xs : List QEnt),
      ptOf xs (instE E).H.ne ∈ (instE E).H.matchingPolytope →
      GapLE (instE E).H.matchingPolytope (instE E).M (ptOf xs (instE E).H.ne) ρ →
      ∃ s : Fin E.n → Bool, tabDec (tableE E, xs) = List.ofFn s ∧ E.IsSolution s := by
  obtain ⟨ρ, hρ, h⟩ := eol_reduction_sign
  exact ⟨Superstring.BitCode.Poly.polyTabDec, tableE_size, ρ, hρ, fun E xs hx hg =>
    ⟨_, tabDec_tableE E xs, h E _ hx hg⟩⟩

/-- **Class (2): decoding cost.** -/
theorem decode_full_cost : Poly tabDec ∧ PolyN (fun E => bitSize (tableF E)) ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (E : EndOfLine) (xs : List QEnt),
      ptOf xs (instF E).n ∈ (instF E).polytope →
      GapLE (instF E).polytope (instF E).M (ptOf xs (instF E).n) ρ →
      ∃ s : Fin E.n → Bool, tabDec (tableF E, xs) = List.ofFn s ∧ E.IsSolution s := by
  obtain ⟨ρ, hρ, h⟩ := eol_reduction_full_sign
  exact ⟨Superstring.BitCode.Poly.polyTabDec, tableF_size, ρ, hρ, fun E xs hx hg =>
    ⟨_, tabDec_tableF E xs, h E _ hx hg⟩⟩

/-! ### The remaining interface -/

/-- **The table obligation**: a polynomial-time bit-stack program maps the encoding of `E` to
its table. Not proved for `tableE`, `tableF` (see the module docstring). -/
def TableObligation (tab : EndOfLine → List Row) : Prop :=
  ∃ f : List Bool → List Row, Poly f ∧ ∀ E : EndOfLine, f E.encode = tab E

/-- **The obligation suffices**: given it, decoding is one polynomial-time program on input
`(E.encode, witness)`. -/
theorem decode_of_table {tab : EndOfLine → List Row} (h : TableObligation tab) :
    ∃ D : List Bool × List QEnt → List Bool, Poly D ∧
      ∀ (E : EndOfLine) (xs : List QEnt), D (E.encode, xs) = tabDec (tab E, xs) := by
  obtain ⟨f, hf, hfE⟩ := h
  refine ⟨fun p => tabDec (f p.1, p.2), ?_, fun E xs => by simp only [hfE]⟩
  exact Superstring.BitCode.Poly.polyTabDec.comp ((hf.comp Superstring.BitCode.Poly.fst).pair
    Superstring.BitCode.Poly.snd)

end Lemmata.PolyhedralPPAD.Asm
