module

public import Lemmata.PolyhedralPPAD.Complexity.DecoderCost

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Both reductions are invariant under renumbering

The compiled instances number their edges, vertices and coordinates by
`Fintype.equivFin`, a classical choice. This file shows the choice is irrelevant: for **every**
renumbering the renumbered instance is a correct reduction, with the decoder composed with the
renumbering. A builder may therefore use any explicit numbering `σ` of the structured index
types; it is the renumbering `π = σ ∘ eE⁻¹` of the instance proved sound here.

* `Hypergraph3.perm`, `MatchingInstance.perm πE πV`: edges renumbered by `πE`, vertices by `πV`;
  all structural properties transported. `FullInstance.perm π`: coordinates renumbered.
* `perm_mem`, `perm_gap` (both classes): `x ∈ P(perm)` iff `x ∘ π ∈ P`, and gaps transfer.
* **`eol_reduction_sign_perm`**, **`eol_reduction_full_sign_perm`**: soundness of every
  renumbered instance, with the same `ρ` and the decoder `decEs E (x ∘ πE)`, `decFs E (x ∘ π)`.
* **`tabDec_tableE_perm`**, **`tabDec_tableF_perm`**: the tables with indices renumbered
  (`permTable`) decode renumbered witnesses.
-/

open Finset

namespace Lemmata.PolyhedralPPAD

namespace Hypergraph3

variable (H : Hypergraph3) (πE : Fin H.ne ≃ Fin H.ne) (πV : Fin H.nv ≃ Fin H.nv)

/-- Renumber edges by `πE` and vertices by `πV`: edge `πE e` is `πV (edge e)`. -/
abbrev perm : Hypergraph3 where
  nv := H.nv
  ne := H.ne
  edge e := (H.edge (πE.symm e)).map πV.toEmbedding
  part v := H.part (πV.symm v)

variable {H πE πV}

lemma perm_mem (v : Fin H.nv) (e : Fin H.ne) :
    v ∈ (H.perm πE πV).edge e ↔ πV.symm v ∈ H.edge (πE.symm e) := by
  show v ∈ (H.edge (πE.symm e)).map πV.toEmbedding ↔ _
  rw [mem_map_equiv]

lemma card_equiv {α : Type} [DecidableEq α] (e : α ≃ α) (s t : Finset α)
    (h : ∀ b, b ∈ t ↔ e.symm b ∈ s) : t.card = s.card := by
  have : t = s.map e.toEmbedding := by ext b; rw [h, mem_map_equiv]
  rw [this, card_map]

lemma perm_deg (v : Fin H.nv) : (H.perm πE πV).deg v = H.deg (πV.symm v) := by
  unfold deg
  refine card_equiv πE _ _ fun e => ?_
  simp only [mem_filter, mem_univ, true_and]
  exact perm_mem (πE := πE) (πV := πV) v e

lemma perm_tripartite (h : H.Tripartite) : (H.perm πE πV).Tripartite := by
  intro e c
  rw [← h (πE.symm e) c]
  refine card_equiv πV _ _ fun v => ?_
  simp only [mem_filter]
  exact and_congr (perm_mem (πE := πE) (πV := πV) v e) Iff.rfl

lemma perm_linear (h : H.Linear) : (H.perm πE πV).Linear := by
  intro e e' hne
  refine le_of_eq_of_le ?_ (h (πE.symm e) (πE.symm e') fun h' => hne (πE.symm.injective h'))
  refine card_equiv πV _ _ fun v => ?_
  simp only [mem_inter]
  exact and_congr (perm_mem (πE := πE) (πV := πV) v e) (perm_mem (πE := πE) (πV := πV) v e')

lemma perm_degreeProfile (h : H.DegreeProfile) : (H.perm πE πV).DegreeProfile := by
  refine ⟨fun v => ?_, fun c => ?_⟩
  · rw [perm_deg]; exact h.1 _
  · rw [← h.2 c]
    refine card_equiv πV _ _ fun v => ?_
    simp only [mem_filter, mem_univ, true_and]
    rw [perm_deg]

lemma perm_pm {m : Fin H.ne → Bool} (h : H.IsPerfectMatching m) :
    (H.perm πE πV).IsPerfectMatching (m ∘ πE.symm) := by
  intro v
  rw [← h (πV.symm v)]
  refine card_equiv πE _ _ fun e => ?_
  simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
  exact and_congr Iff.rfl (perm_mem (πE := πE) (πV := πV) v e)

lemma cube_comp {ι : Type} (π : ι ≃ ι) (x : ι → ℝ) : x ∈ cube ι ↔ (x ∘ π) ∈ cube ι :=
  ⟨fun h i => h (π i), fun h i => by simpa using h (π.symm i)⟩

lemma sum_filter_perm (x : Fin H.ne → ℝ) (v : Fin H.nv) :
    ∑ e ∈ univ.filter (fun e => v ∈ (H.perm πE πV).edge e), x e =
      ∑ e ∈ univ.filter (fun e => πV.symm v ∈ H.edge e), x (πE e) := by
  rw [sum_filter, sum_filter, ← πE.sum_comp]
  refine sum_congr rfl fun e _ => ?_
  have := perm_mem (πE := πE) (πV := πV) v (πE e)
  rw [Equiv.symm_apply_apply] at this
  exact if_congr this rfl rfl

/-- **Membership transfers.** -/
theorem perm_mem_poly (x : Fin H.ne → ℝ) :
    x ∈ (H.perm πE πV).matchingPolytope ↔ (x ∘ πE) ∈ H.matchingPolytope := by
  unfold matchingPolytope
  simp only [Set.mem_setOf_eq]
  refine and_congr (cube_comp πE x) ⟨fun h v => ?_, fun h v => ?_⟩
  · have := h (πV v); rw [sum_filter_perm, Equiv.symm_apply_apply] at this; exact this
  · rw [sum_filter_perm]; exact h _

end Hypergraph3

namespace MatchingInstance

variable (A : MatchingInstance) (πE : Fin A.H.ne ≃ Fin A.H.ne) (πV : Fin A.H.nv ≃ Fin A.H.nv)

/-- **The renumbered matching instance.** -/
abbrev perm : MatchingInstance where
  H := A.H.perm πE πV
  M := Compiler.Reindex.matching πE A.M
  pm := A.pm ∘ πE.symm
  tripartite := Hypergraph3.perm_tripartite A.tripartite
  linear := Hypergraph3.perm_linear A.linear
  degrees := Hypergraph3.perm_degreeProfile A.degrees
  pm_ok := Hypergraph3.perm_pm A.pm_ok

variable {A πE πV}

lemma perm_gain (x z : Fin A.H.ne → ℝ) :
    gain (A.perm πE πV).M x z = gain A.M (x ∘ πE) (z ∘ πE) := by
  unfold gain ndot
  have := Compiler.Reindex.Gain_matching πE A.M x z
  unfold Gain at this
  show dot (z - x) ((Compiler.Reindex.matching πE A.M).apply x) / _ = _
  rw [this]; rfl

/-- **Gaps transfer.** -/
theorem perm_gap {x : Fin A.H.ne → ℝ} {ρ : ℝ}
    (h : GapLE (A.perm πE πV).H.matchingPolytope (A.perm πE πV).M x ρ) :
    GapLE A.H.matchingPolytope A.M (x ∘ πE) ρ := by
  intro z hz
  have hz' : z ∘ πE.symm ∈ (A.perm πE πV).H.matchingPolytope := by
    show _ ∈ (A.H.perm πE πV).matchingPolytope
    rw [Hypergraph3.perm_mem_poly]
    convert hz using 1; funext e; simp
  have := h _ hz'
  rw [perm_gain] at this
  convert this using 2; funext e; simp

/-- **Transfer**, generic form. -/
theorem perm_transfer {x : Fin A.H.ne → ℝ} {ρ : ℝ} (hx : x ∈ (A.perm πE πV).H.matchingPolytope)
    (h : GapLE (A.perm πE πV).H.matchingPolytope (A.perm πE πV).M x ρ) :
    (x ∘ πE) ∈ A.H.matchingPolytope ∧ GapLE A.H.matchingPolytope A.M (x ∘ πE) ρ :=
  ⟨(Hypergraph3.perm_mem_poly x).1 hx, perm_gap h⟩

/-- Soundness of `A` for a property of decoded points, at gap `ρ`. -/
def SoundFor (P : (Fin A.H.ne → ℝ) → Prop) (ρ : ℝ) : Prop :=
  ∀ x, x ∈ A.H.matchingPolytope → GapLE A.H.matchingPolytope A.M x ρ → P x

/-- Soundness of every renumbering of `A`, with the decoder composed with the renumbering. -/
def PermSound (P : (Fin A.H.ne → ℝ) → Prop) (ρ : ℝ) : Prop :=
  ∀ (πE : Fin A.H.ne ≃ Fin A.H.ne) (πV : Fin A.H.nv ≃ Fin A.H.nv) (x : Fin A.H.ne → ℝ),
    x ∈ (A.perm πE πV).H.matchingPolytope →
    GapLE (A.perm πE πV).H.matchingPolytope (A.perm πE πV).M x ρ → P (x ∘ πE)

theorem permSound_of {P : (Fin A.H.ne → ℝ) → Prop} {ρ : ℝ} (h : A.SoundFor P ρ) :
    A.PermSound P ρ := fun _ _ _ hx hg => by
  obtain ⟨h1, h2⟩ := perm_transfer hx hg
  exact h _ h1 h2

end MatchingInstance

namespace FullInstance

variable (A : FullInstance) (π : Fin A.n ≃ Fin A.n)

lemma mem_map_sets {S' : Finset (Fin A.n)} (h : S' ∈ A.sets.map (Finset.map π.toEmbedding)) :
    ∃ S ∈ A.sets, S' = S.map π.toEmbedding := by
  obtain ⟨S, hS, rfl⟩ := List.mem_map.1 h
  exact ⟨S, hS, rfl⟩

/-- **The renumbered full-dimensional instance.** -/
abbrev perm : FullInstance where
  n := A.n
  sets := A.sets.map (Finset.map π.toEmbedding)
  ζ := A.ζ
  M := Compiler.Reindex.matching π A.M
  x0 := A.x0 ∘ π.symm
  card_le S' hS' := by
    obtain ⟨S, hS, rfl⟩ := A.mem_map_sets π hS'
    rw [card_map]; exact A.card_le S hS
  occ_le i := by
    rw [List.filter_map, List.length_map]
    refine le_of_eq_of_le ?_ (A.occ_le (π.symm i))
    congr 1
    refine List.filter_congr fun S _ => ?_
    simp only [Function.comp_apply, mem_map_equiv]
  ζ_pos := A.ζ_pos
  strict_box i := A.strict_box (π.symm i)
  strict_rows S' hS' := by
    obtain ⟨S, hS, rfl⟩ := A.mem_map_sets π hS'
    rw [sum_map]
    simpa using A.strict_rows S hS

variable {A π}

/-- **Membership transfers.** -/
theorem perm_mem_poly (x : Fin A.n → ℝ) : x ∈ (A.perm π).polytope ↔ (x ∘ π) ∈ A.polytope := by
  unfold polytope
  simp only [Set.mem_setOf_eq]
  refine and_congr (Hypergraph3.cube_comp π x) ⟨fun h S hS => ?_, fun h S' hS' => ?_⟩
  · have := h (S.map π.toEmbedding) (List.mem_map.2 ⟨S, hS, rfl⟩)
    rw [sum_map] at this; exact this
  · obtain ⟨S, hS, rfl⟩ := A.mem_map_sets π hS'
    rw [sum_map]; exact h S hS

lemma perm_gain (x z : Fin A.n → ℝ) :
    gain (A.perm π).M x z = gain A.M (x ∘ π) (z ∘ π) := by
  unfold gain ndot
  have := Compiler.Reindex.Gain_matching π A.M x z
  unfold Gain at this
  show dot (z - x) ((Compiler.Reindex.matching π A.M).apply x) / _ = _
  rw [this]; rfl

/-- **Gaps transfer.** -/
theorem perm_gap {x : Fin A.n → ℝ} {ρ : ℝ} (h : GapLE (A.perm π).polytope (A.perm π).M x ρ) :
    GapLE A.polytope A.M (x ∘ π) ρ := by
  intro z hz
  have hz' : z ∘ π.symm ∈ (A.perm π).polytope := by
    rw [perm_mem_poly]
    convert hz using 1; funext e; simp
  have := h _ hz'
  rw [perm_gain] at this
  convert this using 2; funext e; simp

/-- **Transfer**, generic form. -/
theorem perm_transfer {x : Fin A.n → ℝ} {ρ : ℝ} (hx : x ∈ (A.perm π).polytope)
    (h : GapLE (A.perm π).polytope (A.perm π).M x ρ) :
    (x ∘ π) ∈ A.polytope ∧ GapLE A.polytope A.M (x ∘ π) ρ :=
  ⟨(perm_mem_poly x).1 hx, perm_gap h⟩

/-- Soundness of `A` for a property of decoded points, at gap `ρ`. -/
def SoundFor (P : (Fin A.n → ℝ) → Prop) (ρ : ℝ) : Prop :=
  ∀ x, x ∈ A.polytope → GapLE A.polytope A.M x ρ → P x

/-- Soundness of every renumbering of `A`. -/
def PermSound (P : (Fin A.n → ℝ) → Prop) (ρ : ℝ) : Prop :=
  ∀ (π : Fin A.n ≃ Fin A.n) (x : Fin A.n → ℝ),
    x ∈ (A.perm π).polytope → GapLE (A.perm π).polytope (A.perm π).M x ρ → P (x ∘ π)

theorem permSound_of {P : (Fin A.n → ℝ) → Prop} {ρ : ℝ} (h : A.SoundFor P ρ) :
    A.PermSound P ρ := fun _ _ hx hg => by
  obtain ⟨h1, h2⟩ := perm_transfer hx hg
  exact h _ h1 h2

end FullInstance

namespace Asm

open Complexity

/-- **Class (1), every numbering.** -/
theorem eol_reduction_sign_perm : ∃ ρ : ℝ, 0 < ρ ∧ ∀ E : EndOfLine,
    (instE E).PermSound (fun y => E.IsSolution (decEs E y)) ρ := by
  obtain ⟨ρ, hρ, h⟩ := eol_reduction_sign
  exact ⟨ρ, hρ, fun E => MatchingInstance.permSound_of (h E)⟩

/-- **Class (2), every numbering.** -/
theorem eol_reduction_full_sign_perm : ∃ ρ : ℝ, 0 < ρ ∧ ∀ E : EndOfLine,
    (instF E).PermSound (fun y => E.IsSolution (decFs E y)) ρ := by
  obtain ⟨ρ, hρ, h⟩ := eol_reduction_full_sign
  exact ⟨ρ, hρ, fun E => FullInstance.permSound_of (h E)⟩

/-! ### Renumbered tables -/

/-- Renumber a term: index `i < n` becomes `π i`. -/
def permT {n : ℕ} (π : Fin n ≃ Fin n) (t : Term) : Term :=
  (t.1, if h : t.2 < n then (π ⟨t.2, h⟩ : ℕ) else t.2)

/-- Renumber the indices of a table. -/
def permTable {n : ℕ} (π : Fin n ≃ Fin n) (T : List Row) : List Row :=
  T.map fun row => row.map fun qe => ((qe.1.1.map (permT π), qe.1.2), qe.2)

/-- The renumbered witness: entry `i` is entry `π i`. -/
def permW {n : ℕ} (π : Fin n ≃ Fin n) (xs : List QEnt) : List QEnt :=
  List.ofFn fun i : Fin n => entry xs (π i)

lemma entry_permW {n : ℕ} (π : Fin n ≃ Fin n) (xs : List QEnt) (i : Fin n) :
    entry (permW π xs) i = entry xs (π i) := by
  unfold permW
  simp only [entry, List.getElem?_ofFn, Fin.is_lt, Option.getD_some]
  simp [entry]

lemma ptOf_permW {n : ℕ} (π : Fin n ≃ Fin n) (xs : List QEnt) :
    ptOf (permW π xs) n = ptOf xs n ∘ π := by
  funext i; simp only [ptOf, Function.comp_apply, entry_permW]

/-- All indices of a table are below `n`. -/
def InRange (n : ℕ) (T : List Row) : Prop := ∀ row ∈ T, ∀ qe ∈ row, ∀ t ∈ qe.1.1, t.2 < n

lemma qeval_perm {n : ℕ} (π : Fin n ≃ Fin n) (xs : List QEnt) (q : Query) (hq : ∀ t ∈ q.1, t.2 < n) :
    qeval xs (q.1.map (permT π), q.2) = qeval (permW π xs) q := by
  unfold qeval
  congr 2
  rw [List.map_map]
  refine List.map_congr_left fun t ht => ?_
  have h := hq t ht
  obtain ⟨b, k⟩ := t
  simp only [Function.comp_apply, tval, permT, dite_eq_left, h, dite_true]
  rw [← entry_permW π xs ⟨k, h⟩]

theorem tabDec_permTable {n : ℕ} (π : Fin n ≃ Fin n) (T : List Row) (hT : InRange n T)
    (xs : List QEnt) : tabDec (permTable π T, xs) = tabDec (T, permW π xs) := by
  rw [tabDec_eq, tabDec_eq, permTable, List.map_map]
  refine List.map_congr_left fun row hrow => ?_
  simp only [Function.comp_apply, List.forall_mem_map]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  refine forall₂_congr fun qe hqe => ?_
  rw [qeval_perm π xs qe.1 (hT row hrow qe hqe)]

lemma inRange_tableE (E : EndOfLine) : InRange (instE E).H.ne (tableE E) := by
  intro row hrow qe hqe t ht
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hrow
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hqe
  obtain ⟨βa, -, rfl⟩ := List.mem_map.1 ht
  exact Fin.isLt _

lemma inRange_tableF (E : EndOfLine) : InRange (instF E).n (tableF E) := by
  intro row hrow qe hqe t ht
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hrow
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hqe
  simp only [qF, List.mem_cons, List.not_mem_nil, or_false, or_self] at ht
  rw [ht]; exact Fin.isLt _

/-- **Class (1): the renumbered table decodes the renumbered instance.** -/
theorem tabDec_tableE_perm (E : EndOfLine) (πE : Fin (instE E).H.ne ≃ Fin (instE E).H.ne)
    (xs : List QEnt) :
    tabDec (permTable πE (tableE E), xs) = List.ofFn (decEs E (ptOf xs (instE E).H.ne ∘ πE)) := by
  rw [tabDec_permTable πE _ (inRange_tableE E), tabDec_tableE, ptOf_permW]

/-- **Class (2): the renumbered table decodes the renumbered instance.** -/
theorem tabDec_tableF_perm (E : EndOfLine) (π : Fin (instF E).n ≃ Fin (instF E).n)
    (xs : List QEnt) :
    tabDec (permTable π (tableF E), xs) = List.ofFn (decFs E (ptOf xs (instF E).n ∘ π)) := by
  rw [tabDec_permTable π _ (inRange_tableF E), tabDec_tableF, ptOf_permW]

end Asm

end Lemmata.PolyhedralPPAD
