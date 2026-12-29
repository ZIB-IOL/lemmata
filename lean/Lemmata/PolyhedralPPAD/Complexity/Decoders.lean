module

public import Lemmata.PolyhedralPPAD.Complexity.SignTable
public import Lemmata.PolyhedralPPAD.Size.Summary

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The two decoders as table decoders on rational witnesses

Level III, decoding in the bit-stack cost model.

* `ixB`, `ixF`: the coordinate that the decoder of the compiled instance reads for a variable
  (`decode_ix`, `decodeF_ix`, both `rfl`).
* `tableE E`, `tableF E`: the sign tables of the two reductions; row `j` (register bit `j`) has
  one query per `w ∈ F`:
  - class (1): `∑_{β,a} χ(a,w) · x[idx(β, site, a)]` (`64L·|F|` terms, signs `χ = ±1`);
  - class (2): `x[idx] + x[idx] − 1`;
  with expected sign `χ(1, w) = 1`.
* **`tabDec_tableE`**, **`tabDec_tableF`**: on any rational witness `xs` of the right length,
  `tabDec (table, xs)` is exactly `decEs`/`decFs` of the real point `x i = qval xs[i]`.

The tables are mathematical objects here: their entries use the coordinate numberings
`Fintype.equivFin` of the compiled instances, chosen classically. The uniform reductions use explicit numberings instead.
-/

namespace Lemmata.PolyhedralPPAD.Compiler

namespace OccSystem

variable {V R : Type} [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq R] (S : OccSystem V R)

/-- The representative edge of a variable. -/
def repIx (v : V) : S.EH := .inl (⟨v, 0⟩, 0)

theorem rep_ix (x : S.EH → ℝ) (v : V) : S.rep x v = x (S.repIx v) := rfl

end OccSystem

namespace QuadInput

variable (I : QuadInput)

/-- The coordinate read for a variable (class (2)), typed at `I.full ζ`. -/
noncomputable def ixZ (ζ : ℚ) (hζ : 0 < ζ ∧ ζ ≤ 1) (v : I.S.V) : Fin (I.full ζ hζ).n :=
  I.HP.eE (I.TP.repIx (Ports.orig v))

theorem decodeZ_ix {ζ : ℚ} {hζ : 0 < ζ ∧ ζ ≤ 1} (x : Fin (I.full ζ hζ).n → ℝ) (v : I.S.V) :
    I.decodeZ x v = x (I.ixZ ζ hζ v) := rfl

/-- The coordinate of `P_H` read for a variable (class (1)). -/
noncomputable def ixB (v : I.S.V) : Fin I.build.H.ne :=
  I.toCompilerInput.toCompilable.G.eE (I.toCompilerInput.toCompilable.T.repIx (Sum.inl (Ports.orig v)))

theorem decode_ix (x : Fin I.build.H.ne → ℝ) (v : I.S.V) : I.decode x v = x (I.ixB v) := rfl

/-- The coordinate read for a variable (class (2)). -/
noncomputable def ixF (v : I.S.V) : Fin I.HP.toH3.ne := I.HP.eE (I.TP.repIx (Ports.orig v))

theorem decodeF_ix (x : Fin I.HP.toH3.ne → ℝ) (v : I.S.V) : I.decodeF x v = x (I.ixF v) := rfl

end QuadInput

end Lemmata.PolyhedralPPAD.Compiler

namespace Lemmata.PolyhedralPPAD.Asm

open Lookup Coding LG Compiler Complexity

variable (E : EndOfLine)

/-- The lookup variable `y` of lookup `false` as a variable of the row system. -/
noncomputable def lkVar (y : (encE E).LkV) : (QE E).S.V :=
  Sum.inl (lk (encE E) (progA (encE E).m).nF false y)

/-- Class (1): the coordinate of the lookup variable `y`. -/
noncomputable def idxE (y : (encE E).LkV) : Fin (instE E).H.ne := (QE E).ixB (lkVar E y)

/-- Class (2): the coordinate of the lookup variable `y`. -/
noncomputable def idxF (y : (encE E).LkV) : Fin (instF E).n :=
  (QE E).ixZ (zetaE E) (zetaE_ok E) (lkVar E y)

/-- The tensor coordinate `(β, site, a)` of lookup `false`. -/
noncomputable def yT (β : Branch (graph E)) (s : Sites (encE E).F (encE E).κ) (a : (encE E).F) :
    (encE E).LkV := Enc.vT (𝔈 := encE E) β s a

/-- The output coordinate `cb i` of lookup `false`. -/
noncomputable def yO (i : Fin (encE E).m) : (encE E).LkV := Enc.vO (𝔈 := encE E) (Sum.inl (0, i)) true

set_option maxHeartbeats 100000 in
/-- The class (1) decoder reads the output array through `idxE`. -/
theorem decEs_eq (x : Fin (instE E).H.ne → ℝ) (j : Fin E.n) :
    decEs E x j = (encE E).bitDec (fun i => ∑ β, ∑ a, x (idxE E (yT E β ((encE E).eK i).1 a)) *
      (encE E).χ a ((encE E).eK i).2) (reg E j) := rfl

set_option maxHeartbeats 100000 in
/-- The class (2) decoder reads the output array through `idxF`. -/
theorem decFs_eq (x : Fin (instF E).n → ℝ) (j : Fin E.n) :
    decFs E x j = (encE E).bitDec (fun i => 2 * x (idxF E (yO E i)) - 1) (reg E j) := rfl

/-! ### The tables -/

/-- The expected sign `χ(1, w) = 1`. -/
noncomputable def expS (w : (encE E).V) : Bool := decide ((encE E).χ 1 w = 1)

/-- Class (1): the query of `(site s, w)`: `∑_{β,a} χ(a,w) · x[idxE (β, s, a)]`. -/
noncomputable def qE (s : Sites (encE E).F (encE E).κ) (w : (encE E).V) : Query :=
  ((Finset.univ : Finset (Branch (graph E) × (encE E).F)).toList.map
    (fun βa => (decide ((encE E).χ βa.2 w = 1), (idxE E (yT E βa.1 s βa.2) : ℕ))), false)

/-- Class (2): the query of output `i`: `x[idxF] + x[idxF] − 1`. -/
noncomputable def qF (i : Fin (encE E).m) : Query :=
  ([(true, (idxF E (yO E i) : ℕ)), (true, (idxF E (yO E i) : ℕ))], true)

/-- Class (1): the row of register bit `j`. -/
noncomputable def rowE (j : Fin E.n) : Row :=
  (Finset.univ : Finset (encE E).V).toList.map
    (fun w => (qE E ((encE E).site (reg E j)) w, expS E w))

/-- Class (2): the row of register bit `j`. -/
noncomputable def rowF (j : Fin E.n) : Row :=
  (Finset.univ : Finset (encE E).V).toList.map
    (fun w => (qF E ((encE E).eK.symm ((encE E).site (reg E j), w)), expS E w))

/-- **The sign table of class (1).** -/
noncomputable def tableE : List Row := (List.finRange E.n).map (rowE E)

/-- **The sign table of class (2).** -/
noncomputable def tableF : List Row := (List.finRange E.n).map (rowF E)

/-- The real point of a rational witness. -/
def ptOf (xs : List QEnt) (n : ℕ) : Fin n → ℝ := fun i => (qval (entry xs i) : ℝ)

lemma chi_sign (a : (encE E).F) (w : (encE E).V) :
    (Rat.cast (if decide ((encE E).χ a w = 1) = true then (1 : ℚ) else -1) : ℝ) = (encE E).χ a w := by
  rcases (encE E).sign a w with h | h
  · simp [h]
  · simp [h]; norm_num

/-- A bit of a table decision against `bitDec`. -/
lemma row_bit (xs : List QEnt) (c : Fin (encE E).m → ℝ) (b : Bits (graph E))
    (q : (encE E).V → Query) (hq : ∀ w, ((qeval xs (q w) : ℚ) : ℝ) = c ((encE E).eK.symm ((encE E).site b, w))) :
    decide (∀ qe ∈ (Finset.univ : Finset (encE E).V).toList.map (fun w => (q w, expS E w)),
      (0 < qeval xs qe.1 ↔ qe.2 = true)) = (encE E).bitDec c b := by
  unfold Enc.bitDec
  rw [decide_eq_decide]
  simp only [List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, true_implies, expS,
    decide_eq_true_eq]
  refine forall_congr' fun w => ?_
  rw [← hq w, Rat.cast_pos]

/-- **Class (1): the table decoder is the sign decoder.** -/
theorem tabDec_tableE (xs : List QEnt) :
    tabDec (tableE E, xs) = List.ofFn (decEs E (ptOf xs (instE E).H.ne)) := by
  rw [tabDec_eq, List.ofFn_eq_map, tableE, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  rw [Function.comp_apply, decEs_eq]
  refine row_bit E xs _ _ _ fun w => ?_
  simp only [Equiv.apply_symm_apply, qE, qeval, Bool.false_eq_true, ite_false, sub_zero,
    List.map_map]
  rw [Finset.sum_map_toList, Rat.cast_sum, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun a _ => ?_
  simp only [Function.comp_apply, tval, Rat.cast_mul, ptOf]
  rw [chi_sign]; ring

/-- **Class (2): the table decoder is the sign decoder.** -/
theorem tabDec_tableF (xs : List QEnt) :
    tabDec (tableF E, xs) = List.ofFn (decFs E (ptOf xs (instF E).n)) := by
  rw [tabDec_eq, List.ofFn_eq_map, tableF, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  rw [Function.comp_apply, decFs_eq]
  refine row_bit E xs _ _ _ fun w => ?_
  simp only [qF, qeval, tval, ite_true, one_mul, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, ptOf]
  push_cast; ring

end Lemmata.PolyhedralPPAD.Asm
