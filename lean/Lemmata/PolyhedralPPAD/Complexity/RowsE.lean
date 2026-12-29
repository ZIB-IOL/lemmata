module

public import Lemmata.PolyhedralPPAD.Complexity.LenE
public import Lemmata.PolyhedralPPAD.Size.Main

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The index types of the row system

The row system `(eqsT (encE E) nF).toSys.sys` has variables
`V = XV ⊕ Aux`, rows `R = Σ e, Option (Fin |lhs e| × Bool)` and occurrences
`O = Σ r, Fin |rowList r|`. All three are enumerated uniformly from `E.encode`, for any number
`nF` of free slots computed by a `Poly` program.

The occurrence count of a row needs only `len e` and whether `rhs e` is present (`rhsC_rk`):
the final row has one or two variables, a sum row two or three, a complement row two
(`rowLen_rk`).
-/

namespace Lemmata.PolyhedralPPAD.RowsE

open Finset Lookup Coding LG Asm Ranked EnumLk Complexity ParseEOL Params GraphData AllowE Enum
open EnumLkE LenE Superstring.BitCode Superstring.BitCode.Poly

/-! ### A fibre `Fin (n i a)` -/

/-- The listing of `Fin (g p)`. -/
def finL (g : List Bool × List ℕ → ℕ) (p : List Bool × List ℕ) : List (List ℕ) :=
  (List.range (g p)).map fun k => [k]

/-- **A fibre `Fin (n i a)`**, with the size computed by a `Poly` program on codes. -/
noncomputable def finF {ι : Type} {enc : ι → List Bool} {A : ι → Type} [∀ i, Ranked (A i)]
    (n : (i : ι) → A i → ℕ) (g : List Bool × List ℕ → ℕ) (hg : Poly g)
    (hn : ∀ i a, g (enc i, rk a) = n i a) :
    UEnumF enc A (fun i a => Fin (n i a)) :=
  ofListF (finL g) (mapFn (Poly.cons.comp (snd.pair (const []))) (Poly.comp (g := List.range)
    Poly.range hg))
    (fun i a c => by
      unfold finL
      rw [hn]
      constructor
      · rintro h
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
        exact ⟨⟨k, List.mem_range.1 hk⟩, rfl⟩
      · rintro ⟨k, rfl⟩
        exact List.mem_map.2 ⟨k.val, List.mem_range.2 k.isLt, rfl⟩)

/-- **A fibre `Option (Fin (n i a) × Bool)`.** -/
noncomputable def optFinBF {ι : Type} {enc : ι → List Bool} {A : ι → Type} [∀ i, Ranked (A i)]
    (n : (i : ι) → A i → ℕ) (g : List Bool × List ℕ → ℕ) (hg : Poly g)
    (hn : ∀ i a, g (enc i, rk a) = n i a) :
    UEnumF enc A (fun i a => Option (Fin (n i a) × Bool)) :=
  ofListF (fun p => [0] :: (finBL g p).map (fun c => 1 :: c)) (by
    have h := (finBF (enc := enc) n g hg hn).poly
    have h' : Poly (finBL g) := by
      unfold finBL
      have hk : Poly (fun c : (List Bool × List ℕ) × ℕ => [Enum.pc [c.2] [0], Enum.pc [c.2] [1]]) :=
        Poly.cons.comp ((poly_pc.comp ((Poly.cons.comp (snd.pair (const []))).pair
          (const [0]))).pair (Poly.cons.comp ((poly_pc.comp ((Poly.cons.comp (snd.pair
            (const []))).pair (const [1]))).pair (const []))))
      exact Poly.comp (g := List.flatten) Poly.flatten
        (mapFn hk (Poly.comp (g := List.range) Poly.range hg))
    exact Poly.cons.comp ((const [0]).pair
      (mapFn (Poly.cons.comp ((const 1).pair snd)) h')))
    (fun i a c => by
      have hm := (finBF (enc := enc) n g hg hn).mem i a
      simp only [List.mem_cons, List.mem_map]
      constructor
      · rintro (rfl | ⟨d, hd, rfl⟩)
        · exact ⟨none, rfl⟩
        · have hd' : d ∈ (finBF (enc := enc) n g hg hn).f (enc i, rk a) :=
            (mem_dedupL _ _ _).2 hd
          obtain ⟨b, rfl⟩ := (hm d).1 hd'
          exact ⟨some b, rfl⟩
      · rintro ⟨_ | b, rfl⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨rk b, (mem_dedupL _ _ _).1 ((hm _).2 ⟨b, rfl⟩), rfl⟩)

/-! ### Variables -/

/-- The rank code of `LkV`, as a named instance: synthesis of the family
`fun E => Ranked (XV (encE E) _)` otherwise fails. It is the structural instance. -/
noncomputable instance instRkLkV (E : EndOfLine) : Ranked (encE E).LkV := inferInstance

variable (nF : EndOfLine → ℕ) (gF : List Bool → ℕ) (hgF : Poly gF)
  (hnF : ∀ E, gF E.encode = nF E)

/-- The free-slot count `Fin (nF E)`. -/
def enumNF : UEnum EndOfLine.encode (fun E => Fin (nF E)) := fin nF gF hgF hnF

/-- `Fin m`. -/
noncomputable def enumM : UEnum EndOfLine.encode (fun E => Fin (encE E).m) :=
  fin (fun E => (encE E).m) mOf poly_mOf mOf_encode

/-- **The primary variables `XV`, uniformly.** -/
noncomputable def enumXV : UEnum EndOfLine.encode (fun E => XV (encE E) (nF E)) :=
  Enum.sum (Enum.sum enumM (Enum.sum enumM unit)) <|
    Enum.sum (prod (enumNF nF gF hgF hnF) enumM) <| Enum.sum enumLkV <| Enum.sum enumLkV unit

/-- **The variables `V = XV ⊕ Aux` of the row system, uniformly.** -/
noncomputable def enumV : UEnum EndOfLine.encode (fun E => (eqsT (encE E) (nF E)).toSys.V) :=
  Enum.sum (enumXV nF gF hgF hnF) (enumAux nF)

/-- **The rows `R` of the row system, uniformly.** -/
noncomputable def enumR : UEnum EndOfLine.encode (fun E => (eqsT (encE E) (nF E)).toSys.R) :=
  Enum.sigma (enumEqT nF) (optFinBF (fun E e => (eqsT (encE E) (nF E)).toSys.len e) lenT
    poly_lenT (fun E e => lenT_rk E nF e))

/-! ### Occurrences -/

/-- Whether the equation with a given code has a right-hand variable. -/
def rhsC (c : List ℕ) : Bool :=
  AllowE.entry c 0 = 0 && decide (1 ≤ tag8 (c.drop 2)) && decide (tag8 (c.drop 2) ≤ 5)

variable (E : EndOfLine)

lemma rhs_lk (e : (encE E).LkE) :
    (decide (1 ≤ tag8 (rk e)) && decide (tag8 (rk e) ≤ 5)) = ((encE E).rhs e).isSome := by
  rcases e with ⟨⟩ | ⟨β, i⟩ | ⟨β, ℓ, t, a⟩ | x | ⟨β, π, k, b⟩ | x | ⟨⟩ | ⟨o, c⟩
  · rw [show rk (Sum.inl () : (encE E).LkE) = List.replicate 0 1 ++ 0 :: [] from rfl,
      (tag8_lt 0 (by omega) []).1]; rfl
  · rw [show rk (Sum.inr (Sum.inl (β, i)) : (encE E).LkE) =
      List.replicate 1 1 ++ 0 :: rk (β, i) from rfl, (tag8_lt 1 (by omega) _).1]; rfl
  · rw [show rk (Sum.inr (Sum.inr (Sum.inl (β, ℓ, t, a))) : (encE E).LkE) =
      List.replicate 2 1 ++ 0 :: rk (β, ℓ, t, a) from rfl, (tag8_lt 2 (by omega) _).1]; rfl
  · rw [show rk (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))) : (encE E).LkE) =
      List.replicate 3 1 ++ 0 :: rk x from rfl, (tag8_lt 3 (by omega) _).1]; rfl
  · rw [show rk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨β, π, k, b⟩)))) : (encE E).LkE) =
      List.replicate 4 1 ++ 0 :: rk (⟨β, π, k, b⟩ : Σ β : Branch (graph E),
        Fin ((graph E).preds β.1).length × Fin 3 × Bool) from rfl, (tag8_lt 4 (by omega) _).1]; rfl
  · rw [show rk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))) : (encE E).LkE) =
      List.replicate 5 1 ++ 0 :: rk x from rfl, (tag8_lt 5 (by omega) _).1]; rfl
  · rw [show rk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))) :
      (encE E).LkE) = List.replicate 6 1 ++ 0 :: [] from rfl, (tag8_lt 6 (by omega) _).1]; rfl
  · rw [show rk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (o, c))))))) :
      (encE E).LkE) = List.replicate 7 1 ++ rk (o, c) from rfl, (tag8_seven _).1]; rfl

theorem rhsC_rk (e : (eqsT (encE E) (nF E)).E) :
    rhsC (rk e) = ((eqsT (encE E) (nF E)).toSys.rhs e).isSome := by
  rcases e with (e | e) | ⟨⟩
  · obtain ⟨x, rfl⟩ : ∃ x : (encE E).LkE, (show (encE E).eqs.E from x) = e := ⟨e, rfl⟩
    show rhsC (0 :: 0 :: rk x) = (((encE E).rhs x).map (lk (encE E) (nF E) false)).isSome
    rw [Option.isSome_map, ← rhs_lk E x]
    simp [rhsC, AllowE.entry, Bool.and_assoc]
  · obtain ⟨x, rfl⟩ : ∃ x : (encE E).LkE, (show (encE E).eqs.E from x) = e := ⟨e, rfl⟩
    show rhsC (0 :: 1 :: rk x) = (((encE E).rhs x).map (lk (encE E) (nF E) true)).isSome
    rw [Option.isSome_map, ← rhs_lk E x]
    simp [rhsC, AllowE.entry, Bool.and_assoc]
  · show rhsC [1] = false
    simp [rhsC, AllowE.entry]

/-- The number of variables of the row with a given code. -/
def rowLen (c : List ℕ) : ℕ :=
  if AllowE.entry (psnd c) 0 = 0 then (if rhsC (pfst c) then 2 else 1)
  else if AllowE.entry (psnd c) 4 = 0 ∨ AllowE.entry (psnd c) 2 = 0 then 2 else 3

/-- **`rowLen` is the number of variables of a row.** -/
theorem rowLen_rk (r : (eqsT (encE E) (nF E)).toSys.R) :
    rowLen (rk r) = ((eqsT (encE E) (nF E)).toSys.rowList r).length := by
  obtain ⟨e, _ | ⟨k, b⟩⟩ := r
  · show rowLen (Enum.pc (rk e) [0]) = _
    have h := rhsC_rk nF E e
    rw [rowLen, psnd_pc, pfst_pc]
    erw [h]
    simp only [AllowE.entry, List.getElem?_cons_zero, Option.getD_some, ↓reduceIte]
    rcases hr : (eqsT (encE E) (nF E)).toSys.rhs e with _ | x <;> simp [EqSys.rowList, hr]
  · show rowLen (Enum.pc (rk e) (1 :: Enum.pc [k.val] [if b then 1 else 0])) = _
    rw [rowLen, psnd_pc]
    simp only [AllowE.entry, Enum.pc_eq, List.length_cons, List.length_nil,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, List.cons_append,
      List.nil_append, one_ne_zero, ↓reduceIte]
    rcases b with _ | _
    · simp [EqSys.rowList]
    · by_cases hk : k.val = 0
      · simp [EqSys.rowList, hk]
      · simp [EqSys.rowList, hk]

attribute [local irreducible] tag8 pfst psnd in
theorem poly_rowLen : Poly rowLen := by
  unfold rowLen rhsC
  have hr : Poly (fun c : List ℕ => decide (AllowE.entry (pfst c) 0 = 0) &&
      decide (1 ≤ tag8 ((pfst c).drop 2)) && decide (tag8 ((pfst c).drop 2) ≤ 5)) := by
    fun_prop
  have h2 : Poly (fun c : List ℕ => decide (AllowE.entry (psnd c) 4 = 0 ∨
      AllowE.entry (psnd c) 2 = 0)) := by
    convert Poly.or.comp ((eqFn (entryFn (psndFn Poly.id) (const 4)) (const 0)).pair
      (eqFn (entryFn (psndFn Poly.id) (const 2)) (const 0))) using 2 with c
    simp [Bool.decide_or]
  refine iteP (eqFn (entryFn (psndFn Poly.id) (const 0)) (const 0)) ?_ (iteP h2 (const 2) (const 3))
  exact Poly.ite hr (const 2) (const 1)

/-- **The occurrences `O` of the row system, uniformly.** -/
noncomputable def enumO : UEnum EndOfLine.encode (fun E => (eqsT (encE E) (nF E)).toSys.sys.O) :=
  Enum.sigma (enumR nF) (finF (fun E r => ((eqsT (encE E) (nF E)).toSys.rowList r).length)
    (fun p => rowLen p.2) (poly_rowLen.comp snd) (fun E r => rowLen_rk nF E r))

/-! ### The instance of the reduction: `nF = (progA m).nF` -/

/-- The free-slot count of the field program `progA`. -/
noncomputable def nFA (E : EndOfLine) : ℕ := (progA (encE E).m).nF

lemma nFA_eq (E : EndOfLine) : (fun _ : List Bool => Size.nA) E.encode = nFA E :=
  Size.progA_nF.symm

/-- **The variables of `Sys (encE E) (progA m)`, uniformly.** -/
noncomputable def enumVA : UEnum EndOfLine.encode (fun E => (Sys (encE E) (progA (encE E).m)).V) :=
  enumV nFA (fun _ => Size.nA) (const _) nFA_eq

/-- **The rows of `Sys (encE E) (progA m)`, uniformly.** -/
noncomputable def enumRA : UEnum EndOfLine.encode (fun E => (Sys (encE E) (progA (encE E).m)).R) :=
  enumR nFA

/-- **The occurrences of `Sys (encE E) (progA m)`, uniformly.** -/
noncomputable def enumOA : UEnum EndOfLine.encode (fun E => (Sys (encE E) (progA (encE E).m)).O) :=
  enumO nFA

end Lemmata.PolyhedralPPAD.RowsE
