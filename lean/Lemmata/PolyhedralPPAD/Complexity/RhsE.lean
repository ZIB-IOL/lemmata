module

public import Lemmata.PolyhedralPPAD.Complexity.TermE
public import Lemmata.PolyhedralPPAD.Complexity.RowsE

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The right sides of the equations

The right side `rhs e` of a lookup equation, as a code, from the code of `e`
(`rhsV_rk`):
* a line equation `(β, ℓ, t, a)` has right side `vT β (onLine ℓ t) a`. The site `onLine ℓ t` is
  read off the code of `ℓ`: a line code is a prefix followed by the pairs `[1, d]` of the
  coordinates of the line apart from the free one, and the length of the code fixes the free
  axis (`line_split`, `onLineC_rk`);
* a predicate-bit equation `(β, π, k, b)` has right side `vT β (site p) (bitF b)` with `p` the
  `k`-th position of the `π`-th predicate of stage `β`: its site is the base-`κ` digit list of
  `L − 1 + pnE p`, with `pnE p` read from `predsE` (`bitSiteC_rk`).
-/

namespace Lemmata.PolyhedralPPAD.RhsE

open Finset Ranked Superstring.BitCode Superstring.BitCode.Poly
open Lookup Coding LG Asm EnumLk Complexity ParseEOL Params GraphData AllowE Enum EnumLkE LenE
open ShiftE TermE RowsE

/-! ### Sites on a line -/

/-- The pairs `[1, d]` of a digit list. -/
def flatP (ds : List ℕ) : List ℕ := ds.flatMap fun d => [1, d]

lemma length_flatP (ds : List ℕ) : (flatP ds).length = 2 * ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
      simp only [flatP, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil] at ih ⊢
      omega

lemma flatP_append (a b : List ℕ) : flatP (a ++ b) = flatP a ++ flatP b := by
  simp [flatP, List.flatMap_append]

/-- The coordinates of a line apart from the free one, from its code in `n` dimensions. -/
def lineDs (n : ℕ) (c : List ℕ) : List ℕ :=
  (List.range (n - 1)).map fun j => AllowE.entry c (c.length - 2 * (n - 1) + 2 * j + 1)

/-- The free axis of a line, from its code in `n` dimensions. -/
def freeAx (n : ℕ) (c : List ℕ) : ℕ := n - 1 - (c.length + 2 - 3 * n)

/-- The coordinates of the site of a line with code `c` at the coordinate `t`. -/
def onLineD (n : ℕ) (c : List ℕ) (t : ℕ) : List ℕ :=
  (lineDs n c).take (freeAx n c) ++ t :: (lineDs n c).drop (freeAx n c)

variable (E : EndOfLine)

/-- **Lines from their codes.** The code of a line is a prefix of length `1 + i + 2r` followed
by the pairs of the coordinates `dx` (before the free axis) and `dy` (after), and the site of the
line at `t` has the coordinates `dx ++ t :: dy`. -/
theorem line_split : ∀ (n : ℕ) (ℓ : Line (encE E).F n), ∃ dx dy : List ℕ,
    dx.length + dy.length + 1 = n ∧
    (∃ P : List ℕ, P.length = 1 + dx.length + 2 * dy.length ∧ rk ℓ = P ++ flatP (dx ++ dy)) ∧
    ∀ t, coordsF E n (onLine ℓ t) = dx ++ (fE E t).val :: dy
  | 0, ℓ => (ℓ : Empty).elim
  | n + 1, ℓ => by
      rcases (ℓ : (Line (encE E).F n × (encE E).F) ⊕ Sites (encE E).F n) with ⟨ℓ', a⟩ | s
      · obtain ⟨dx, dy, hn, ⟨P, hP, hc⟩, ht⟩ := line_split n ℓ'
        refine ⟨dx, dy ++ [(fE E a).val], by simp; omega, ⟨0 :: (rk ℓ').length :: P, ?_, ?_⟩,
          fun t => ?_⟩
        · simp [hP]; omega
        · change 0 :: Enum.pc (rk ℓ') (rk a) = _
          rw [Enum.pc_eq, rk_F, ← List.append_assoc, flatP_append, flatP_append, hc]
          simp [flatP]
        · change coordsF E n (onLine ℓ' t) ++ [(fE E a).val] = _
          rw [ht]; simp
      · refine ⟨coordsF E n s, [], by simp [length_coordsF], ⟨1 :: (List.range n).reverse.map
          (3 * ·), by simp [length_coordsF]; omega, ?_⟩, fun t => rfl⟩
        change 1 :: rk s = _
        rw [rk_site, siteCode_eq, length_coordsF]
        simp [flatP]

lemma entry_split (P ds : List ℕ) (j : ℕ) (hj : j < ds.length) :
    AllowE.entry (P ++ flatP ds) (P.length + 2 * j + 1) = ds[j] := by
  unfold AllowE.entry
  rw [Nat.add_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  erw [flat_get ds j hj, List.getElem?_eq_getElem hj]
  rfl

/-- **The site of a line at a parameter, from the code of the line.** -/
theorem onLineD_rk (n : ℕ) (ℓ : Line (encE E).F n) (t : (encE E).F) :
    onLineD n (rk ℓ) (fE E t).val = coordsF E n (onLine ℓ t) := by
  obtain ⟨dx, dy, hn, ⟨P, hP, hc⟩, ht⟩ := line_split E n ℓ
  have hlen : (rk ℓ).length = 1 + 3 * dx.length + 4 * dy.length := by
    rw [hc, List.length_append, length_flatP, hP, List.length_append]; ring
  have hds : lineDs n (rk ℓ) = dx ++ dy := by
    apply List.ext_getElem (by simp [lineDs]; omega)
    intro j h1 h2
    simp only [lineDs, List.getElem_map, List.getElem_range]
    have : (rk ℓ).length - 2 * (n - 1) = P.length := by omega
    rw [this, hc]
    exact entry_split P (dx ++ dy) j h2
  have hf : freeAx n (rk ℓ) = dx.length := by rw [freeAx, hlen]; omega
  rw [onLineD, hds, hf, ht, List.take_left' rfl, List.drop_left' rfl]

/-! ### The site of a predicate bit -/

/-- Position `k` of a coded predicate. -/
def selK (k : ℕ) (p : ℕ × ℕ × ℕ) : ℕ := if k = 0 then p.1 else if k = 1 then p.2.1 else p.2.2

/-- The coordinates of the site of position `k` of predicate `π` of the stage with code `bc`. -/
def bitSiteD (l : List Bool) (bc : List ℕ) (π k : ℕ) : List ℕ :=
  digitsL (kOf l) (kOf l)
    (lOf l - 1 + selK k ((predsE l (stepOf bc))[π]?.getD ((0, 0, 0), [])).1)

theorem bitSiteD_rk (β : Branch (graph E)) (π : Fin ((graph E).preds β.1).length) (k : Fin 3) :
    bitSiteD E.encode (rk β) π.val k.val =
      coordsF E (encE E).κ ((encE E).site (Sum.inr (((graph E).preds β.1).get π |>.p k))) := by
  have hp := predsE_eq E β.1
  have hget : (predsE E.encode β.1.val)[π.val]? =
      some (pcode (pnE E) (((graph E).preds β.1).get π)) := by
    rw [← hp]; erw [List.getElem?_map, List.getElem?_eq_getElem π.isLt]; rfl
  have hsel : selK k.val (pcode (pnE E) (((graph E).preds β.1).get π)).1 =
      pnE E ((((graph E).preds β.1).get π).p k) := by
    fin_cases k <;> rfl
  rw [bitSiteD, stepOf_rk, hget, Option.getD_some, hsel, kOf_encode, lOf_encode, Enc.site,
    coordsF_emb]
  have hs := siteL_info (graph E) (numE E) (Sum.inr ((((graph E).preds β.1).get π).p k))
  rw [numE_inr] at hs
  exact hs.symm

/-! ### Right sides -/

/-- The code of `rhs e` for a lookup equation with code `c` (`[]` when there is none). -/
noncomputable def lkR (l : List Bool) (c : List ℕ) : List ℕ :=
  if tag8 c = 1 then 0 :: pfst (bodyC c)
  else if tag8 c = 2 then
    vTC (pfst (bodyC c)) (siteCode (onLineD (kOf l) (pfst (psnd (bodyC c)))
      (AllowE.entry (pfst (psnd (psnd (bodyC c)))) 0)))
      (AllowE.entry (psnd (psnd (psnd (bodyC c)))) 0)
  else if tag8 c = 3 then vPinC
  else if tag8 c = 4 then
    vTC (pfst (bodyC c)) (siteCode (bitSiteD l (pfst (bodyC c))
      (AllowE.entry (pfst (psnd (bodyC c))) 0) (AllowE.entry (pfst (psnd (psnd (bodyC c)))) 0)))
      (AllowE.entry (psnd (psnd (psnd (bodyC c)))) 0)
  else if tag8 c = 5 then vPinC
  else []

/-- **The right sides of the lookup equations from their codes.** -/
theorem lkR_rk (e : (encE E).LkE) (r : (encE E).LkV) (h : (encE E).rhs e = some r) :
    lkR E.encode (rk e) = rk r := by
  rcases e with ⟨⟩ | ⟨β, i⟩ | ⟨β, ℓ, t, a⟩ | x | ⟨β, π, k, b⟩ | x | ⟨⟩ | ⟨o, _ | _⟩ <;>
    simp only [Enc.rhs, reduceCtorEq, Option.some.injEq] at h <;> subst h
  · have hc : rk (Sum.inr (Sum.inl (β, i)) : (encE E).LkE) =
        List.replicate 1 1 ++ 0 :: Enum.pc (rk β) (rk i) := rfl
    obtain ⟨h1, h2⟩ := tag8_lt 1 (by omega) (Enum.pc (rk β) (rk i))
    rw [hc, lkR, h1, if_pos rfl, h2, pfst_pc]
    rfl
  · have hc : rk (Sum.inr (Sum.inr (Sum.inl (β, ℓ, t, a))) : (encE E).LkE) =
        List.replicate 2 1 ++ 0 :: Enum.pc (rk β) (Enum.pc (rk ℓ) (Enum.pc [(fE E t).val]
          [(fE E a).val])) := rfl
    obtain ⟨h1, h2⟩ := tag8_lt 2 (by omega) (Enum.pc (rk β) (Enum.pc (rk ℓ)
      (Enum.pc [(fE E t).val] [(fE E a).val])))
    rw [hc, lkR, h1, if_neg (by decide), if_pos rfl, h2]
    simp only [pfst_pc, psnd_pc, AllowE.entry, List.getElem?_cons_zero, Option.getD_some]
    rw [kOf_encode, onLineD_rk]
    show _ = 1 :: 0 :: Enum.pc (rk β) (Enum.pc (rk (onLine ℓ t)) (rk a))
    rw [rk_site, rk_F]
    rfl
  · have hc : rk (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))) : (encE E).LkE) =
        List.replicate 3 1 ++ 0 :: rk x := rfl
    obtain ⟨h1, -⟩ := tag8_lt 3 (by omega) (rk x)
    rw [hc, lkR, h1, if_neg (by decide), if_neg (by decide), if_pos rfl]
    rfl
  · have hc : rk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨β, π, k, b⟩)))) :
        (encE E).LkE) = List.replicate 4 1 ++ 0 :: Enum.pc (rk β) (Enum.pc [π.val]
          (Enum.pc [k.val] [if b then 1 else 0])) := rfl
    obtain ⟨h1, h2⟩ := tag8_lt 4 (by omega) (Enum.pc (rk β) (Enum.pc [π.val]
      (Enum.pc [k.val] [if b then 1 else 0])))
    rw [hc, lkR, h1, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl, h2]
    simp only [pfst_pc, psnd_pc, AllowE.entry, List.getElem?_cons_zero, Option.getD_some]
    erw [bitSiteD_rk E β π k]
    show _ = 1 :: 0 :: Enum.pc (rk β) (Enum.pc (rk ((encE E).site
      (Sum.inr (((graph E).preds β.1).get π |>.p k)))) (rk ((encE E).bitF b)))
    rw [rk_site, rk_F, fE_bitF]
    rfl
  · have hc : rk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))) :
        (encE E).LkE) = List.replicate 5 1 ++ 0 :: rk x := rfl
    obtain ⟨h1, -⟩ := tag8_lt 5 (by omega) (rk x)
    rw [hc, lkR, h1, if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_pos rfl]
    rfl

/-- The code of `rhs e` for an equation of `eqsT` with code `c` (`[]` when there is none). -/
noncomputable def rhsV (l : List Bool) (c : List ℕ) : List ℕ :=
  if AllowE.entry c 1 = 0 then 1 :: 1 :: 0 :: lkR l (c.drop 2)
  else 1 :: 1 :: 1 :: 0 :: lkR l (c.drop 2)

variable (nF : EndOfLine → ℕ)

/-- **The right sides of the equations of the row system from their codes.** -/
theorem rhsV_rk (e : (eqsT (encE E) (nF E)).E) (r : XV (encE E) (nF E))
    (h : (eqsT (encE E) (nF E)).toSys.rhs e = some r) : rhsV E.encode (rk e) = rk r := by
  rcases e with (e | e) | ⟨⟩
  · obtain ⟨x, rfl⟩ : ∃ x : (encE E).LkE, (show (encE E).eqs.E from x) = e := ⟨e, rfl⟩
    change ((encE E).rhs x).map (lk (encE E) (nF E) false) = some r at h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    show rhsV E.encode (0 :: 0 :: rk x) = 1 :: 1 :: 0 :: rk y
    simp only [rhsV, AllowE.entry, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some, ↓reduceIte, List.drop_succ_cons, List.drop_zero]
    rw [lkR_rk E x y hy]
  · obtain ⟨x, rfl⟩ : ∃ x : (encE E).LkE, (show (encE E).eqs.E from x) = e := ⟨e, rfl⟩
    change ((encE E).rhs x).map (lk (encE E) (nF E) true) = some r at h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    show rhsV E.encode (0 :: 1 :: rk x) = 1 :: 1 :: 1 :: 0 :: rk y
    simp only [rhsV, AllowE.entry, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some, one_ne_zero, ↓reduceIte, List.drop_succ_cons, List.drop_zero]
    rw [lkR_rk E x y hy]
  · exact absurd h (by intro h'; cases h')

/-! ### The variables of the rows -/

/-- The code of the auxiliary variable `sv e k b`. -/
def svC (ec : List ℕ) (k b : ℕ) : List ℕ := 1 :: Enum.pc ec (Enum.pc [k] [b])

/-- The codes of the variables of the row with code `rc`, in order. -/
noncomputable def rowLC (l : List Bool) (rc : List ℕ) : List (List ℕ) :=
  if AllowE.entry (psnd rc) 0 = 0 then
    (if rhsC (pfst rc) then [svC (pfst rc) (lenT (l, pfst rc) - 1) 0, 0 :: rhsV l (pfst rc)]
     else [svC (pfst rc) (lenT (l, pfst rc) - 1) 1])
  else if AllowE.entry (psnd rc) 4 = 1 then
    (if AllowE.entry (psnd rc) 2 = 0 then
      [0 :: termC l (pfst rc) 0, svC (pfst rc) 0 0]
     else [svC (pfst rc) (AllowE.entry (psnd rc) 2 - 1) 1,
      0 :: termC l (pfst rc) (AllowE.entry (psnd rc) 2), svC (pfst rc) (AllowE.entry (psnd rc) 2) 0])
  else [svC (pfst rc) (AllowE.entry (psnd rc) 2) 1, svC (pfst rc) (AllowE.entry (psnd rc) 2) 0]

/-- The code of the variable of the occurrence with code `oc`. -/
noncomputable def varC (l : List Bool) (oc : List ℕ) : List ℕ :=
  (rowLC l (pfst oc))[AllowE.entry (psnd oc) 0]?.getD []

lemma sv_rk (e : (eqsT (encE E) (nF E)).E) (k : Fin ((eqsT (encE E) (nF E)).toSys.len e))
    (b : Bool) : rk ((eqsT (encE E) (nF E)).toSys.sv e k b) = svC (rk e) k.val (if b then 1 else 0) :=
  rfl

/-- **The variables of a row from its code.** -/
theorem rowLC_rk (r : (eqsT (encE E) (nF E)).toSys.R) :
    rowLC E.encode (rk r) = ((eqsT (encE E) (nF E)).toSys.rowList r).map rk := by
  obtain ⟨e, _ | ⟨k, b⟩⟩ := r
  · show rowLC E.encode (Enum.pc (rk e) [0]) = _
    have h := rhsC_rk nF E e
    have hl := lenT_rk E nF e
    rw [rowLC, psnd_pc, pfst_pc]
    erw [h, hl]
    simp only [AllowE.entry, List.getElem?_cons_zero, Option.getD_some, ↓reduceIte]
    rcases hr : (eqsT (encE E) (nF E)).toSys.rhs e with _ | x
    · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, EqSys.rowList, hr,
        List.map_cons, List.map_nil]
      rfl
    · simp only [Option.isSome_some, ↓reduceIte, EqSys.rowList, hr, List.map_cons, List.map_nil]
      erw [rhsV_rk E nF e x hr]
      rfl
  · show rowLC E.encode (Enum.pc (rk e) (1 :: Enum.pc [k.val] [if b then 1 else 0])) = _
    rw [rowLC, psnd_pc, pfst_pc]
    simp only [AllowE.entry, Enum.pc_eq, List.length_cons, List.length_nil,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, List.cons_append,
      List.nil_append, one_ne_zero, ↓reduceIte]
    rcases b with _ | _
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_ne_one, EqSys.rowList, List.map_cons,
        List.map_nil]
      rfl
    · simp only [↓reduceIte, EqSys.rowList]
      by_cases hk : k.val = 0
      · simp only [hk, ↓reduceIte, List.map_cons, List.map_nil]
        have ht := termC_rk E nF e k
        rw [hk] at ht
        erw [ht, sv_rk E nF e k false]
        simp only [hk, Bool.false_eq_true, ↓reduceIte]
        rfl
      · simp only [hk, ↓reduceIte, List.map_cons, List.map_nil]
        erw [termC_rk E nF e k]
        rfl

/-- **The variable of an occurrence from its code.** -/
theorem varC_rk (o : (eqsT (encE E) (nF E)).toSys.sys.O) :
    varC E.encode (rk o) = rk ((eqsT (encE E) (nF E)).toSys.sys.var o) := by
  obtain ⟨r, j⟩ := o
  show varC E.encode (Enum.pc (rk r) [j.val]) = rk (((eqsT (encE E) (nF E)).toSys.rowList r).get j)
  rw [varC, pfst_pc, psnd_pc, rowLC_rk E nF r]
  simp only [AllowE.entry, List.getElem?_cons_zero, Option.getD_some, List.getElem?_map,
    List.get_eq_getElem]
  rw [List.getElem?_eq_getElem j.isLt]
  rfl

/-! ### Cost -/

section Cost

theorem poly_lineDs : Poly (fun p : ℕ × List ℕ => lineDs p.1 p.2) := by
  unfold lineDs
  exact mapFn (f := fun q : (ℕ × List ℕ) × ℕ =>
    AllowE.entry q.1.2 (q.1.2.length - 2 * (q.1.1 - 1) + 2 * q.2 + 1)) (by fun_prop)
    (by fun_prop)

@[fun_prop] theorem lineDsFn {α : Type} [Coded α] {n : α → ℕ} {c : α → List ℕ} (hn : Poly n)
    (hc : Poly c) : Poly (fun a => lineDs (n a) (c a)) :=
  Poly.comp (g := fun p : ℕ × List ℕ => lineDs p.1 p.2) poly_lineDs (hn.pair hc)

@[fun_prop] theorem freeAxFn {α : Type} [Coded α] {n : α → ℕ} {c : α → List ℕ} (hn : Poly n)
    (hc : Poly c) : Poly (fun a => freeAx (n a) (c a)) := by
  unfold freeAx; fun_prop

attribute [local irreducible] lineDs freeAx in
theorem poly_onLineD : Poly (fun p : (ℕ × List ℕ) × ℕ => onLineD p.1.1 p.1.2 p.2) := by
  unfold onLineD; fun_prop

@[fun_prop] theorem onLineDFn {α : Type} [Coded α] {n : α → ℕ} {c : α → List ℕ} {t : α → ℕ}
    (hn : Poly n) (hc : Poly c) (ht : Poly t) : Poly (fun a => onLineD (n a) (c a) (t a)) :=
  Poly.comp (g := fun p : (ℕ × List ℕ) × ℕ => onLineD p.1.1 p.1.2 p.2) poly_onLineD
    ((hn.pair hc).pair ht)

@[fun_prop] theorem selKFn {α : Type} [Coded α] {k : α → ℕ} {p : α → ℕ × ℕ × ℕ} (hk : Poly k)
    (hp : Poly p) : Poly (fun a => selK (k a) (p a)) := by
  unfold selK; fun_prop

attribute [local irreducible] predsE digitsL kOf lOf stepOf selK in
theorem poly_bitSiteD : Poly (fun p : (List Bool × List ℕ) × ℕ × ℕ =>
    bitSiteD p.1.1 p.1.2 p.2.1 p.2.2) := by
  unfold bitSiteD
  have hP : Poly (fun p : (List Bool × List ℕ) × ℕ × ℕ => predsE p.1.1 (stepOf p.1.2)) :=
    Poly.comp (g := fun q : List Bool × ℕ => predsE q.1 q.2) poly_predsE
      ((fst.comp fst).pair (stepOfFn (snd.comp fst)))
  have hG := getDFn ((0, 0, 0), ([] : List Bool)) hP (fst.comp snd)
  have hN : Poly (fun p : (List Bool × List ℕ) × ℕ × ℕ => lOf p.1.1 - 1 +
      selK p.2.2 ((predsE p.1.1 (stepOf p.1.2))[p.2.1]?.getD ((0, 0, 0), [])).1) :=
    Poly.comp (g := fun q : ℕ × ℕ => q.1 + q.2) Poly.add
      ((Poly.comp (g := fun q : ℕ × ℕ => q.1 - q.2) Poly.sub ((lOfFn (fst.comp fst)).pair
        (const 1))).pair (selKFn (snd.comp snd) (fst.comp hG)))
  exact Poly.comp (g := fun q : (ℕ × ℕ) × ℕ => digitsL q.1.1 q.1.2 q.2) poly_digitsL
    (((kOfFn (fst.comp fst)).pair (kOfFn (fst.comp fst))).pair hN)

attribute [local irreducible] bitSiteD in
@[fun_prop] theorem bitSiteDFn {α : Type} [Coded α] {l : α → List Bool} {c : α → List ℕ}
    {j k : α → ℕ} (hl : Poly l) (hc : Poly c) (hj : Poly j) (hk : Poly k) :
    Poly (fun a => bitSiteD (l a) (c a) (j a) (k a)) :=
  Poly.comp (g := fun p : (List Bool × List ℕ) × ℕ × ℕ => bitSiteD p.1.1 p.1.2 p.2.1 p.2.2)
    poly_bitSiteD ((hl.pair hc).pair (hj.pair hk))

attribute [local irreducible] AllowE.entry pfst psnd tag8 bodyC vTC onLineD bitSiteD siteCode
  kOf in
theorem poly_lkR : Poly (fun p : List Bool × List ℕ => lkR p.1 p.2) := by
  unfold lkR
  have hb : Poly (fun p : List Bool × List ℕ => bodyC p.2) := bodyCFn snd
  have ht : ∀ j : ℕ, Poly (fun p : List Bool × List ℕ => decide (tag8 p.2 = j)) := fun j =>
    eqFn (tag8Fn snd) (const j)
  have h1 : Poly (fun p : List Bool × List ℕ => 0 :: pfst (bodyC p.2)) :=
    consFn' (const 0) (pfstFn hb)
  have h2 : Poly (fun p : List Bool × List ℕ => vTC (pfst (bodyC p.2))
      (siteCode (onLineD (kOf p.1) (pfst (psnd (bodyC p.2)))
        (AllowE.entry (pfst (psnd (psnd (bodyC p.2)))) 0)))
      (AllowE.entry (psnd (psnd (psnd (bodyC p.2)))) 0)) :=
    vTCFn (pfstFn hb) (siteCodeFn (onLineDFn (kOfFn fst) (pfstFn (psndFn hb))
      (entryFn (pfstFn (psndFn (psndFn hb))) (const 0))))
      (entryFn (psndFn (psndFn (psndFn hb))) (const 0))
  have h4 : Poly (fun p : List Bool × List ℕ => vTC (pfst (bodyC p.2))
      (siteCode (bitSiteD p.1 (pfst (bodyC p.2)) (AllowE.entry (pfst (psnd (bodyC p.2))) 0)
        (AllowE.entry (pfst (psnd (psnd (bodyC p.2)))) 0)))
      (AllowE.entry (psnd (psnd (psnd (bodyC p.2)))) 0)) :=
    vTCFn (pfstFn hb) (siteCodeFn (bitSiteDFn fst (pfstFn hb)
      (entryFn (pfstFn (psndFn hb)) (const 0)) (entryFn (pfstFn (psndFn (psndFn hb))) (const 0))))
      (entryFn (psndFn (psndFn (psndFn hb))) (const 0))
  exact iteP (ht 1) h1 (iteP (ht 2) h2 (iteP (ht 3) (const _) (iteP (ht 4) h4
    (iteP (ht 5) (const _) (const _)))))

@[fun_prop] theorem lkRFn {α : Type} [Coded α] {l : α → List Bool} {c : α → List ℕ}
    (hl : Poly l) (hc : Poly c) : Poly (fun a => lkR (l a) (c a)) :=
  Poly.comp (g := fun p : List Bool × List ℕ => lkR p.1 p.2) poly_lkR (hl.pair hc)

attribute [local irreducible] AllowE.entry lkR in
/-- **The right-side codes are `Poly`.** -/
theorem poly_rhsV : Poly (fun p : List Bool × List ℕ => rhsV p.1 p.2) := by
  unfold rhsV
  have hk : Poly (fun p : List Bool × List ℕ => lkR p.1 (p.2.drop 2)) :=
    lkRFn fst (Poly.drop.comp ((const 2).pair snd))
  exact iteP (eqFn (entryFn snd (const 1)) (const 0))
    (consFn' (const 1) (consFn' (const 1) (consFn' (const 0) hk)))
    (consFn' (const 1) (consFn' (const 1) (consFn' (const 1) (consFn' (const 0) hk))))

@[fun_prop] theorem rhsVFn {α : Type} [Coded α] {l : α → List Bool} {c : α → List ℕ}
    (hl : Poly l) (hc : Poly c) : Poly (fun a => rhsV (l a) (c a)) :=
  Poly.comp (g := fun p : List Bool × List ℕ => rhsV p.1 p.2) poly_rhsV (hl.pair hc)

@[fun_prop] theorem svCFn {α : Type} [Coded α] {c : α → List ℕ} {k b : α → ℕ} (hc : Poly c)
    (hk : Poly k) (hb : Poly b) : Poly (fun a => svC (c a) (k a) (b a)) := by
  unfold svC
  exact consFn' (const 1) (pcFn hc (pcFn (consFn' hk (const [])) (consFn' hb (const []))))

theorem termCFn {α : Type} [Coded α] {l : α → List Bool} {c : α → List ℕ} {k : α → ℕ}
    (hl : Poly l) (hc : Poly c) (hk : Poly k) : Poly (fun a => termC (l a) (c a) (k a)) :=
  Poly.comp (g := fun p : (List Bool × List ℕ) × ℕ => termC p.1.1 p.1.2 p.2) poly_termC
    ((hl.pair hc).pair hk)

attribute [local irreducible] AllowE.entry pfst psnd rhsC lenT termC rhsV svC in
theorem poly_rowLC : Poly (fun p : List Bool × List ℕ => rowLC p.1 p.2) := by
  unfold rowLC
  have he : Poly (fun p : List Bool × List ℕ => pfst p.2) := pfstFn snd
  have ho : Poly (fun p : List Bool × List ℕ => psnd p.2) := psndFn snd
  have hL : Poly (fun p : List Bool × List ℕ => lenT (p.1, pfst p.2) - 1) :=
    Poly.comp (g := fun q : ℕ × ℕ => q.1 - q.2) Poly.sub
      ((Poly.comp (g := lenT) poly_lenT (fst.pair he)).pair (const 1))
  have hrc : Poly (fun p : List Bool × List ℕ => rhsC (pfst p.2)) :=
    Poly.comp (g := rhsC) (by unfold rhsC; fun_prop) he
  have hk : Poly (fun p : List Bool × List ℕ => AllowE.entry (psnd p.2) 2) := entryFn ho (const 2)
  have hk1 : Poly (fun p : List Bool × List ℕ => AllowE.entry (psnd p.2) 2 - 1) :=
    Poly.comp (g := fun q : ℕ × ℕ => q.1 - q.2) Poly.sub (hk.pair (const 1))
  have h0 := consFn' (consFn' (const 0) (termCFn fst he (const 0)))
    (consFn' (svCFn he (const 0) (const 0)) (const []))
  have h1 := consFn' (svCFn he hk1 (const 1)) (consFn' (consFn' (const 0) (termCFn fst he hk))
    (consFn' (svCFn he hk (const 0)) (const [])))
  have h2 := consFn' (svCFn he hk (const 1)) (consFn' (svCFn he hk (const 0)) (const []))
  have hn1 := consFn' (svCFn he hL (const 0)) (consFn' (consFn' (const 0) (rhsVFn fst he))
    (const []))
  have hn2 := consFn' (svCFn he hL (const 1)) (const [])
  exact iteP (eqFn (entryFn ho (const 0)) (const 0)) (Poly.ite hrc hn1 hn2)
    (iteP (eqFn (entryFn ho (const 4)) (const 1)) (iteP (eqFn hk (const 0)) h0 h1) h2)

attribute [local irreducible] AllowE.entry pfst psnd rowLC in
/-- **The variable codes of the occurrences are `Poly`.** -/
theorem poly_varC : Poly (fun p : List Bool × List ℕ => varC p.1 p.2) := by
  unfold varC
  exact getDFn [] (Poly.comp (g := fun p : List Bool × List ℕ => rowLC p.1 p.2) poly_rowLC
    (fst.pair (pfstFn snd))) (entryFn (psndFn snd) (const 0))

end Cost

end Lemmata.PolyhedralPPAD.RhsE
