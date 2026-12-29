module

public import Lemmata.PolyhedralPPAD.Complexity.SignCost
public import Lemmata.PolyhedralPPAD.Complexity.RhsE

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The lift of the start vertex on codes

Level III, builder (the integral point). The supplied integral point of the instance of `E`
sets both lookups at `liftB (vs E)` (`Assembly.Quad.b0`), the deterministic lift of the start
label `vs E = (s₀, dv)`. On codes, from `E.encode` alone:

* `dvC l p`: the bit of `dv` at the position numbered `p` (`pnE`), read from `srcB`
  (`dvC_E`); `patC`: the code of `dv ∘ a` for a triple of position numbers (`patC_E`);
* `bvC l`: the code of the branch `bv (vs E)` (`bvC_E`);
* `wvC l zc`: the bit list of `wv (vs E) z` at the site with coordinates `zc`, by the
  Reed–Solomon evaluation `wdB` of `srcB` (`wvC_E`); `wvI`: its index (`wvI_E`).
-/

namespace Lemmata.PolyhedralPPAD.LiftE

open Lookup Coding LG Asm Ranked EnumLk Complexity ParseEOL Params GraphData AllowE Enum
open EnumLkE LenE ShiftE TermE SignE RhsE
open Superstring.BitCode Superstring.BitCode.Poly

/-! ### The start label on codes -/

/-- The bit of `dv` at the position numbered `p`. -/
def dvC (l : List Bool) (p : ℕ) : Bool := (srcB l).getD (lOf l - 1 + p) false

/-- `0/1` of a bit. -/
def bitN (b : Bool) : ℕ := if b then 1 else 0

/-- The code of `dv ∘ a` from the position numbers of `a`. -/
def patC (l : List Bool) (a : ℕ × ℕ × ℕ) : List ℕ :=
  [1, bitN (dvC l a.1), 1, bitN (dvC l a.2.1), 1, bitN (dvC l a.2.2)]

/-- **The code of the branch of the start label.** -/
def bvC (l : List Bool) : List ℕ :=
  Enum.pc [s0D l] (Enum.pc (patC l (rsE l (s0D l)).1) (patC l (rpE l (s0D l)).1))

/-- **The bit list of `wv (vs E)` at the site with coordinates `zc`.** -/
def wvC (l : List Bool) (zc : List ℕ) : List Bool :=
  wdB (cOf l) (tOf l) (kOf l) (srcB l) (zc.map (GF2.enumL (tOf l)))

/-- Its index: the code entry of the field element. -/
def wvI (l : List Bool) (zc : List ℕ) : ℕ := idxL (tOf l) (qOf l) (wvC l zc)

variable (E : EndOfLine)

lemma dvC_E (p : (graph E).Pos) : dvC E.encode (pnE E p) = (vs E).2 p := by
  have h := srcB_spec E (Sum.inr p)
  rw [numE_inr] at h
  rw [dvC, lOf_encode, h]
  rfl

lemma patC_E (a : Fin 3 → (graph E).Pos) :
    patC E.encode (pnE E (a 0), pnE E (a 1), pnE E (a 2)) = rk ((vs E).2 ∘ a) := by
  rw [rk_pat]
  simp only [patC, dvC_E, bitN, Function.comp_apply]

lemma s0_vs : (vs E).1 = s0 E := rfl

theorem bvC_E : bvC E.encode = rk (Enc.bv (vs E)) := by
  have hb : rk (Enc.bv (vs E)) = Enum.pc [(vs E).1.val]
      (Enum.pc (rk ((vs E).2 ∘ ((graph E).rs (vs E).1).a))
        (rk ((vs E).2 ∘ ((graph E).rp (vs E).1).a))) := rfl
  rw [hb, bvC, s0D_E, s0_vs, ← patC_E, ← patC_E]
  have h1 := rsE_eq E (s0 E)
  have h2 := rpE_eq E (s0 E)
  rw [← h1, ← h2]
  rfl

lemma bitsOf_vs_spec (b : Bits (graph E)) :
    (srcB E.encode)[(numE E b).val]?.getD false = Enc.bitsOf (vs E) b := by
  rw [← List.getD_eq_getElem?_getD]; exact srcB_spec E b

theorem wvC_E (z : Sites (encE E).F (encE E).κ) :
    wvC E.encode (coordsF E (encE E).κ z) = vl E ((encE E).wv (vs E) z) := by
  rw [wvC, cOf_encode, tOf_encode, kOf_encode]
  exact (vl_wd E _ z _ (length_srcB E) (bitsOf_vs_spec E)).symm

theorem wvI_E (z : Sites (encE E).F (encE E).κ) :
    wvI E.encode (coordsF E (encE E).κ z) = (fE E ((encE E).wv (vs E) z)).val := by
  rw [wvI, wvC_E, tOf_encode, qOf_encode, fE_idx]



end Lemmata.PolyhedralPPAD.LiftE

namespace Lemmata.PolyhedralPPAD.LiftE

open Lookup Coding LG Asm Ranked EnumLk Complexity ParseEOL Params GraphData AllowE Enum
open EnumLkE LenE ShiftE TermE SignE RhsE
open Superstring.BitCode Superstring.BitCode.Poly

/-! ### The tests of the lift -/

/-- The code of the word `t ↦ wv (vs E) (onLine ℓ t)` from the code of the line. -/
def rswC (l : List Bool) (lc : List ℕ) : List ℕ :=
  listEnc ((List.range (qOf l)).map fun j => [wvI l (onLineD (kOf l) lc j)])

/-- The output condition `cond (vs E) o` from the code of `o`. -/
def condC (l : List Bool) (oc : List ℕ) : Bool :=
  if AllowE.entry oc 0 = 0 then
    outP l oc (Enum.pc (bvC l) [wvI l (siteD l (AllowE.entry (psnd (oc.drop 1)) 0))])
  else exC l (decide (AllowE.entry oc 1 = 1)) (bvC l)

/-- The pattern of the predicate with index `π` at the start stage. -/
def predPC (l : List Bool) (π : ℕ) : List ℕ :=
  patC l ((predsE l (s0D l))[π]?.getD ((0, 0, 0), [])).1

/-- **`liftB (vs E)` on the code of a lookup variable.** -/
def liftBC (l : List Bool) (c : List ℕ) : Bool :=
  if AllowE.entry c 0 = 0 then decide (c.drop 1 = bvC l)
  else if AllowE.entry (c.drop 1) 0 = 0 then
    decide (pfst (c.drop 2) = bvC l ∧
      psnd (psnd (c.drop 2)) = [wvI l (digOf (kOf l) (pfst (psnd (c.drop 2))))])
  else if AllowE.entry (c.drop 2) 0 = 0 then
    decide (pfst (c.drop 3) = bvC l ∧ psnd (psnd (c.drop 3)) = rswC l (pfst (psnd (c.drop 3))))
  else if AllowE.entry (c.drop 3) 0 = 0 then
    decide (pfst (c.drop 4) = bvC l ∧
      psnd (psnd (c.drop 4)) = predPC l ((pfst (psnd (c.drop 4))).headD 0))
  else if AllowE.entry (c.drop 4) 0 = 0 then true
  else if AllowE.entry (psnd (c.drop 5)) 0 = 1 then condC l (pfst (c.drop 5))
  else !condC l (pfst (c.drop 5))

variable (E : EndOfLine)

lemma rk_F' (a : (encE E).F) : rk a = [(fE E a).val] := rfl

lemma numF_fE (i : Fin (Fintype.card (encE E).F)) : (fE E ((encE E).numF i)).val = i.val := by
  have h2 : i.val < qV E := lt_of_lt_of_eq i.isLt (card_F E)
  rw [numF_eq E i.val i.isLt h2, Equiv.apply_symm_apply]

/-- The RSW code of an arbitrary function, as listed. -/
lemma rswC_E (ℓ : Line (encE E).F (encE E).κ) :
    rswC E.encode (rk ℓ) = listEnc (List.ofFn fun i : Fin (Fintype.card (encE E).F) =>
      rk ((encE E).wv (vs E) (onLine ℓ ((encE E).numF i)))) := by
  unfold rswC
  refine congrArg listEnc (List.ext_getElem ?_ fun n h1 h2 => ?_)
  · rw [List.length_map, List.length_range, List.length_ofFn, card_F, qOf_encode]
  · have h2' : n < Fintype.card (encE E).F := by rw [List.length_ofFn] at h2; exact h2
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn, rk_F']
    have hn : (fE E ((encE E).numF ⟨n, h2'⟩)).val = n := numF_fE E ⟨n, h2'⟩
    rw [kOf_encode]
    conv_lhs => rw [← hn]
    rw [onLineD_rk, wvI_E]

lemma rk_rsw (f : (encE E).RSW) : rk f = listEnc (List.ofFn fun i : Fin (Fintype.card (encE E).F) =>
    rk (f.1 ((encE E).numF i))) := rfl

theorem rsw_iff (f : (encE E).RSW) (ℓ : Line (encE E).F (encE E).κ) :
    rk f = rswC E.encode (rk ℓ) ↔ f.1 = fun t => (encE E).wv (vs E) (onLine ℓ t) := by
  rw [rk_rsw, rswC_E]
  constructor
  · intro h
    have h' := listEnc_inj (by simp) h
    funext t
    obtain ⟨i, rfl⟩ := (encE E).numF.surjective t
    have := congrArg (fun L => L[i.val]?) h'
    simp only [List.getElem?_ofFn] at this
    exact Ranked.inj (by simpa using this)
  · intro h; rw [h]


lemma outP_E (k : Fin 3) (i : Fin (encE E).m) (β : Branch (graph E)) (a : (encE E).F) :
    outP E.encode (0 :: Enum.pc [k.val] [i.val]) (Enum.pc (rk β) [(fE E a).val]) =
      decide ((encE E).χ (a + (encE E).shift k β ((encE E).eK i).1) ((encE E).eK i).2 = 1) := by
  rw [outP]
  simp only [List.drop_succ_cons, List.drop_zero, pfst_pc, psnd_pc, AllowE.entry,
    List.getElem?_cons_zero, Option.getD_some]
  rw [tOf_encode, qOf_encode, ← coordsF_eK, ← vl_shift, ← vl_eq_enumL, ← vl_add, ← fE_idx,
    ← vIx_eK, chi_sgn]
  cases sgnB (tdeg (graph E)) (fE E (a + (encE E).shift k β ((encE E).eK i).1)).val
    (vIx E ((encE E).eK i).2).val <;> norm_num

theorem condC_E (o : (encE E).OutK) : condC E.encode (rk o) = (encE E).cond (vs E) o := by
  rcases o with ⟨k, i⟩ | b
  · have ho : rk (Sum.inl (k, i) : (encE E).OutK) = 0 :: Enum.pc [k.val] [i.val] := rfl
    rw [ho, condC, if_pos (by simp [AllowE.entry])]
    simp only [List.drop_succ_cons, List.drop_zero, psnd_pc, AllowE.entry,
      List.getElem?_cons_zero, Option.getD_some]
    rw [← coordsF_eK, wvI_E, bvC_E, outP_E]
    rfl
  · have ho : rk (Sum.inr b : (encE E).OutK) = 1 :: [if b then 1 else 0] := rfl
    rw [ho, condC, if_neg (by simp [AllowE.entry]), bvC_E, exC_rk]
    cases b <;> rfl


lemma rk_eq_bvC (β : Branch (graph E)) : rk β = bvC E.encode ↔ β = Enc.bv (vs E) := by
  rw [bvC_E]; exact ⟨fun h => Ranked.inj h, fun h => h ▸ rfl⟩

lemma digOf_rk (i : Sites (encE E).F (encE E).κ) :
    digOf (kOf E.encode) (rk i) = coordsF E (encE E).κ i := by
  rw [kOf_encode, rk_site]
  have := digOf_siteCode (coordsF E _ i)
  rwa [length_coordsF] at this

lemma predPC_E (π : Fin ((graph E).preds (s0 E)).length) :
    predPC E.encode π.val = rk ((vs E).2 ∘ (((graph E).preds (s0 E)).get π).p) := by
  have h : (predsE E.encode (s0 E).val)[π.val]? =
      some (pcode (pnE E) (((graph E).preds (s0 E)).get π)) := by
    rw [← predsE_eq]
    exact List.getElem?_map.trans (congrArg (Option.map _) (List.getElem?_eq_getElem π.isLt))
  rw [predPC, s0D_E, h]
  exact patC_E E _

/-- **`liftBC` computes `liftB (vs E)` on codes.** -/
theorem liftBC_rk (y : (encE E).LkV) : liftBC E.encode (rk y) = (encE E).liftB (vs E) y := by
  rcases y with β | ⟨β, i, x⟩ | ⟨β, ℓ, f⟩ | ⟨β, π, pat⟩ | u | ⟨o, b⟩
  · show liftBC E.encode (0 :: rk β) = _
    simp only [liftBC, AllowE.entry, List.getElem?_cons_zero, Option.getD_some, ↓reduceIte,
      List.drop_succ_cons, List.drop_zero]
    exact decide_eq_decide.2 (rk_eq_bvC E β)
  · show liftBC E.encode (1 :: 0 :: Enum.pc (rk β) (Enum.pc (rk i) [(fE E x).val])) = _
    simp only [liftBC, AllowE.entry, List.getElem?_cons_zero, Option.getD_some, ↓reduceIte,
      List.drop_succ_cons, List.drop_zero, one_ne_zero, pfst_pc, psnd_pc]
    rw [digOf_rk, wvI_E]
    refine decide_eq_decide.2 (and_congr (rk_eq_bvC E β) ?_)
    simp only [List.cons.injEq, and_true]
    exact ⟨fun h => fE_inj E h, fun h => h ▸ rfl⟩
  · show liftBC E.encode (1 :: 1 :: 0 :: Enum.pc (rk β) (Enum.pc (rk ℓ) (rk f))) = _
    simp only [liftBC, AllowE.entry, List.getElem?_cons_zero, Option.getD_some, ↓reduceIte,
      List.drop_succ_cons, List.drop_zero, one_ne_zero, pfst_pc, psnd_pc]
    exact decide_eq_decide.2 (and_congr (rk_eq_bvC E β) (rsw_iff E f ℓ))
  · show liftBC E.encode (1 :: 1 :: 1 :: 0 :: Enum.pc (rk β) (Enum.pc [π.val] (rk pat))) = _
    simp only [liftBC, AllowE.entry, List.getElem?_cons_zero, Option.getD_some, ↓reduceIte,
      List.drop_succ_cons, List.drop_zero, one_ne_zero, pfst_pc, psnd_pc, List.headD_cons]
    by_cases hβ : β = Enc.bv (vs E)
    · subst hβ
      rw [predPC_E E π]
      exact decide_eq_decide.2 (and_congr (rk_eq_bvC E _) ⟨fun h => Ranked.inj h, fun h => h ▸ rfl⟩)
    · have h1 : ¬ rk β = bvC E.encode := fun h => hβ ((rk_eq_bvC E β).1 h)
      simp [h1, Enc.liftB, hβ]
  · show liftBC E.encode (1 :: 1 :: 1 :: 1 :: 0 :: []) = _
    rfl
  · show liftBC E.encode (1 :: 1 :: 1 :: 1 :: 1 :: Enum.pc (rk o) [if b then 1 else 0]) = _
    simp only [liftBC, AllowE.entry, List.getElem?_cons_zero, Option.getD_some, ↓reduceIte,
      List.drop_succ_cons, List.drop_zero, one_ne_zero, pfst_pc, psnd_pc]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_ne_one, condC_E]; rfl
    · simp only [↓reduceIte, condC_E]; rfl


/-! ### Cost -/

section Cost

attribute [local irreducible] srcB lOf in
@[fun_prop] theorem dvCFn {α : Type} [Coded α] {f : α → List Bool} {p : α → ℕ} (hf : Poly f)
    (hp : Poly p) : Poly (fun a => dvC (f a) (p a)) := by
  unfold dvC; simp only [List.getD_eq_getElem?_getD]; fun_prop

@[fun_prop] theorem bitNFn {α : Type} [Coded α] {f : α → Bool} (hf : Poly f) :
    Poly (fun a => bitN (f a)) := by
  unfold bitN
  exact iteP (p := fun a => f a = true) (by simpa using hf) (const 1) (const 0)

attribute [local irreducible] dvC bitN in
@[fun_prop] theorem patCFn {α : Type} [Coded α] {f : α → List Bool} {p : α → ℕ × ℕ × ℕ}
    (hf : Poly f) (hp : Poly p) : Poly (fun a => patC (f a) (p a)) := by
  unfold patC
  exact consFn' (const 1) (consFn' (bitNFn (dvCFn hf (fst.comp hp))) (consFn' (const 1)
    (consFn' (bitNFn (dvCFn hf (fst.comp (snd.comp hp)))) (consFn' (const 1)
      (consFn' (bitNFn (dvCFn hf (snd.comp (snd.comp hp)))) (const []))))))

attribute [local irreducible] patC s0D rsE rpE in
theorem poly_bvC : Poly bvC := by
  unfold bvC
  exact pcFn (consFn' (s0DFn Poly.id) (const []))
    (pcFn (patCFn Poly.id (fst.comp (rsEFn Poly.id (s0DFn Poly.id))))
      (patCFn Poly.id (fst.comp (rpEFn Poly.id (s0DFn Poly.id)))))

attribute [local irreducible] bvC in
@[fun_prop] theorem bvCFn {α : Type} [Coded α] {f : α → List Bool} (hf : Poly f) :
    Poly (fun a => bvC (f a)) := Poly.comp (g := bvC) poly_bvC hf

attribute [local irreducible] srcB cOf tOf kOf wdB in
@[fun_prop] theorem wvCFn {α : Type} [Coded α] {f : α → List Bool} {z : α → List ℕ} (hf : Poly f)
    (hz : Poly z) : Poly (fun a => wvC (f a) (z a)) := by
  unfold wvC
  have hm : Poly (fun a => (z a).map (GF2.enumL (tOf (f a)))) :=
    mapFn (f := fun q : α × ℕ => GF2.enumL (tOf (f q.1)) q.2) (by fun_prop) hz
  fun_prop

attribute [local irreducible] wvC tOf qOf in
@[fun_prop] theorem wvIFn {α : Type} [Coded α] {f : α → List Bool} {z : α → List ℕ} (hf : Poly f)
    (hz : Poly z) : Poly (fun a => wvI (f a) (z a)) := by
  unfold wvI; fun_prop

attribute [local irreducible] wvI qOf kOf onLineD in
theorem poly_rswC : Poly (fun p : List Bool × List ℕ => rswC p.1 p.2) := by
  unfold rswC
  have hm := mapFn (f := fun q : (List Bool × List ℕ) × ℕ =>
      [wvI q.1.1 (onLineD (kOf q.1.1) q.1.2 q.2)]) (by fun_prop)
    (Poly.range.comp (qOfFn fst))
  exact poly_listEnc.comp hm

attribute [local irreducible] outP exC bvC wvI siteD Enum.pc in
theorem poly_condC : Poly (fun p : List Bool × List ℕ => condC p.1 p.2) := by
  unfold condC
  have hO : Poly (fun p : List Bool × List ℕ => outP p.1 p.2
      (Enum.pc (bvC p.1) [wvI p.1 (siteD p.1 (AllowE.entry (psnd (p.2.drop 1)) 0))])) :=
    poly_outP.comp ((fst.pair snd).pair (pcFn (bvCFn fst) (consFn' (by fun_prop) (const []))))
  exact iteP (by fun_prop) hO (by fun_prop)

attribute [local irreducible] patC predsE s0D in
theorem poly_predPC : Poly (fun p : List Bool × ℕ => predPC p.1 p.2) := by
  unfold predPC
  have hP : Poly (fun p : List Bool × ℕ => predsE p.1 (s0D p.1)) :=
    poly_predsE.comp (fst.pair (s0DFn fst))
  fun_prop

attribute [local irreducible] bvC wvI rswC condC predPC pfst psnd digOf kOf AllowE.entry in
/-- **`liftBC` is `Poly`.** -/
theorem poly_liftBC : Poly (fun p : List Bool × List ℕ => liftBC p.1 p.2) := by
  unfold liftBC
  have hrsw : Poly (fun p : List Bool × List ℕ => rswC p.1 (pfst (psnd (p.2.drop 3)))) :=
    poly_rswC.comp (fst.pair
      (show Poly (fun p : List Bool × List ℕ => pfst (psnd (p.2.drop 3))) by fun_prop))
  have hc : Poly (fun p : List Bool × List ℕ => condC p.1 (pfst (p.2.drop 5))) :=
    poly_condC.comp (fst.pair (show Poly (fun p : List Bool × List ℕ => pfst (p.2.drop 5)) by fun_prop))
  have hpp : Poly (fun p : List Bool × List ℕ => predPC p.1 ((pfst (psnd (p.2.drop 4))).headD 0)) :=
    poly_predPC.comp (fst.pair
      (show Poly (fun p : List Bool × List ℕ => (pfst (psnd (p.2.drop 4))).headD 0) by fun_prop))
  fun_prop

end Cost

end Lemmata.PolyhedralPPAD.LiftE
