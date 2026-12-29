module

public import Lemmata.PolyhedralPPAD.Complexity.SignE
public import Lemmata.PolyhedralPPAD.Complexity.NQCost

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The cost of the code-word signs and of `N(r,x)` from `E.encode`

Every function of `Complexity/SignE.lean` is `Poly` on all inputs:

* `wiresD` (a fold of one gate step: append one bit, size additive), `evalD`, `tvL`;
* `List.findIdx id` (a fold carrying a flag and a counter), hence `j0D`, `ocD`, `s0D`;
* `srcB`, `rhoIdx`, `sucB` (with `rsE`, `editB`), `sgC` (with `wdB`, `idxL`, `sgnB`), `sgL`;
* **`nqE`** (`poly_nqE`), from `NQE.nqMFn`.
-/

namespace Lemmata.PolyhedralPPAD.SignE

open Lookup Coding LG Asm Ranked EnumLk Complexity ParseEOL Params GraphData AllowE Enum
open EnumLkE LenE ShiftE TermE ParseGates
open Superstring.BitCode Superstring.BitCode.Poly IntPoly

/-! ### Circuits -/

theorem bitSize_snoc (w : List Bool) (b : Bool) : bitSize (w ++ [b]) = bitSize w + 2 := by
  have h := bitSize_append w [b]
  have h1 : bitSize [b] = 3 := rfl
  omega

theorem poly_gStep : Poly (fun p : List Bool × (ℕ × ℕ × ℕ) => ParseGates.wStep p.1 p.2) := by
  unfold ParseGates.wStep ParseGates.gEval
  simp only [List.getD_eq_getElem?_getD]
  fun_prop

theorem poly_wiresD : Poly (fun p : List (ℕ × ℕ × ℕ) × List Bool => wiresD p.1 p.2) := by
  unfold wiresD
  exact foldl_additive (f := ParseGates.wStep) poly_gStep 2 (by
    intro w c
    unfold ParseGates.wStep
    rw [bitSize_snoc]
    simp)

@[fun_prop] theorem wiresDFn {α : Type} [Coded α] {g : α → List (ℕ × ℕ × ℕ)} {x : α → List Bool}
    (hg : Poly g) (hx : Poly x) : Poly (fun a => wiresD (g a) (x a)) :=
  poly_wiresD.comp (hg.pair hx)

attribute [local irreducible] wiresD in
@[fun_prop] theorem evalDFn {α : Type} [Coded α] {g : α → List (ℕ × ℕ × ℕ)} {o : α → List ℕ}
    {x : α → List Bool} (hg : Poly g) (ho : Poly o) (hx : Poly x) :
    Poly (fun a => evalD (g a) (o a) (x a)) := by
  unfold evalD
  simp only [List.getD_eq_getElem?_getD]
  exact mapFn (f := fun q : α × ℕ => (wiresD (g q.1) (x q.1))[q.2]?.getD false) (by fun_prop) ho

attribute [local irreducible] wiresD evalD in
@[fun_prop] theorem tvLFn {α : Type} [Coded α] {g : α → List (ℕ × ℕ × ℕ)} {o : α → List ℕ}
    {x : α → List Bool} (hg : Poly g) (ho : Poly o) (hx : Poly x) :
    Poly (fun a => tvL (g a) (o a) (x a)) := by
  unfold tvL; fun_prop

/-! ### The first true index -/

/-- One step of the search for the first `true`: a found-flag and a counter. -/
def fiStep (s : Bool × ℕ) (x : Bool) : Bool × ℕ :=
  if s.1 then s else if x then (true, s.2) else (false, s.2 + 1)

lemma foldl_fiStep_true (l : List Bool) (c : ℕ) : l.foldl fiStep (true, c) = (true, c) := by
  induction l with
  | nil => rfl
  | cons x l ih => simpa [fiStep] using ih

lemma foldl_fiStep (l : List Bool) (c : ℕ) : (l.foldl fiStep (false, c)).2 = c + l.findIdx id := by
  induction l generalizing c with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, List.findIdx_cons]
    cases x
    · simp only [fiStep, Bool.false_eq_true, ↓reduceIte, ih, id_eq]; omega
    · simp [fiStep, foldl_fiStep_true]

theorem poly_findIdx : Poly (fun l : List Bool => l.findIdx id) := by
  have hs : Poly (fun p : (Bool × ℕ) × Bool => fiStep p.1 p.2) := by
    unfold fiStep; fun_prop
  have hf := foldl_additive (f := fiStep) hs 1 (by
    intro s x
    rcases s with ⟨f, c⟩
    unfold fiStep
    cases f <;> cases x <;> simp [bitSize])
  convert snd.comp (hf.comp (id.pair (const (false, 0)))) using 1
  funext l
  simp [foldl_fiStep]

/-! ### The decoded data and the source -/

theorem poly_nD : Poly nD := fst.comp (fst.comp poly_decE)
theorem poly_gSD : Poly gSD := fst.comp (snd.comp (fst.comp poly_decE))
theorem poly_oSD : Poly oSD := fst.comp (snd.comp (snd.comp (fst.comp poly_decE)))
theorem poly_gPD : Poly gPD := fst.comp (snd.comp (snd.comp poly_decE))
theorem poly_oPD : Poly oPD := fst.comp (snd.comp (snd.comp (snd.comp poly_decE)))

@[fun_prop] theorem nDFn {α : Type} [Coded α] {f : α → List Bool} (hf : Poly f) :
    Poly (fun a => nD (f a)) :=
  Poly.comp (g := nD) poly_nD hf
@[fun_prop] theorem gSDFn {α : Type} [Coded α] {f : α → List Bool} (hf : Poly f) :
    Poly (fun a => gSD (f a)) :=
  Poly.comp (g := gSD) poly_gSD hf
@[fun_prop] theorem oSDFn {α : Type} [Coded α] {f : α → List Bool} (hf : Poly f) :
    Poly (fun a => oSD (f a)) :=
  Poly.comp (g := oSD) poly_oSD hf
@[fun_prop] theorem gPDFn {α : Type} [Coded α] {f : α → List Bool} (hf : Poly f) :
    Poly (fun a => gPD (f a)) :=
  Poly.comp (g := gPD) poly_gPD hf
@[fun_prop] theorem oPDFn {α : Type} [Coded α] {f : α → List Bool} (hf : Poly f) :
    Poly (fun a => oPD (f a)) :=
  Poly.comp (g := oPD) poly_oPD hf

attribute [local irreducible] nD gSD oSD evalD in
theorem poly_j0D : Poly j0D := by
  unfold j0D
  exact poly_findIdx.comp (evalDFn poly_gSD poly_oSD (replicateFn poly_nD))

attribute [local irreducible] j0D in
@[fun_prop] theorem j0DFn {α : Type} [Coded α] {f : α → List Bool} (hf : Poly f) :
    Poly (fun a => j0D (f a)) :=
  Poly.comp (g := j0D) poly_j0D hf

attribute [local irreducible] nD gSD gPD j0D in
@[fun_prop] theorem ocDFn {α : Type} [Coded α] {f : α → List Bool} (hf : Poly f) :
    Poly (fun a => ocD (f a)) := by unfold ocD; fun_prop

attribute [local irreducible] nD gSD gPD ocD lOf in
@[fun_prop] theorem s0DFn {α : Type} [Coded α] {f : α → List Bool} (hf : Poly f) :
    Poly (fun a => s0D (f a)) := by unfold s0D; fun_prop

attribute [local irreducible] nD gSD oSD gPD oPD ocD s0D lOf tvL in
/-- **The source bits are `Poly`.** -/
theorem poly_srcB : Poly srcB := by
  unfold srcB
  simp only [List.getD_eq_getElem?_getD]
  have h1 := mapFn (f := fun q : List Bool × ℕ => decide (q.2 + 1 ≤ s0D q.1)) (by fun_prop)
    (Poly.range.comp (Poly.sub.comp ((lOfFn id).pair (const 1))))
  have h3 := mapFn (f := fun q : List Bool × ℕ => if q.2 < ocD q.1 then
      (tvL (gSD q.1) (oSD q.1) (List.replicate (nD q.1) false))[q.2]?.getD false else false)
    (by fun_prop) (Poly.range.comp (show Poly (fun l : List Bool => nD l + (gSD l).length + nD l)
      by fun_prop))
  exact Poly.append.comp ((Poly.append.comp ((Poly.append.comp (h1.pair (replicateFn poly_nD))).pair
    h3)).pair (tvLFn poly_gPD poly_oPD (replicateFn poly_nD)))

attribute [local irreducible] srcB in
@[fun_prop] theorem srcBFn {α : Type} [Coded α] {f : α → List Bool} (hf : Poly f) :
    Poly (fun a => srcB (f a)) :=
  Poly.comp (g := srcB) poly_srcB hf

/-! ### The successor -/

@[fun_prop] theorem rhoIdxFn {α : Type} [Coded α] {s : α → List Bool} {L : α → ℕ}
    {a : α → ℕ × ℕ × ℕ} (hs : Poly s) (hL : Poly L) (ha : Poly a) :
    Poly (fun c => rhoIdx (s c) (L c) (a c)) := by
  unfold rhoIdx
  simp only [List.getD_eq_getElem?_getD]
  fun_prop

@[fun_prop] theorem editBFn {α : Type} [Coded α] {L s pos k : α → ℕ} {fwd v : α → Bool}
    (hL : Poly L) (hs : Poly s) (hf : Poly fwd) (hp : Poly pos) (hv : Poly v) (hk : Poly k) :
    Poly (fun a => editB (L a) (s a) (fwd a) (pos a) (v a) (k a)) :=
  Poly.comp (g := fun p : (ℕ × ℕ × Bool × ℕ × Bool) × ℕ =>
    editB p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2) poly_editB
    ((hL.pair (hs.pair (hf.pair (hp.pair hv)))).pair hk)

attribute [local irreducible] srcB s0D lOf rsE editB rhoIdx nBOf in
/-- **The successor bits are `Poly`.** -/
theorem poly_sucB : Poly sucB := by
  unfold sucB
  simp only [List.getD_eq_getElem?_getD]
  exact mapFn (f := fun q : List Bool × ℕ => xor ((srcB q.1)[q.2]?.getD false)
    (editB (lOf q.1) (s0D q.1) true (rsE q.1 (s0D q.1)).2.1
      ((rsE q.1 (s0D q.1)).2.2.1[rhoIdx (srcB q.1) (lOf q.1) (rsE q.1 (s0D q.1)).1]?.getD false)
      q.2)) (by fun_prop) (Poly.range.comp (nBOfFn Poly.id))

attribute [local irreducible] sucB in
@[fun_prop] theorem sucBFn {α : Type} [Coded α] {f : α → List Bool} (hf : Poly f) :
    Poly (fun a => sucB (f a)) :=
  Poly.comp (g := sucB) poly_sucB hf

/-! ### The signs -/

attribute [local irreducible] sgnB idxL wdB siteD tOf qOf cOf kOf GF2.enumL in
theorem poly_sgC : Poly (fun p : (List Bool × List Bool) × ℕ => sgC p.1.1 p.1.2 p.2) := by
  unfold sgC
  have hz := mapFn (f := fun q : ((List Bool × List Bool) × ℕ) × ℕ => GF2.enumL (tOf q.1.1.1) q.2)
    (by fun_prop) (siteDFn (fst.comp fst) snd)
  have hw := wdBFn (cOfFn (fst.comp fst)) (tOfFn (fst.comp fst)) (kOfFn (fst.comp fst))
    (snd.comp fst) hz
  exact Poly.ite (sgnBFn (tOfFn (fst.comp fst)) (idxLFn (tOfFn (fst.comp fst))
    (qOfFn (fst.comp fst)) hw) (Poly.mod.comp (snd.pair (qOfFn (fst.comp fst))))) (const 1)
    (const (-1))

attribute [local irreducible] sgC in
@[fun_prop] theorem sgCFn {α : Type} [Coded α] {l b : α → List Bool} {i : α → ℕ} (hl : Poly l)
    (hb : Poly b) (hi : Poly i) : Poly (fun a => sgC (l a) (b a) (i a)) :=
  Poly.comp (g := fun p : (List Bool × List Bool) × ℕ => sgC p.1.1 p.1.2 p.2) poly_sgC
    ((hl.pair hb).pair hi)

attribute [local irreducible] sgC mOf in
@[fun_prop] theorem sgLFn {α : Type} [Coded α] {l b : α → List Bool} (hl : Poly l) (hb : Poly b) :
    Poly (fun a => sgL (l a) (b a)) := by
  unfold sgL
  exact mapFn (f := fun q : α × ℕ => sgC (l q.1) (b q.1) q.2) (by fun_prop)
    (Poly.range.comp (poly_mOf.comp hl))

/-! ### `N(r, x)` from `E.encode` -/

attribute [local irreducible] NQE.nqM sgL srcB sucB mOf in
/-- **`N(r, x)` from `E.encode` and the codes is `Poly`**, on all inputs. -/
theorem poly_nqE : Poly (fun p : List Bool × List ℕ × List ℕ => nqE p.1 p.2.1 p.2.2) := by
  unfold nqE
  exact NQE.nqMFn (poly_mOf.comp fst) (sgLFn fst (srcBFn fst)) (sgLFn fst (sucBFn fst))
    (fst.comp snd) (snd.comp snd)

attribute [local irreducible] nqE in
@[fun_prop] theorem nqEFn {α : Type} [Coded α] {l : α → List Bool} {r x : α → List ℕ}
    (hl : Poly l) (hr : Poly r) (hx : Poly x) : Poly (fun a => nqE (l a) (r a) (x a)) :=
  Poly.comp (g := fun p : List Bool × List ℕ × List ℕ => nqE p.1 p.2.1 p.2.2) poly_nqE
    (hl.pair (hr.pair hx))

end Lemmata.PolyhedralPPAD.SignE
