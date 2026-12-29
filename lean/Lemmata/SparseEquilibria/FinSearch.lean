module

public import Lemmata.SparseEquilibria.FinSerialize

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Final search of the finite decoder on codes

Start with a matrix of rational candidates in the class (2) coordinate order.
Apply the uniform sign decoder to each row and test both compositions of the
End-of-Line circuits. No feasibility or rank test enters the search.
-/

open Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax
open Asm Size
open Superstring.BitCode Superstring.BitCode.Poly Ranked Enum NumE
open Complexity PaperMembership
open SignE ParseGates ShiftE

def checkVertex (p : List Bool × List Bool) : Bool :=
  let l := p.1
  let v := p.2
  let s := evalD (gSD l) (oSD l)
  let t := evalD (gPD l) (oPD l)
  !decide (v = List.replicate (nD l) false) &&
    (!decide (t (s v) = v) || !decide (s (t v) = v))

attribute [local irreducible] gSD gPD nD oSD oPD evalD

theorem poly_checkVertex : Poly checkVertex := by
  unfold checkVertex
  dsimp only
  fun_prop

theorem checkVertex_eq (E : EndOfLine) (v : Fin E.n → Bool) :
    checkVertex (E.encode, List.ofFn v) = decide (E.IsSolution v) := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkVertex, nD_E, gSD_E, oSD_E, gPD_E, oPD_E, evalD_eq,
    ← List.ofFn_const, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, List.ofFn_injective.eq_iff, EndOfLine.IsSolution]

def scanVertices (p : List Bool × List (List Bool)) : List Bool :=
  ((p.2.filter fun v => checkVertex (p.1, v))[0]?).getD (List.replicate (nD p.1) false)

theorem poly_scanVertices : Poly scanVertices := by
  have hf : Poly (fun p : List Bool × List (List Bool) =>
      p.2.filter fun v => checkVertex (p.1, v)) :=
    filterFn (poly_checkVertex.comp ((fst.comp fst).pair snd)) snd
  have h := getDFn [] hf (const 0)
  have he : scanVertices = fun p =>
      let xs := (p.2.filter fun v => checkVertex (p.1, v))
      if decide (xs.length = 0) then List.replicate (nD p.1) false else xs[0]?.getD [] := by
    funext p
    unfold scanVertices
    cases p.2.filter (fun v => checkVertex (p.1, v)) <;> simp
  rw [he]
  exact Poly.ite (Poly.eq.comp ((Poly.length.comp hf).pair (const 0)))
    (replicateFn (poly_nD.comp fst)) h

lemma scanVertices_eq (E : EndOfLine) (vs : List (Fin E.n → Bool)) :
    scanVertices (E.encode, vs.map List.ofFn) =
      List.ofFn ((vs.find? fun v => decide (E.IsSolution v)).getD (fun _ => false)) := by
  induction vs with
  | nil => simp [scanVertices, nD_E]
  | cons v vs ih =>
    unfold scanVertices at ih ⊢
    simp only [List.map_cons, List.filter_cons, checkVertex_eq, List.find?_cons]
    cases he : decide (E.IsSolution v) <;> first | exact ih | rfl

def searchPoints (p : List Bool × List (List QEnt)) : List Bool :=
  scanVertices (p.1, p.2.map fun xs => uDecF (p.1, xs))

theorem poly_searchPoints : Poly searchPoints :=
  poly_scanVertices.comp (fst.pair (mapFn (poly_uDecF.comp ((fst.comp fst).pair snd)) snd))

abbrev HistoryInput := (List Bool × List QEnt) × List ℕ

def runSearch (H : ℕ) (point : HistoryInput → List QEnt) (p : List Bool × List QEnt) :=
  searchPoints (p.1, ((enumHistory H).f p.1).map fun h => point (p, h))

theorem poly_runSearch (H : ℕ) {point : HistoryInput → List QEnt} (hp : Poly point) :
    Poly (runSearch H point) :=
  poly_searchPoints.comp (fst.pair (mapFn hp ((enumHistory H).poly.comp fst)))

variable {H lam : ℕ} (E : FullInput)

/-- One candidate per structural history in the order expected by `uDecF`. -/
def PointSpec (point : HistoryInput → List QEnt) (xs : List QEnt)
    (q : SparseVI.Actions (finN (fullA E) H lam)) : Prop :=
  ∀ h : History (fullA E) H, ptOf (point ((E.encode, xs), historyCode H E h)) (fullA E).n ∘ fullπ E =
    numberedCandidate (actionIndex H lam E) q h

theorem runSearch_eq (E : EndOfLine) {point : HistoryInput → List QEnt} {xs : List QEnt}
    {q : SparseVI.Actions (finN (instF E) H lam)} (hp : PointSpec (H := H) (lam := lam) E point xs q) :
    runSearch H point (E.encode, xs) =
      List.ofFn (orderedResult (actionIndex H lam E) (historyList H E) q) := by
  unfold runSearch searchPoints orderedResult
  rw [← historyList_codes H (FullInput.compiled E), ← scanVertices_eq]
  congr 2
  simp only [List.map_map]
  apply List.map_congr_left
  intro h _
  simp only [Function.comp_apply, decF_eq E _ (prefixF_num E), hp h]

end Lemmata.SparseEquilibria.Exchange
