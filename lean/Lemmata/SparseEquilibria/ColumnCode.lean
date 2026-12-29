module

public import Lemmata.SparseEquilibria.GameCode

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Column marginal and composition on codes

Clear the denominators of the answer table once. The column numerator is a
binary sum over the rows. The remaining interfaces are the homogeneous game
data on the input side and one candidate vector per history on the answer side.
-/

open Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD Lemmata.PolyhedralPPAD.Exact
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax
open Asm Size
open Superstring.BitCode Superstring.BitCode.Poly Ranked Enum NumE
open Complexity PaperMembership
open PDDec

variable {n : ℕ}

def columnNum (n : ℕ) (xs : List QEnt) (j : ℕ) : Word :=
  wsum ((List.range n).map fun i => clearW xs (i*n+j))

def columnList (n : ℕ) (xs : List QEnt) : List QEnt :=
  (List.range n).map fun j => fracW (columnNum n xs j) (denomProd xs, [])

lemma columnNum_ok {xs : List QEnt} {w : SparseVI.Law n} (hx : SparseVI.TableOK xs w)
    (j : Fin n) : Represents (columnNum n xs j.val, (denomProd xs, [])) (SparseVI.colMarg w j) := by
  obtain ⟨Q, hq, hw⟩ := hx
  have hd : PDDec.val (denomProd xs, []) = (den xs : ℤ) := by
    simp [PDDec.val, denomProd_ok]
  have hp := den_pos hq.2.1
  simp only [Represents, hd, columnNum, val_range, Int.cast_sum, Int.cast_natCast]
  refine ⟨by exact_mod_cast hp, (div_eq_iff (by positivity : (den xs : ℝ) ≠ 0)).mpr ?_⟩
  rw [mul_comm, SparseVI.colMarg, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← hw i j]
  exact liftZ_scale hq i j

theorem columnList_ok {xs : List QEnt} {w : SparseVI.Law n} (hx : SparseVI.TableOK xs w)
    (hw : SparseVI.Joint w) : SparseVI.VectorOK (columnList n xs) (SparseVI.colMarg w) := by
  have h (j : Fin n) := (columnNum_ok hx j).pack (sum_nonneg fun i _ => hw.1 i j)
  refine ⟨by simp [columnList], ?_, ?_⟩
  · intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    exact (h ⟨j, List.mem_range.mp hj⟩).1
  · funext j
    simp only [ptOf, Complexity.entry, columnList, List.getElem?_map, List.getElem?_range,
      j.isLt, Option.map_some, Option.getD_some]
    exact (h j).2

variable {α : Type} [Coded α] {m : α → ℕ} {xs : α → List QEnt}

@[fun_prop] theorem poly_columnNum {j : α → ℕ} (hm : Poly m) (hx : Poly xs) (hj : Poly j) :
    Poly (fun q => columnNum (m q) (xs q) (j q)) :=
  poly_rangesum (f := fun q i => clearW (xs q) (i * m q + j q)) hm (by fun_prop)

@[fun_prop] theorem poly_columnList (hm : Poly m) (hx : Poly xs) :
    Poly (fun q => columnList (m q) (xs q)) :=
  mapFn (poly_fracW (poly_columnNum (hm.comp fst) (hx.comp fst) snd)
    ((poly_denomProd.comp (hx.comp fst)).pair (const []))) (Poly.range.comp hm)

variable (H lam : ℕ)

def decodeTable (point : HistoryInput → List QEnt) (p : List Bool × List QEnt) :=
  runSearch H point (p.1, columnList (actionCount H lam p.1) p.2)

theorem poly_decodeTable {point : HistoryInput → List QEnt} (hp : Poly point) :
    Poly (decodeTable H lam point) :=
  (poly_runSearch H hp).comp (fst.pair (poly_columnList ((poly_actionCount H lam).comp fst) snd))

/-- The two remaining code interfaces for the ordinary-rank CCE reduction.
All other steps, including the tolerance for the actual output, are uniform. -/
theorem finite_code_composition {T : ℕ} (hT : 0 < T) :
    ∃ H lam c : ℕ, 0 < H ∧ 0 < lam ∧ 0 < c ∧
      ∀ (data : List Bool → LetterData) (point : HistoryInput → List QEnt),
      Poly data → Poly point →
      (∀ E : EndOfLine, DataSpec H lam E (data E.encode)) →
      (∀ (E : EndOfLine) (ys : List QEnt) (q : SparseVI.Actions (finN (instF E) H lam)),
        SparseVI.VectorOK ys q → PointSpec (H := H) (lam := lam) E point ys q) →
      let build := fun l => gameFrom H lam (l, data l)
      Poly build ∧ Poly (decodeTable H lam point) ∧ ∀ E : EndOfLine,
        let A := numberedA (actionIndex H lam E) (instF_pos E)
        let B := numberedB (actionIndex H lam E) (instF_pos E)
        SparseVI.GameOK (build E.encode) A B ∧
          ∀ (xs : List QEnt) (w : SparseVI.Law (finN (instF E) H lam)),
          SparseVI.TableOK xs w → SparseVI.CCE A B w (SparseVI.target c (build E.encode)) →
          w.rank ≤ T → ∃ v, E.IsSolution v ∧ decodeTable H lam point (E.encode, xs) = List.ofFn v := by
  obtain ⟨H, lam, c, hH, hl, hc, hg, hs⟩ := gameFrom_sound hT
  refine ⟨H, lam, c, hH, hl, hc, fun data point hd hp hd' hp' =>
    ⟨hg.comp (Poly.id.pair hd), poly_decodeTable H lam hp, fun E => ?_⟩⟩
  obtain ⟨hok, h⟩ := hs E _ (hd' E)
  refine ⟨hok, fun xs w hx hw hr => ?_⟩
  have hv := columnList_ok hx hw.1
  obtain ⟨v, hsol, he⟩ := h w hw hr point _ (hp' E _ _ hv)
  exact ⟨v, hsol, by unfold decodeTable; rw [actionCount_eq H lam (FullInput.compiled E)]; exact he⟩

end Lemmata.SparseEquilibria.Exchange
