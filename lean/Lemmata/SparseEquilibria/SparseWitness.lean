module

public import Lemmata.SparseEquilibria.FiniteFormats

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Polynomial witnesses and dependence on the column marginal

One polynomial bounds the combined bit size of all three answer encodings
for every solution to the membership instance. On the hardness side the
decoded vertex depends only on the numerical column marginal, even when
the same marginal is presented with different rational denominators.
-/

open Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange
open Asm SparseVI Superstring.BitCode Superstring.BitCode.Poly Complexity

def readerSize (c t : ℕ) (u : Game × BitString) : ℕ :=
  bitSize (readW c u) + (bitSize (readU t c u) + bitSize (readT c u))

theorem reader_bound (c t : ℕ) :
    ∃ B : Polynomial ℕ, ∀ (g : Game) (E : EndOfLine), E.encode = instanceBytes c g →
      ∀ w : Fin E.n → Bool, readerSize c t (g, List.ofFn w) ≤ B.eval (bitSize g) := by
  have hp := SignE.poly_nD.comp (poly_instanceBytes c)
  have hz : Poly (fun g : Game => (g, List.replicate (SignE.nD (instanceBytes c g)) false)) :=
    Poly.id.pair (ShiftE.replicateFn hp)
  obtain ⟨P,hP⟩ := Poly.output_size hz
  obtain ⟨Q,hQ⟩ := Poly.output_size
    ((poly_readW c).pair ((poly_readU t c).pair (poly_readT c)))
  refine ⟨Q.comp P, fun g E he w => ?_⟩
  have hw : bitSize (g, List.ofFn w) ≤ P.eval (bitSize g) := by
    simpa only [bitSize_prod, bitSize_bools, List.length_ofFn, List.length_replicate,
      ← he, SignE.nD_E] using hP g
  rw [Polynomial.eval_comp]
  apply le_trans _ (eval_mono_nat Q hw)
  simpa only [readerSize, bitSize_prod] using hQ (g,List.ofFn w)

def ShortAnswers (c t : ℕ) : Prop :=
  ∃ B : Polynomial ℕ, ∀ {n : ℕ} {g : Game} {A D : Pay n}, GameOK g A D →
    ∃ (ws : Weighted) (us : Uniform) (xs : List QEnt) (π : Law n),
      bitSize ws + (bitSize us + bitSize xs) ≤ B.eval (bitSize g) ∧
      CE A D π (target c g) ∧ CCE A D π (target c g) ∧
      WeightedOK ws π t ∧ UniformOK us π t ∧ TableOK xs π ∧ NonnegRankLE π t ∧ π.rank ≤ t

theorem short_answers (c : ℕ) {t : ℕ} (ht : 0 < t) : ShortAnswers c t := by
  obtain ⟨B,hB⟩ := reader_bound c t
  refine ⟨B, ?_⟩
  intro n g A D hg
  obtain ⟨E,he,h⟩ := all_formats c ht hg
  obtain ⟨w, hw⟩ := E.exists_solution
  obtain ⟨π,hπ⟩ := h w hw
  exact ⟨_, _, _, π, hB g E he w, hπ⟩

theorem sparse_bounded_complete {t : ℕ} (ht : 0 < t) :
    ∃ c : ℕ, 0 < c ∧ HardFormats c t ∧ ShortAnswers c t ∧
      Poly (instanceBytes c) ∧ Poly (readW c) ∧ Poly (readU t c) ∧ Poly (readT c) ∧
      AllFormats c t := by
  obtain ⟨c,hc,hh,hm⟩ := sparse_completeness ht
  exact ⟨c,hc,hh,short_answers c ht,hm⟩

variable {H lam : ℕ} {point : HistoryInput → List QEnt}

theorem decodeTable_marginal
    (hp : ∀ (E : EndOfLine) (ys : List QEnt) (q : Actions (finN (instF E) H lam)),
      VectorOK ys q → PointSpec (H := H) (lam := lam) E point ys q)
    (E : EndOfLine) {xs : List QEnt} {π : Law (finN (instF E) H lam)}
    (hx : TableOK xs π) (hj : SparseVI.Joint π) :
    decodeTable H lam point (E.encode,xs) =
      List.ofFn (orderedResult (actionIndex H lam E) (historyList H E) (colMarg π)) := by
  unfold decodeTable
  rw [actionCount_eq H lam (FullInput.compiled E)]
  exact runSearch_eq E (hp E _ _ (columnList_ok hx hj))

theorem marginal_hardness {t : ℕ} (ht : 0 < t) :
    ∃ H lam c : ℕ, 0 < H ∧ 0 < lam ∧ 0 < c ∧
      ∃ (build : List Bool → Game) (decode : List Bool × List QEnt → List Bool),
      Poly build ∧ Poly decode ∧ ∀ E : EndOfLine,
        let A := numberedA (actionIndex H lam E) (instF_pos E)
        let B := numberedB (actionIndex H lam E) (instF_pos E)
        GameOK (build E.encode) A B ∧
        ∀ (π : Law (finN (instF E) H lam)), CCE A B π (target c (build E.encode)) →
          π.rank ≤ t → ∀ ys, VectorOK ys (colMarg π) → solvesCode E (decode (E.encode,ys)) := by
  obtain ⟨H,lam,c,hH,hl,hc,hg,hs⟩ := gameFrom_sound ht
  obtain ⟨d,pd,ed⟩ := uniformData H lam
  obtain ⟨p,pp,ep⟩ := pointProgram pd ed
  refine ⟨H,lam,c,hH,hl,hc,_,_,hg.comp (Poly.id.pair pd),poly_runSearch H pp,fun E => ?_⟩
  obtain ⟨hok,hw⟩ := hs E _ (ed E)
  exact ⟨hok, fun π he hr ys hy => hw π he hr p ys (ep E ys _ hy)⟩

end Lemmata.SparseEquilibria.Exchange
