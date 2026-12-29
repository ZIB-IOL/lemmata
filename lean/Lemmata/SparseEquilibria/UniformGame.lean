module

public import Lemmata.SparseEquilibria.DenseCode
public import Lemmata.SparseEquilibria.EqSlot
public import Lemmata.SparseEquilibria.FamilyWeight
public import Lemmata.SparseEquilibria.PointCode

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Assembling the finite reduction from the two homogeneous entry programs

The dimensions, row enumeration, fraction conversion, interaction scale,
projector algorithm, payoff tables and decoder are all supplied here.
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
open OutF
open PDDec AllowE
open Matrix

set_option synthInstance.maxSize 4000

variable (H : ℕ)

def EquationEntries : Prop :=
  RealOn (gridCode (equationCode H) (homCode H))
    (fun p => homV (equationRow H (fullA p.1) p.2.1) p.2.2)

def LetterEntries : Prop :=
  RealOn (gridCode (letterCode H) (homCode H))
    (fun p => LinearMap.toMatrix' (homP (finLetter (fullA p.1) H)) p.2.1 p.2.2)

def equationCount (l : List Bool) := ((enumBothEq H).f l).length

theorem poly_equationCount : Poly (equationCount H) := Poly.length.comp (enumBothEq H).poly

variable {H}

lemma equationCount_eq (H : ℕ) (E : FullInput) :
    equationCount H E.encode = Fintype.card (BothEq (fullA E) H) :=
  (equationSpec H E).card.symm

lemma tables_of_entries {F : FullInput}
    {L : Matrix (Fin (Fintype.card (BothEq (fullA F) H)))
      (Fin (Fintype.card (HomCoord (fullA F) H))) ℚ}
    {B : Matrix (Fin (Fintype.card (FinAlph (fullA F) H)))
      (Fin (Fintype.card (HomCoord (fullA F) H))) ℚ}
    (hL : ∀ x : Fin (Fintype.card (HomCoord (fullA F) H)) → ℝ,
      (L.map Rat.cast *ᵥ x) ∘ listingIndex _ _ (equationSpec H F) =
        fun a => homV (equationRow H (fullA F) a) ⬝ᵥ (x ∘ homIndex H F))
    (hB : ∀ x : Fin (Fintype.card (HomCoord (fullA F) H)) → ℝ,
      (B.map Rat.cast *ᵥ x) ∘ letterIndex H F =
        fun a => LinearMap.toMatrix' (homP (finLetter (fullA F) H)) a ⬝ᵥ (x ∘ homIndex H F)) :
    LetterTables (finLetter (fullA F) H) (homIndex H F) (letterIndex H F) L B := by
  constructor
  · intro x
    rw [← equation_kernel H (fullA F)]
    have he := hL x
    constructor
    · intro hz a
      rw [hz] at he
      exact (congrFun he a).symm
    · intro hz
      ext i
      obtain ⟨a, rfl⟩ := (listingIndex _ _ (equationSpec H F)).surjective i
      exact (congrFun he a).trans (hz a)
  · intro x
    exact (hB x).trans (LinearMap.toMatrix'_mulVec _ _)

theorem dataProgram (lam : ℕ) (hL : EquationEntries H) (hB : LetterEntries H) :
    ∃ data : List Bool → LetterData, Poly data ∧ ∀ E : FullInput, DataSpec H lam E (data E.encode) := by
  obtain ⟨l, pl, el⟩ := denseProgram (z := fun E a => homV (equationRow H (fullA E) a))
    (enumBothEq H).poly (enumHomVar H).poly (equationSpec H) (homSpec H) hL
  obtain ⟨b, pb, eb⟩ := denseProgram (z := fun E =>
    LinearMap.toMatrix' (homP (finLetter (fullA E) H)))
    (enumLetter H).poly (enumHomVar H).poly (letterSpec H) (homSpec H) hB
  obtain ⟨u, pu, eu⟩ := scaleProgram H lam
  refine ⟨_, (poly_equationCount H).pair (pl.pair (pb.pair pu)), fun E => ⟨?_, eu E⟩⟩
  dsimp only
  rw [equationCount_eq]
  obtain ⟨L, hl, hL⟩ := el E
  obtain ⟨B, hb, hB⟩ := eb E
  exact ⟨L, B, hl, hb, tables_of_entries hL hB⟩

theorem finite_from_entries {T : ℕ} (hT : 0 < T) :
    ∃ H lam c : ℕ, 0 < H ∧ 0 < lam ∧ 0 < c ∧
      (EquationEntries H → LetterEntries H →
      ∃ (build : List Bool → SparseVI.Game) (decode : List Bool × List QEnt → List Bool),
      Poly build ∧ Poly decode ∧ ∀ E : EndOfLine,
        let A := numberedA (actionIndex H lam E) (instF_pos E)
        let B := numberedB (actionIndex H lam E) (instF_pos E)
        SparseVI.GameOK (build E.encode) A B ∧
          ∀ (xs : List QEnt) (w : SparseVI.Law (finN (instF E) H lam)),
          SparseVI.TableOK xs w → SparseVI.CCE A B w (SparseVI.target c (build E.encode)) →
          w.rank ≤ T → ∃ v, E.IsSolution v ∧ decode (E.encode, xs) = List.ofFn v) := by
  obtain ⟨H, lam, c, hH, hl, hc, h⟩ := finite_code_composition hT
  refine ⟨H, lam, c, hH, hl, hc, fun hL hB => ?_⟩
  obtain ⟨d, pd, ed⟩ := dataProgram lam hL hB
  obtain ⟨u, pu, eu⟩ := pointProgram pd ed
  exact ⟨_, _, h d u pd pu (fun E => ed E) (fun E => eu E)⟩

end Lemmata.SparseEquilibria.Exchange
