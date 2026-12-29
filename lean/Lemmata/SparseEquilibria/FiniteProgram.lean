module

public import Lemmata.SparseEquilibria.VisibleCode
public import Lemmata.SparseEquilibria.SlackCode

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The residual letter and the complete homogeneous input

A homogeneous column has total mass given by its constant coordinate.
Subtract the visible and slack entries in their enumerated orders.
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

set_option synthInstance.maxSize 4000

variable (H : ℕ)

theorem gridSlackColumn :
    GridOn (slackOrder H) (fun F a =>
      letterColumn H (fullA F) (.inr (.inl (slotIndex (fullA F) H a)))) := by
  let d := entryInput H (slackOrder H)
  have he : POn d (fun p => p.1.encode) := (POn.input d).fst
  have hg := (gammaProgram H).pull (fun p : Σ F, SlackSlot (fullA F) H × HomCoord (fullA F) H =>
    p.1) he
  have hs : RealOn d (fun p => homV (slotRow (fullA p.1) p.2.1) p.2.2) := gridSlack H
  exact (hg.neg.mul hs).congr fun p => (column_slack H _ _ _).symm

lemma letterColumn_sum (F : FullInstance) (o : HomCoord F H) :
    ∑ a, letterColumn H F a o = basisVal o none := by
  simp only [letterColumn, column_affine, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, (finLetter F H).mass, sub_self, zero_add, mul_one]

lemma column_last (F : FullInstance) (o : HomCoord F H) (t : Unit) :
    letterColumn H F (.inr (.inr t)) o =
      basisVal o none - (∑ a, letterColumn H F (.inl a) o) -
        ∑ a, letterColumn H F (.inr (.inl (slotIndex F H a))) o := by
  have hm := letterColumn_sum H F o
  simp only [Fintype.sum_sum_type, Fintype.sum_unique] at hm
  rw [Equiv.sum_comp (slotIndex F H) (fun j => letterColumn H F (.inr (.inl j)) o)]
  cases t
  rw [← hm]
  change _ = _ + (_ + letterColumn H F (.inr (.inr ())) o) - _ - _
  abel

theorem GridOn.total {X : FullInput → Type} [∀ F, Fintype (X F)] [∀ F, Ranked (X F)]
    {u : ∀ F, Equiv.Perm (X F)} {z : ∀ F, X F → HomCoord (fullA F) H → ℝ}
    (l : UEnum FullInput.encode X) (hz : GridOn u z)
    {I A : Type} [Coded A] {e : I → A} {E : I → FullInput}
    {o : ∀ i, HomCoord (fullA (E i)) H}
    (he : POn e (fun i => (E i).encode)) (ho : POn e (fun i => homCode H (E i) (o i))) :
    RealOn e (fun i => ∑ a, z (E i) a (o i)) := by
  let c := fun i a => rk (u (E i) a)
  refine RealOn.enumSum (z := fun i a => z (E i) a (o i)) (c := c) (he.comp l.poly)
    (fun i => order_spec (u (E i)) (l.nodup _) (l.mem _)) ?_
  exact RealOn.pull (I := Σ F, X F × HomCoord (fullA F) H) (J := Σ i, X (E i))
    (e := entryInput H u) (d := inputWith e c) (x := fun p => z p.1 p.2.1 p.2.2) hz
    (fun p => ⟨E p.1, p.2, o p.1⟩) ((POn.base c he).pair ((POn.arg e c).pair (POn.base c ho)))

theorem gridLast :
    GridOn (fun _ => Equiv.refl Unit)
      (fun F t => letterColumn H (fullA F) (.inr (.inr t))) := by
  apply GridOn.prove
  intro I A ca e E t o he _ ho
  have hv := GridOn.total H (enumVis H) (gridVis H) he ho
  have hs := GridOn.total H (enumSlackSlot H) (gridSlackColumn H) he ho
  exact (((RealOn.atNone ho).sub hv).sub hs).congr fun i => (column_last H _ _ (t i)).symm

def slotOrder (F : FullInput) : Equiv.Perm (SlotLetter (fullA F) H) :=
  Equiv.sumCongr (visOrder H F) (Equiv.sumCongr (slackOrder H F) (Equiv.refl Unit))

theorem gridLetter :
    GridOn (slotOrder H) (fun F t =>
      letterColumn H (fullA F) (slotLetterEquiv H (fullA F) t)) := by
  unfold slotOrder
  apply GridOn.sumType
  · exact gridVis H
  apply GridOn.sumType
  · exact gridSlackColumn H
  · exact gridLast H

theorem letterEntries : LetterEntries H := by
  obtain ⟨g, hg, eg⟩ := gridLetter H
  refine ⟨g, hg, ?_⟩
  rintro ⟨F, a, o⟩
  have h := eg ⟨F, (slotLetterEquiv H (fullA F)).symm a, o⟩
  dsimp only at h
  rw [Equiv.apply_symm_apply] at h
  exact h

theorem uniformData (lam : ℕ) :
    ∃ data : List Bool → LetterData, Poly data ∧ ∀ E : FullInput, DataSpec H lam E (data E.encode) :=
  dataProgram lam (equationEntries H) (letterEntries H)

/-- The finite game constructor and decoder, with the exponent measured against
the bit size of the serialized game and ordinary real rank on the joint law. -/
theorem finite_uniform_reduction {T : ℕ} (hT : 0 < T) :
    ∃ H lam c : ℕ, 0 < H ∧ 0 < lam ∧ 0 < c ∧
      ∃ (build : List Bool → SparseVI.Game) (decode : List Bool × List QEnt → List Bool),
      Poly build ∧ Poly decode ∧ ∀ E : EndOfLine,
        let A := numberedA (actionIndex H lam E) (instF_pos E)
        let B := numberedB (actionIndex H lam E) (instF_pos E)
        SparseVI.GameOK (build E.encode) A B ∧
          ∀ (xs : List QEnt) (w : SparseVI.Law (finN (instF E) H lam)),
          SparseVI.TableOK xs w → SparseVI.CCE A B w (SparseVI.target c (build E.encode)) →
          w.rank ≤ T → ∃ v, E.IsSolution v ∧ decode (E.encode, xs) = List.ofFn v := by
  obtain ⟨H, lam, c, hH, hl, hc, h⟩ := finite_from_entries hT
  exact ⟨H, lam, c, hH, hl, hc, h (equationEntries H) (letterEntries H)⟩

end Lemmata.SparseEquilibria.Exchange
