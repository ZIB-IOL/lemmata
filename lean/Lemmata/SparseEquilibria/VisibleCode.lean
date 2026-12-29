module

public import Lemmata.SparseEquilibria.EquationCode

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Both visible blocks of the letter matrix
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

lemma column_affine {V Λ : Type} [Fintype V] [Fintype Λ] [DecidableEq V]
    {rs : List (SRow V)} (P : LetterMap rs Λ) (l : Λ) (o : Option V) :
    LinearMap.toMatrix' (homP P) l o =
      P.p (fun v => basisVal o (some v)) l - P.p 0 l + basisVal o none * P.p 0 l := by
  have hlin : ∀ z, P.p.linear z = P.p z - P.p 0 := fun z => by
    rw [AffineMap.decomp' P.p]; rfl
  rw [LinearMap.toMatrix'_apply, homP_apply, hlin]
  rfl

variable (H : ℕ)

def letterColumn (F : FullInstance) := LinearMap.toMatrix' (homP (finLetter F H))

lemma column_vis (F : FullInstance) (a : FinVis F H) (o : HomCoord F H) :
    letterColumn H F (.inl a) o =
      finVisL F H a (fun v => basisVal o (some v)) + basisVal o none * finVisC F H a := by
  rw [letterColumn, column_affine]
  simp only [finLetter, mkLetter_vis, map_zero, zero_add, add_sub_cancel_right]

lemma column_slack (F : FullInstance) (a : SlackSlot F H) (o : HomCoord F H) :
    letterColumn H F (.inr (.inl (slotIndex F H a))) o =
      -finγ F H * homV (slotRow F a) o := by
  rw [letterColumn, column_affine, ← dotProduct_single_one (homV _) o, homV_dot]
  simp only [finLetter, mkLetter_slack, slackOf, slotIndex_row, finγ, ← tvalL_apply,
    map_zero, sub_zero, basisVal]
  ring

theorem RealOn.utility (b : Bool) (φ : Table H)
    {I A : Type} [Coded A] {e : I → A} {E : I → FullInput}
    {a : ∀ i, Addr (fullA (E i)).n H} {o : ∀ i, HomCoord (fullA (E i)) H}
    (ho : POn e (fun i => homCode H (E i) (o i)))
    (ha : POn e (fun i => addrCode H (E i) (a i))) :
    RealOn e (fun i => ULin (a i) φ (sideVal (E i) b (o i))) := by
  simp only [ULin_apply, Lift.U]
  apply RealOn.add
  · apply RealOn.sum
    intro k
    apply RealOn.sum
    intro s
    have hh := POn.historyAt ha s (resp φ s) k
    have hk : POn e (fun i => coordCode (E i) (a i k)) := POn.single (POn.addressAt ha k)
    have hc : RealOn e (fun _ => 2 * cS) := RealOn.fixed
      (mul_mem (ofNat_mem ratS 2) (ratS.div_mem (one_mem ratS) (ofNat_mem ratS 256)))
    apply RealOn.choiceFixed _ RealOn.zero
    exact ((RealOn.hitGp b ho hh hk (resp φ s k)).add
      (RealOn.hitGq b ho hh hk)).sub (hc.mul (RealOn.hitHh b ho hh))
  · apply RealOn.sum
    intro s
    exact RealOn.hitRr b ho ha (s, resp φ s) φ

theorem gridVisible (b d : Bool) (φ : Table H) :
    GridOn (addrOrd H)
      (fun F a => letterColumn H (fullA F) (.inl (b,d,a,φ))) := by
  apply GridOn.prove
  intro I A ca e E a o he ha ho
  change POn e (fun i => addrCode H (E i) (a i)) at ha
  have hs := RealOn.scaleCode H he
  have hn := RealOn.atNone ho
  simp only [column_vis]
  cases d
  · exact ((hs.mul (RealOn.ofNat (Fintype.card (Table H)))).mul
      (RealOn.hitLaw b ho ha φ)).add (hn.mul RealOn.zero)
  · exact (hs.neg.mul (RealOn.utility H b φ ho ha)).add
      (hn.mul (hs.mul (RealOn.fixed (capB_rat H))))

theorem gridVis :
    GridOn (visOrder H) (fun F a => letterColumn H (fullA F) (.inl a)) := by
  unfold visOrder
  apply GridOn.fixedLeft
  intro b
  apply GridOn.fixedLeft
  intro d
  apply GridOn.fixedRight
  exact gridVisible H b d

end Lemmata.SparseEquilibria.Exchange
