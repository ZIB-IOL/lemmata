module

public import Lemmata.SparseEquilibria.GridOn

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The polynomial program for every homogeneous equation entry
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

variable (H : ℕ) (b : Bool)

def addrOrd (H : ℕ) (F : FullInput) := ordAddr H (fullπ F)
def histOrd (H : ℕ) (F : FullInput) := ordHist H (fullπ F)

theorem gridLaw :
    GridOn (addrOrd H) (fun F a => rowVal F b (lawSumR a)) := by
  apply GridOn.prove
  intro I A ca e E a o _ ha ho
  change POn e (fun i => addrCode H (E i) (a i)) at ha
  simp only [rowVal_eq, lawSumR, eqRow, tval_sumT]
  apply RealOn.sub _ (RealOn.one.mul (RealOn.atNone ho))
  apply RealOn.sum
  intro θ
  exact RealOn.one.mul (RealOn.hitLaw b ho ha θ)

theorem gridReach (s r : Signs H) (k : Fin H) :
    GridOn (addrOrd H) (fun F a => rowVal F b (reachR (a,s,r,k))) := by
  apply GridOn.prove
  intro I A ca e E a o _ ha ho
  change POn e (fun i => addrCode H (E i) (a i)) at ha
  simp only [rowVal_eq, reachR, reachT, eqRow, tval_append, tval_sumT, tval_cons, tval_nil]
  apply RealOn.sub _ (RealOn.zero.mul (RealOn.atNone ho))
  apply RealOn.add _ ((RealOn.one.neg.mul (RealOn.hitAv b ho (POn.historyAt ha s r k))).add RealOn.zero)
  apply RealOn.sum
  intro θ
  exact (RealOn.choiceFixed RealOn.one RealOn.zero).mul (RealOn.hitLaw b ho ha θ)

theorem gridPlus (s r : Signs H) (k : Fin H) :
    GridOn (addrOrd H) (fun F a => rowVal F b (plusR (sideMap b (fullA F)) (a,s,r,k))) := by
  apply GridOn.prove
  intro I A ca e E a o he ha ho
  change POn e (fun i => addrCode H (E i) (a i)) at ha
  have hh := POn.historyAt ha s r k
  have hk : POn e (fun i => coordCode (E i) (a i k)) := POn.single (POn.addressAt ha k)
  have h2 : RealOn e (fun _ => 2) := RealOn.fixed (ofNat_mem ratS 2)
  simp only [rowVal_eq, plusR, eqRow, tval_append, tval_sumT, tval_cons, tval_nil]
  apply RealOn.sub _ (RealOn.zero.mul (RealOn.atNone ho))
  apply RealOn.add _ (RealOn.xMatch b he ho hh hk)
  apply RealOn.add _
    (((RealOn.one.div h2).neg.mul (RealOn.hitAv b ho hh)).add RealOn.zero)
  apply RealOn.sum
  intro θ
  exact (RealOn.choiceFixed RealOn.one RealOn.zero).mul (RealOn.hitLaw b ho ha θ)

theorem gridDualT :
    GridOn (fun F => Equiv.prodCongr (histOrd H F) (fullπ F))
      (fun F a => rowVal F b (dualTR (fullR (fullA F)) a)) := by
  apply GridOn.prove
  intro I A ca e E a o he ha ho
  change POn e (fun i => pc (histCode H (E i) (a i).1) (coordCode (E i) (a i).2)) at ha
  have hh := POn.firstCode ha
  have hk := POn.lastCode ha
  simp only [rowVal_eq, dualTR, eqRow, tval_sumT, tval_cons]
  exact (((RealOn.one.div (RealOn.dim he)).mul (RealOn.hitT b ho hh hk)).add
    (RealOn.muAlpha b he ho hh hk)).sub (RealOn.zero.mul (RealOn.atNone ho))

theorem gridDualH :
    GridOn (histOrd H) (fun F a => rowVal F b (dualHR (fullR (fullA F)) a)) := by
  apply GridOn.prove
  intro I A ca e E a o he ha ho
  change POn e (fun i => histCode H (E i) (a i)) at ha
  simp only [rowVal_eq, dualHR, eqRow, tval_sumT, tval_cons]
  exact ((RealOn.one.mul (RealOn.hitHh b ho ha)).add
    ((RealOn.one.neg.mul (RealOn.hitMu0 b ho ha)).add
      (RealOn.muBeta b he ho ha))).sub (RealOn.zero.mul (RealOn.atNone ho))

theorem gridDOff (w : Signs H × Signs H) (θ : Table H) :
    GridOn (addrOrd H) (fun F a => rowVal F b (dOffR (a,w,θ))) := by
  apply GridOn.prove
  intro I A ca e E a o _ ha ho
  change POn e (fun i => addrCode H (E i) (a i)) at ha
  by_cases h : chi w θ = 0
  · simp only [rowVal_eq, dOffR, ite_eq_left h, eqRow, tval_cons, tval_nil]
    exact ((RealOn.one.mul (RealOn.hitDd b ho ha w θ)).add RealOn.zero).sub
      (RealOn.zero.mul (RealOn.atNone ho))
  · simp only [rowVal_eq, dOffR, ite_eq_right h, trivRow, tval_nil, zero_mul, sub_zero]
    exact RealOn.zero

theorem gridRrOff (w : Signs H × Signs H) (θ : Table H) :
    GridOn (addrOrd H) (fun F a => rowVal F b (rrOffR (a,w,θ))) := by
  apply GridOn.prove
  intro I A ca e E a o _ ha ho
  change POn e (fun i => addrCode H (E i) (a i)) at ha
  by_cases h : chi w θ = 0
  · simp only [rowVal_eq, rrOffR, ite_eq_left h, eqRow, tval_cons, tval_nil]
    exact ((RealOn.one.mul (RealOn.hitRr b ho ha w θ)).add RealOn.zero).sub
      (RealOn.zero.mul (RealOn.atNone ho))
  · simp only [rowVal_eq, rrOffR, ite_eq_right h, trivRow, tval_nil, zero_mul, sub_zero]
    exact RealOn.zero

theorem gridDSum (w : Signs H × Signs H) :
    GridOn (addrOrd H) (fun F a => rowVal F b (dSumR (a,w))) := by
  apply GridOn.prove
  intro I A ca e E a o _ ha ho
  change POn e (fun i => addrCode H (E i) (a i)) at ha
  simp only [rowVal_eq, dSumR, eqRow, reachT, tval_append, tval_sumT, chi]
  apply RealOn.sub _ (RealOn.zero.mul (RealOn.atNone ho))
  apply RealOn.add
  · apply RealOn.sum
    intro θ
    exact (RealOn.choiceFixed RealOn.one RealOn.zero).mul (RealOn.hitDd b ho ha w θ)
  · apply RealOn.sum
    intro θ
    exact (RealOn.choiceFixed RealOn.one.neg RealOn.zero).mul (RealOn.hitLaw b ho ha θ)

set_option maxHeartbeats 600000 in
theorem gridEquations :
    GridOn (fun F => ordEqSlot H (fullπ F))
      (fun F a => rowVal F b (eqSlotRow (fullR (fullA F)) (sideMap b (fullA F)) a)) := by
  dsimp only [ordEqSlot, ordCell]
  apply GridOn.sumType
  · exact gridLaw H b
  apply GridOn.sumType
  · apply GridOn.fixedRight
    exact fun t => gridReach H b t.1 t.2.1 t.2.2
  apply GridOn.sumType
  · apply GridOn.fixedRight
    exact fun t => gridPlus H b t.1 t.2.1 t.2.2
  apply GridOn.sumType
  · exact gridDualT H b
  apply GridOn.sumType
  · exact gridDualH H b
  apply GridOn.sumType
  · apply GridOn.fixedRight
    exact fun t => gridDOff H b t.1 t.2
  apply GridOn.sumType
  · apply GridOn.fixedRight
    exact gridDSum H b
  · apply GridOn.fixedRight
    exact fun t => gridRrOff H b t.1 t.2

theorem equationEntries : EquationEntries H := by
  change GridOn (equationOrder H) (fun F a => homV (equationRow H (fullA F) a))
  unfold equationOrder
  apply GridOn.fixedLeft
  exact gridEquations H

end Lemmata.SparseEquilibria.Exchange
