module

public import Lemmata.SparseEquilibria.EquationCode

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Computing the homogeneous slack rows

Each row retains its own slot even when several rows have the same terms.
The sign and quadratic line parameters are read from fixed finite tables.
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

theorem RealOn.finiteLookup {I A X : Type} [Coded A] [Ranked X] [Fintype X]
    {e : I → A} {a : I → X} (ha : POn e (fun i => rk (a i))) (f : X → ℝ)
    (hf : ∀ t, f t ∈ ratS) : RealOn e (fun i => f (a i)) :=
  RealOn.casesOf (a := a) (z := fun _ t => f t) ha fun t => RealOn.fixed (hf t)

theorem RealOn.lookupRat {I A X : Type} [Coded A] [Ranked X] [Fintype X]
    {e : I → A} {a : I → X} (ha : POn e (fun i => rk (a i))) (f : X → ℚ) :
    RealOn e (fun i => (f (a i) : ℝ)) :=
  RealOn.finiteLookup ha (fun t => (f t : ℝ)) fun _ => ratCast_mem_ratS _

variable (H : ℕ) (b : Bool)

theorem gridLawLow (θ : Table H) :
    GridOn (addrOrd H) (fun F a => rowVal F b (lawLowR (a,θ))) := by
  apply GridOn.prove
  intro I A ca e E a o _ ha ho
  change POn e (fun i => addrCode H (E i) (a i)) at ha
  have hl : RealOn e (fun _ => lawLow H) := RealOn.fixed (mem_ratS.mpr (rat_pow_half _))
  simp only [rowVal_eq, lawLowR, leRow, tval_cons, tval_nil]
  exact ((RealOn.one.neg.mul (RealOn.hitLaw b ho ha θ)).add RealOn.zero).sub
    (hl.neg.mul (RealOn.atNone ho))

theorem gridMember :
    GridOn (fun F => Equiv.prodCongr (histOrd H F) (rowOrder F))
      (fun F a => rowVal F b (memR (fullR (fullA F)) a)) := by
  apply GridOn.prove
  intro I A ca e E a o he ha ho
  change POn e (fun i => pc (histCode H (E i) (a i).1) (rowCode (E i) (a i).2)) at ha
  have hh := POn.firstCode ha
  have hj := POn.lastCode ha
  have hb := RealOn.betaCode (j := fun i => (a i).2) he (POn.num hj)
  simp only [rowVal_eq, memR, leRow, tval_append, tval_sumT, tval_cons, tval_nil]
  exact ((RealOn.xMember b he ho hh hj).add
    ((hb.neg.mul (RealOn.hitAv b ho hh)).add RealOn.zero)).sub (RealOn.zero.mul (RealOn.atNone ho))

local macro "slack_cost" : tactic => `(tactic|
  with_reducible_and_instances repeat' first
    | assumption
    | apply RealOn.sub
    | apply RealOn.add
    | apply RealOn.mul
    | apply RealOn.neg
    | exact RealOn.one
    | exact RealOn.zero
    | exact RealOn.fixed (ofNat_mem ratS _))

theorem grid_tloR :
    GridOn (fun F => Equiv.prodCongr (histOrd H F) (fullπ F))
      (fun F a => rowVal F b (tloR a)) := by
  apply GridOn.prove
  intro I A ca e E a o _ ha ho
  change POn e (fun i => pc (histCode H (E i) (a i).1) (coordCode (E i) (a i).2)) at ha
  have hh := POn.firstCode ha
  have hk := POn.lastCode ha
  have hAv := RealOn.hitAv b ho hh
  have hT := RealOn.hitT b ho hh hk
  have hn := RealOn.atNone ho
  simp only [rowVal_eq, tloR, leRow, tval_cons, tval_nil]
  slack_cost

theorem grid_thiR :
    GridOn (fun F => Equiv.prodCongr (histOrd H F) (fullπ F))
      (fun F a => rowVal F b (thiR a)) := by
  apply GridOn.prove
  intro I A ca e E a o _ ha ho
  change POn e (fun i => pc (histCode H (E i) (a i).1) (coordCode (E i) (a i).2)) at ha
  have hh := POn.firstCode ha
  have hk := POn.lastCode ha
  have hAv := RealOn.hitAv b ho hh
  have hT := RealOn.hitT b ho hh hk
  have hn := RealOn.atNone ho
  simp only [rowVal_eq, thiR, leRow, tval_cons, tval_nil]
  slack_cost

theorem grid_hboxR :
    GridOn (histOrd H)
      (fun F a => rowVal F b (hboxR a)) := by
  apply GridOn.prove
  intro I A ca e E a o _ ha ho
  change POn e (fun i => histCode H (E i) (a i)) at ha
  have hh := ha
  have hHh := RealOn.hitHh b ho hh
  have hAv := RealOn.hitAv b ho hh
  have hn := RealOn.atNone ho
  simp only [rowVal_eq, hboxR, leRow, tval_cons, tval_nil]
  slack_cost

theorem grid_mu0R :
    GridOn (histOrd H)
      (fun F a => rowVal F b (mu0R a)) := by
  apply GridOn.prove
  intro I A ca e E a o _ ha ho
  change POn e (fun i => histCode H (E i) (a i)) at ha
  have hh := ha
  have hMu0 := RealOn.hitMu0 b ho hh
  have hn := RealOn.atNone ho
  simp only [rowVal_eq, mu0R, leRow, tval_cons, tval_nil]
  slack_cost

theorem grid_muR :
    GridOn (fun F => Equiv.prodCongr (histOrd H F) (rowOrder F))
      (fun F a => rowVal F b (muR a)) := by
  apply GridOn.prove
  intro I A ca e E a o _ ha ho
  change POn e (fun i => pc (histCode H (E i) (a i).1) (rowCode (E i) (a i).2)) at ha
  have hh := POn.firstCode ha
  have hk := POn.lastCode ha
  have hMu := RealOn.hitMu b ho hh hk
  have hn := RealOn.atNone ho
  simp only [rowVal_eq, muR, leRow, tval_cons, tval_nil]
  slack_cost

theorem grid_gpPlusR :
    GridOn (fun F => Equiv.prodCongr (histOrd H F)
      (Equiv.prodCongr (fullπ F) (Equiv.refl (Fin (devLines H).plus.N))))
      (fun F a => rowVal F b (gpPlusR (devLines H) a)) := by
  apply GridOn.prove
  intro I A ca e E a o _ ha ho
  change POn e (fun i => pc (histCode H (E i) (a i).1)
    (pc (coordCode (E i) (a i).2.1) (rk (a i).2.2))) at ha
  have hh := POn.firstCode ha
  have hk := (POn.firstCode (POn.lastCode ha))
  have ht := (POn.lastCode (POn.lastCode ha))
  have hGp := RealOn.hitGp b ho hh hk true
  have hX := RealOn.hitX b ho hh hk
  have hT := RealOn.hitT b ho hh hk
  have hAv := RealOn.hitAv b ho hh
  have h₁ := RealOn.lookupRat ht (fun t => ((devLines H).plus.A t).1)
  have h₂ := RealOn.lookupRat ht (fun t => ((devLines H).plus.A t).2)
  have hn := RealOn.atNone ho
  simp only [rowVal_eq, gpPlusR, leRow, tval_cons, tval_nil]
  slack_cost

theorem grid_gpMinusR :
    GridOn (fun F => Equiv.prodCongr (histOrd H F)
      (Equiv.prodCongr (fullπ F) (Equiv.refl (Fin (devLines H).minus.N))))
      (fun F a => rowVal F b (gpMinusR (devLines H) a)) := by
  apply GridOn.prove
  intro I A ca e E a o _ ha ho
  change POn e (fun i => pc (histCode H (E i) (a i).1)
    (pc (coordCode (E i) (a i).2.1) (rk (a i).2.2))) at ha
  have hh := POn.firstCode ha
  have hk := (POn.firstCode (POn.lastCode ha))
  have ht := (POn.lastCode (POn.lastCode ha))
  have hGp := RealOn.hitGp b ho hh hk false
  have hX := RealOn.hitX b ho hh hk
  have hT := RealOn.hitT b ho hh hk
  have hAv := RealOn.hitAv b ho hh
  have h₁ := RealOn.lookupRat ht (fun t => ((devLines H).minus.A t).1)
  have h₂ := RealOn.lookupRat ht (fun t => ((devLines H).minus.A t).2)
  have hn := RealOn.atNone ho
  simp only [rowVal_eq, gpMinusR, leRow, tval_cons, tval_nil]
  slack_cost

theorem GridOn.fixedThird {X Y : FullInput → Type} [∀ F, Ranked (X F)] [∀ F, Ranked (Y F)]
    {u : ∀ F, Equiv.Perm (X F)} {v : ∀ F, Equiv.Perm (Y F)} {T : Type} [Ranked T] [Fintype T]
    {z : ∀ F, X F × Y F × T → HomCoord (fullA F) H → ℝ}
    (h : ∀ t, GridOn (fun F => Equiv.prodCongr (u F) (v F))
      (fun F a => z F (a.1,a.2,t))) :
    GridOn (fun F => Equiv.prodCongr (u F) (Equiv.prodCongr (v F) (Equiv.refl T))) z := by
  apply GridOn.prove
  intro I A ca e E a o he ha ho
  change POn e (fun i => pc (rk (u (E i) (a i).1))
    (pc (rk (v (E i) (a i).2.1)) (rk (a i).2.2))) at ha
  have hp := POn.combine (POn.firstCode ha) (POn.firstCode (POn.lastCode ha))
  apply RealOn.casesOf (a := fun i => (a i).2.2)
    (z := fun i t => z (E i) ((a i).1, (a i).2.1, t) (o i)) (POn.lastCode (POn.lastCode ha))
  intro t
  exact RealOn.pull (I := Σ F, (X F × Y F) × HomCoord (fullA F) H) (J := I)
    (e := entryInput H (fun F => Equiv.prodCongr (u F) (v F))) (d := e)
    (x := fun p => z p.1 (p.2.1.1, p.2.1.2, t) p.2.2) (h t)
    (fun i => ⟨E i, ((a i).1, (a i).2.1), o i⟩) (he.pair (hp.pair ho))

theorem grid_gpLowR (σ : Bool) :
    GridOn (fun F => Equiv.prodCongr (histOrd H F) (fullπ F))
      (fun F a => rowVal F b (gpLowR (devLines H) (a.1, a.2, σ))) := by
  apply GridOn.prove
  intro I A ca e E a o _ ha ho
  change POn e (fun i => pc (histCode H (E i) (a i).1) (coordCode (E i) (a i).2)) at ha
  have hh := POn.firstCode ha
  have hk := POn.lastCode ha
  have hAv := RealOn.hitAv b ho hh
  have hlo := RealOn.fixed (e := e) (signLo_rat (H := H) σ)
  have hp := RealOn.hitGp b ho hh hk σ
  have hn := RealOn.atNone ho
  simp only [rowVal_eq, gpLowR, leRow, tval_cons, tval_nil]
  exact ((hlo.mul hAv).add ((RealOn.one.neg.mul hp).add RealOn.zero)).sub (RealOn.zero.mul hn)

theorem grid_gqLeR :
    GridOn (fun F => Equiv.prodCongr (histOrd H F)
      (Equiv.prodCongr (fullπ F) (Equiv.refl (Fin (devLines H).quad.N))))
      (fun F a => rowVal F b (gqLeR (devLines H) a)) := by
  apply GridOn.prove
  intro I A ca e E a o _ ha ho
  change POn e (fun i => pc (histCode H (E i) (a i).1)
    (pc (coordCode (E i) (a i).2.1) (rk (a i).2.2))) at ha
  have hh := POn.firstCode ha
  have hk := (POn.firstCode (POn.lastCode ha))
  have ht := (POn.lastCode (POn.lastCode ha))
  have hGq := RealOn.hitGq b ho hh hk
  have hX := RealOn.hitX b ho hh hk
  have hT := RealOn.hitT b ho hh hk
  have hAv := RealOn.hitAv b ho hh
  have h₁ := RealOn.lookupRat ht (fun t => ((devLines H).quad.A t).1)
  have h₂ := RealOn.lookupRat ht (fun t => ((devLines H).quad.A t).2)
  have hn := RealOn.atNone ho
  simp only [rowVal_eq, gqLeR, leRow, tval_cons, tval_nil]
  slack_cost

theorem grid_gqGeR :
    GridOn (fun F => Equiv.prodCongr (histOrd H F) (fullπ F))
      (fun F a => rowVal F b (gqGeR (devLines H) a)) := by
  apply GridOn.prove
  intro I A ca e E a o _ ha ho
  change POn e (fun i => pc (histCode H (E i) (a i).1) (coordCode (E i) (a i).2)) at ha
  have hh := POn.firstCode ha
  have hk := POn.lastCode ha
  have hAv := RealOn.hitAv b ho hh
  have hGq := RealOn.hitGq b ho hh hk
  have hlo := RealOn.fixed (e := e) (devLoRat H).2.2.1
  have hn := RealOn.atNone ho
  simp only [rowVal_eq, gqGeR, leRow, tval_cons, tval_nil]
  slack_cost

theorem gridDLow (t : Active H) :
    GridOn (addrOrd H) (fun F a => rowVal F b (dLowR (cellOf (a,t)))) := by
  apply GridOn.prove
  intro I A ca e E a o _ ha ho
  change POn e (fun i => addrCode H (E i) (a i)) at ha
  have hd := RealOn.hitDd b ho ha t.val.1 t.val.2
  simp only [cellOf, dLowR, show chi t.val.1 t.val.2 = 1 from t.property, ↓reduceIte, rowVal_eq, leRow, reachT,
    tval_append, tval_sumT, tval_cons, tval_nil]
  apply RealOn.sub _ (RealOn.zero.mul (RealOn.atNone ho))
  apply RealOn.add _ ((RealOn.one.neg.mul hd).add RealOn.zero)
  apply RealOn.sum
  intro θ
  exact (RealOn.choiceFixed (RealOn.fixed (dLow_rat H)) RealOn.zero).mul
    (RealOn.hitLaw b ho ha θ)

theorem gridRrLe (t : Active H) (j : Fin (devLines H).rest.N) :
    GridOn (addrOrd H) (fun F a => rowVal F b (rrLeR (devLines H) (cellOf (a,t),j))) := by
  apply GridOn.prove
  intro I A ca e E a o _ ha ho
  change POn e (fun i => addrCode H (E i) (a i)) at ha
  have hd := RealOn.hitDd b ho ha t.val.1 t.val.2
  have hr := RealOn.hitRr b ho ha t.val.1 t.val.2
  have h₁ := (RealOn.const (e := e) ((devLines H).rest.A j).1).mul
    (RealOn.fixed (cardF_ratS t.val.1))
  have h₂ := RealOn.const (e := e) ((devLines H).rest.A j).2
  simp only [cellOf, rrLeR, show chi t.val.1 t.val.2 = 1 from t.property, ↓reduceIte, rowVal_eq, leRow, reachT, tval_cons, tval_sumT]
  apply RealOn.sub _ (RealOn.zero.mul (RealOn.atNone ho))
  apply RealOn.add (RealOn.one.mul hr)
  apply RealOn.add (h₁.neg.mul hd)
  apply RealOn.sum
  intro θ
  exact (RealOn.choiceFixed h₂.neg RealOn.zero).mul (RealOn.hitLaw b ho ha θ)

theorem gridRrGe (t : Active H) :
    GridOn (addrOrd H) (fun F a => rowVal F b (rrGeR (devLines H) (cellOf (a,t)))) := by
  apply GridOn.prove
  intro I A ca e E a o _ ha ho
  change POn e (fun i => addrCode H (E i) (a i)) at ha
  have hr := RealOn.hitRr b ho ha t.val.1 t.val.2
  simp only [cellOf, rrGeR, show chi t.val.1 t.val.2 = 1 from t.property, ↓reduceIte, rowVal_eq, leRow, reachT,
    tval_append, tval_sumT, tval_cons, tval_nil]
  apply RealOn.sub _ (RealOn.zero.mul (RealOn.atNone ho))
  apply RealOn.add _ ((RealOn.one.neg.mul hr).add RealOn.zero)
  apply RealOn.sum
  intro θ
  exact (RealOn.choiceFixed (RealOn.fixed (devLoRat H).2.2.2) RealOn.zero).mul
    (RealOn.hitLaw b ho ha θ)

theorem gridBasic :
    GridOn (fun F => ordBasic H (fullπ F) (rowOrder F))
      (fun F a => rowVal F b (basicSlotRow (fullR (fullA F)) a)) := by
  dsimp only [ordBasic]
  apply GridOn.sumType
  · apply GridOn.fixedRight
    exact gridLawLow H b
  apply GridOn.sumType
  · exact gridMember H b
  apply GridOn.sumType
  · exact grid_tloR H b
  apply GridOn.sumType
  · exact grid_thiR H b
  apply GridOn.sumType
  · exact grid_hboxR H b
  apply GridOn.sumType
  · exact grid_mu0R H b
  exact grid_muR H b

theorem gridScore :
    GridOn (fun F => ordScore H (fullπ F))
      (fun F a => rowVal F b (scoreSlotRow a)) := by
  dsimp only [ordScore]
  apply GridOn.sumType
  · exact grid_gpPlusR H b
  apply GridOn.sumType
  · exact grid_gpMinusR H b
  apply GridOn.sumType
  · apply GridOn.fixedThird
    exact grid_gpLowR H b
  apply GridOn.sumType
  · exact grid_gqLeR H b
  exact grid_gqGeR H b

theorem gridLiftSlot :
    GridOn (fun F => ordSlot H (fullπ F) (rowOrder F))
      (fun F a => rowVal F b (liftSlotRow (fullR (fullA F)) a)) := by
  dsimp only [ordSlot]
  apply GridOn.sumType
  · exact gridBasic H b
  apply GridOn.sumType
  · apply GridOn.fixedRight
    exact gridDLow H b
  apply GridOn.sumType
  · exact gridScore H b
  apply GridOn.sumType
  · apply GridOn.fixedRight
    intro j
    apply GridOn.fixedRight
    exact fun t => gridRrLe H b t j
  · apply GridOn.fixedRight
    exact gridRrGe H b

theorem gridSlack :
    GridOn (slackOrder H) (fun F a => homV (slotRow (fullA F) a)) := by
  unfold slackOrder
  apply GridOn.sumType
  · exact gridLiftSlot H false
  · exact gridLiftSlot H true

end Lemmata.SparseEquilibria.Exchange
