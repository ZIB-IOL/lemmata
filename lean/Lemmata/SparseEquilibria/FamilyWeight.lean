module

public import Lemmata.SparseEquilibria.WeightCode

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Weights of the lift families

Fixed scoring coefficients depend only on the horizon. Sums over histories
and addresses that have constant summands reduce to the corresponding
enumerator lengths.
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

variable {I A : Type} [Coded A] {e : I → A}

theorem RealOn.choiceFixed {x y : I → ℝ} {p : Prop} {d : I → Decidable p}
    (hx : RealOn e x) (hy : RealOn e y) : RealOn e (fun i => @ite ℝ p (d i) (x i) (y i)) := by
  by_cases h : p <;> simp only [h, ↓reduceIte] <;> assumption

lemma devLoRat (H : ℕ) :
    (devLines H).plus.lo ∈ ratS ∧ (devLines H).minus.lo ∈ ratS ∧
    (devLines H).quad.lo ∈ ratS ∧ (devLines H).rest.lo ∈ ratS := by
  have h4 := ofNat_mem ratS 4
  have h12 := ofNat_mem ratS 12
  exact ⟨mem_ratS.mpr ((devLines H).plus.lo_rat (mem_ratS.mp (neg_mem h4)) (mem_ratS.mp h4)),
    mem_ratS.mpr ((devLines H).minus.lo_rat (mem_ratS.mp (neg_mem h4)) (mem_ratS.mp h4)),
    mem_ratS.mpr ((devLines H).quad.lo_rat (mem_ratS.mp (neg_mem h12)) (mem_ratS.mp h12)),
    mem_ratS.mpr ((devLines H).rest.lo_rat (mem_ratS.mp (dLow_rat H))
      (mem_ratS.mp (add_mem (natCast_mem_ratS _) (one_mem _))))⟩

variable (H : ℕ)

theorem RealOn.repeatAddr {H : ℕ} {x : ∀ E, Addr (fullA E).n H → ℝ}
    (hc : ∀ E a a', x E a = x E a')
    (hx : RealOn FullInput.encode (fun E => x E (fun _ => ⟨0, fullPos E⟩))) :
    RealOn FullInput.encode (fun E => ∑ a, x E a) := by
  refine ((RealOn.sizeOf (enumAddr H) (POn.input FullInput.encode)).mul hx).congr fun E => ?_
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  exact sum_congr rfl fun a _ => hc E _ a

lemma signLo_rat {H : ℕ} (b : Bool) : signLo (devLines H) b ∈ ratS := by
  cases b
  · exact (devLoRat H).2.1
  · exact (devLoRat H).1

lemma cardF_ratS {H : ℕ} (w : Signs H × Signs H) : cardF w ∈ ratS := by
  apply sum_mem
  intro a _
  unfold chi
  split <;> simp

lemma rowCode_val (F : FullInput) (j : Fin (fullRows (fullA F)).length) :
    rowCode F j = [(rowOrder F j).val] := rfl

theorem RealOn.byRow {x : ∀ F, Fin (fullRows (fullA F)).length → ℝ}
    (h : RealOn (inputWith FullInput.encode rowCode) (fun p => x p.1 p.2)) :
    RealOn FullInput.encode (fun F => ∑ j, x F j) :=
  RealOn.enumSum (z := x) (c := rowCode) ((POn.input FullInput.encode).comp enumConstraint.poly)
    (fun F => order_spec (rowOrder F) (enumConstraint.nodup _) (enumConstraint.mem _)) h

theorem RealOn.byCoord {x : ∀ F, Fin (fullA F).n → ℝ}
    (h : RealOn (inputWith FullInput.encode coordCode) (fun p => x p.1 p.2)) :
    RealOn FullInput.encode (fun F => ∑ k, x F k) :=
  RealOn.enumSum (z := x) (c := coordCode) ((POn.input FullInput.encode).comp enumCoord.poly)
    (fun F => order_spec (fullπ F) (enumCoord.nodup _) (enumCoord.mem _)) h

def addrCode (H : ℕ) (F : FullInput) (a : Addr (fullA F).n H) := rk (ordAddr H (fullπ F) a)

theorem RealOn.byAddr {H : ℕ} {x : ∀ F, Addr (fullA F).n H → ℝ}
    (h : RealOn (inputWith FullInput.encode (addrCode H)) (fun p => x p.1 p.2)) :
    RealOn FullInput.encode (fun F => ∑ a, x F a) :=
  RealOn.enumSum (z := x) (c := addrCode H)
    ((POn.input FullInput.encode).comp (enumAddr H).poly)
    (fun F => order_spec (ordAddr H (fullπ F)) ((enumAddr H).nodup _) ((enumAddr H).mem _)) h

theorem RealOn.atDepth (b : Bool) (k : Fin H) :
    RealOn (inputWith FullInput.encode (addrCode H)) (fun p => ∑ i,
      |-(LinearMap.toMatrix' (sideMap b (fullA p.1)) (p.2 k) i / 16)|) := by
  apply RealOn.sideAbs (I := Σ F, Addr (fullA F).n H)
    (e := inputWith FullInput.encode (addrCode H)) (E := fun p => p.1) (j := fun p => p.2 k) b
    (POn.base (addrCode H) (POn.input FullInput.encode))
  apply POn.num
  exact POn.coord (I := Σ F, Addr (fullA F).n H)
    (e := inputWith FullInput.encode (addrCode H)) (H := H) (u := fun p => ordAddr H (fullπ p.1) p.2)
    (POn.arg FullInput.encode (addrCode H)) k

local macro "family_cost" : tactic => `(tactic|
  with_reducible_and_instances repeat' first
    | exact RealOn.capCode _ (POn.input FullInput.encode)
    | exact RealOn.sizeOf (enumAddr _) (POn.input FullInput.encode)
    | exact RealOn.sizeOf (enumLHist _) (POn.input FullInput.encode)
    | exact RealOn.dim (POn.input FullInput.encode)
    | exact RealOn.nrows (POn.input FullInput.encode)
    | exact RealOn.capCode _ (POn.base _ (POn.input FullInput.encode))
    | exact RealOn.atDepth _ _ _
    | apply RealOn.add
    | apply RealOn.mul
    | apply RealOn.div
    | apply RealOn.abs
    | apply RealOn.neg
    | apply RealOn.choiceFixed
    | apply RealOn.repeatAddr; · intros; rfl
    | apply RealOn.sum; intro a
    | exact RealOn.one
    | exact RealOn.zero
    | exact RealOn.ofNat _
    | exact RealOn.const _
    | exact RealOn.fixed (dLow_rat _)
    | exact RealOn.fixed (mem_ratS.mpr (rat_pow_half _))
    | exact RealOn.fixed (signLo_rat _)
    | exact RealOn.fixed (cardF_ratS _)
    | exact RealOn.fixed (devLoRat _).1
    | exact RealOn.fixed (devLoRat _).2.1
    | exact RealOn.fixed (devLoRat _).2.2.1
    | exact RealOn.fixed (devLoRat _).2.2.2
    | exact RealOn.fixed (ofNat_mem ratS _))

theorem weight_lawLowR :
    RealOn FullInput.encode (fun E => rowWeight
      (fam lawLowR : List (SRow (FVar (fullA E) H))) (finK (fullA E) H)) := by
  simp only [weight_fam, lawLowR, weight_le, termsAbs_cons, termsAbs_nil, Fintype.card_prod,
    Nat.cast_mul, sum_const, card_univ, nsmul_eq_mul]
  family_cost

theorem weight_lawSumR :
    RealOn FullInput.encode (fun E => rowWeight
      (fam lawSumR : List (SRow (FVar (fullA E) H))) (finK (fullA E) H)) := by
  simp only [weight_fam, lawSumR, weight_eq, termsAbs_sum, sum_const, card_univ, nsmul_eq_mul]
  family_cost

theorem weight_reachR :
    RealOn FullInput.encode (fun E => rowWeight
      (fam reachR : List (SRow (FVar (fullA E) H))) (finK (fullA E) H)) := by
  simp only [weight_fam, Fintype.sum_prod_type, reachR, reachT, weight_eq, termsAbs_append,
    termsAbs_cons, termsAbs_sum, termsAbs_nil]
  family_cost

theorem weight_plusR (b : Bool) :
    RealOn FullInput.encode (fun E => rowWeight
      (fam (plusR (sideMap b (fullA E))) : List (SRow (FVar (fullA E) H))) (finK (fullA E) H)) := by
  simp only [weight_fam, Fintype.sum_prod_type, plusR, weight_eq, termsAbs_append,
    termsAbs_cons, termsAbs_sum, termsAbs_nil]
  apply RealOn.byAddr
  family_cost

theorem weight_memR :
    RealOn FullInput.encode (fun E => rowWeight
      (fam (memR (fullR (fullA E))) : List (SRow (FVar (fullA E) H))) (finK (fullA E) H)) := by
  simp only [weight_fam, Fintype.sum_prod_type, memR, weight_le, termsAbs_append, termsAbs_cons,
    termsAbs_sum, termsAbs_nil, sum_const, card_univ, nsmul_eq_mul]
  apply RealOn.mul (RealOn.sizeOf (enumLHist H) (POn.input FullInput.encode))
  apply RealOn.byRow
  have he := POn.base rowCode (POn.input FullInput.encode)
  have hj : POn (inputWith FullInput.encode rowCode) (fun p => (rowOrder p.1 p.2).val) :=
    POn.num (I := Σ F, Fin (fullRows (fullA F)).length) (e := inputWith FullInput.encode rowCode)
      (n := fun p => (rowOrder p.1 p.2).val)
      ((POn.arg FullInput.encode rowCode).congr fun p => rowCode_val p.1 p.2)
  have ha := RealOn.alphaSum (I := Σ F, Fin (fullRows (fullA F)).length) (e := inputWith FullInput.encode rowCode)
    (E := fun p => p.1) (j := fun p => p.2) he hj
  have hb := RealOn.betaCode (I := Σ F, Fin (fullRows (fullA F)).length) (e := inputWith FullInput.encode rowCode)
    (E := fun p => p.1) (j := fun p => p.2) he hj
  exact RealOn.zero.abs.add ((RealOn.capCode (I := Σ F, Fin (fullRows (fullA F)).length) (e := inputWith FullInput.encode rowCode)
    (E := fun p => p.1) H he).mul (ha.add (hb.neg.abs.add RealOn.zero)))

theorem weight_tloR :
    RealOn FullInput.encode (fun E => rowWeight
      (fam tloR : List (SRow (FVar (fullA E) H))) (finK (fullA E) H)) := by
  simp only [weight_fam, tloR, weight_le, termsAbs_cons, termsAbs_nil, Fintype.card_prod,
    Nat.cast_mul, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin]
  family_cost

theorem weight_thiR :
    RealOn FullInput.encode (fun E => rowWeight
      (fam thiR : List (SRow (FVar (fullA E) H))) (finK (fullA E) H)) := by
  simp only [weight_fam, thiR, weight_le, termsAbs_cons, termsAbs_nil, Fintype.card_prod,
    Nat.cast_mul, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin]
  family_cost

theorem weight_hboxR :
    RealOn FullInput.encode (fun E => rowWeight
      (fam hboxR : List (SRow (FVar (fullA E) H))) (finK (fullA E) H)) := by
  simp only [weight_fam, hboxR, weight_le, termsAbs_cons, termsAbs_nil, sum_const, card_univ,
    nsmul_eq_mul]
  family_cost

theorem weight_mu0R :
    RealOn FullInput.encode (fun E => rowWeight
      (fam mu0R : List (SRow (FVar (fullA E) H))) (finK (fullA E) H)) := by
  simp only [weight_fam, mu0R, weight_le, termsAbs_cons, termsAbs_nil, sum_const, card_univ,
    nsmul_eq_mul]
  family_cost

theorem weight_muR :
    RealOn FullInput.encode (fun E => rowWeight
      (fam muR : List (SRow (FVar (fullA E) H))) (finK (fullA E) H)) := by
  simp only [weight_fam, muR, weight_le, termsAbs_cons, termsAbs_nil, Fintype.card_prod,
    Nat.cast_mul, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin]
  family_cost

theorem weight_dualTR :
    RealOn FullInput.encode (fun E => rowWeight
      (fam (dualTR (fullR (fullA E))) : List (SRow (FVar (fullA E) H))) (finK (fullA E) H)) := by
  simp only [weight_fam, Fintype.sum_prod_type, dualTR, weight_eq, termsAbs_cons, termsAbs_sum,
    sum_const, card_univ, nsmul_eq_mul]
  apply RealOn.mul (RealOn.sizeOf (enumLHist H) (POn.input FullInput.encode))
  apply RealOn.byCoord
  have he := POn.base coordCode (POn.input FullInput.encode)
  have hk : POn (inputWith FullInput.encode coordCode) (fun p => (fullπ p.1 p.2).val) :=
    POn.num (I := Σ F, Fin (fullA F).n) (e := inputWith FullInput.encode coordCode)
      (n := fun p => (fullπ p.1 p.2).val)
      ((POn.arg FullInput.encode coordCode).congr fun p => coordCode_val p.1 p.2)
  have ha := RealOn.columnAbs (I := Σ F, Fin (fullA F).n) (e := inputWith FullInput.encode coordCode)
    (E := fun p => p.1) (k := fun p => p.2) he hk
  exact RealOn.zero.abs.add ((RealOn.capCode (I := Σ F, Fin (fullA F).n) (e := inputWith FullInput.encode coordCode)
    (E := fun p => p.1) H he).mul
    ((RealOn.one.div (RealOn.dim (I := Σ F, Fin (fullA F).n) (e := inputWith FullInput.encode coordCode)
    (E := fun p => p.1) he)).abs.add ha))

theorem weight_dualHR :
    RealOn FullInput.encode (fun E => rowWeight
      (fam (dualHR (fullR (fullA E))) : List (SRow (FVar (fullA E) H))) (finK (fullA E) H)) := by
  simp only [weight_fam, dualHR, weight_eq, termsAbs_cons, termsAbs_sum, sum_const, card_univ,
    nsmul_eq_mul]
  family_cost
  exact RealOn.betaAbs (POn.input FullInput.encode)

theorem weight_dLowR :
    RealOn FullInput.encode (fun E => rowWeight
      (fam dLowR : List (SRow (FVar (fullA E) H))) (finK (fullA E) H)) := by
  simp only [weight_fam, Fintype.sum_prod_type, dLowR, reachT, weight_ite, weight_triv,
    weight_le, termsAbs_append, termsAbs_cons, termsAbs_sum, termsAbs_nil]
  family_cost

theorem weight_dOffR :
    RealOn FullInput.encode (fun E => rowWeight
      (fam dOffR : List (SRow (FVar (fullA E) H))) (finK (fullA E) H)) := by
  simp only [weight_fam, Fintype.sum_prod_type, dOffR, weight_ite, weight_triv, weight_eq,
    termsAbs_cons, termsAbs_nil]
  family_cost

theorem weight_dSumR :
    RealOn FullInput.encode (fun E => rowWeight
      (fam dSumR : List (SRow (FVar (fullA E) H))) (finK (fullA E) H)) := by
  simp only [weight_fam, Fintype.sum_prod_type, dSumR, reachT, weight_eq, termsAbs_append,
    termsAbs_sum, chi]
  family_cost

theorem weight_gpPlusR :
    RealOn FullInput.encode (fun E => rowWeight
      (fam (gpPlusR (devLines H)) : List (SRow (FVar (fullA E) H))) (finK (fullA E) H)) := by
  simp only [weight_fam, Fintype.sum_prod_type, gpPlusR, weight_le, termsAbs_cons, termsAbs_nil,
    sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin]
  family_cost

theorem weight_gpMinusR :
    RealOn FullInput.encode (fun E => rowWeight
      (fam (gpMinusR (devLines H)) : List (SRow (FVar (fullA E) H))) (finK (fullA E) H)) := by
  simp only [weight_fam, Fintype.sum_prod_type, gpMinusR, weight_le, termsAbs_cons,
    termsAbs_nil, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin]
  family_cost

theorem weight_gpLowR :
    RealOn FullInput.encode (fun E => rowWeight
      (fam (gpLowR (devLines H)) : List (SRow (FVar (fullA E) H))) (finK (fullA E) H)) := by
  simp only [weight_fam, Fintype.sum_prod_type, gpLowR, weight_le, termsAbs_cons, termsAbs_nil,
    sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin]
  family_cost

theorem weight_gqLeR :
    RealOn FullInput.encode (fun E => rowWeight
      (fam (gqLeR (devLines H)) : List (SRow (FVar (fullA E) H))) (finK (fullA E) H)) := by
  simp only [weight_fam, Fintype.sum_prod_type, gqLeR, weight_le, termsAbs_cons, termsAbs_nil,
    sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin]
  family_cost

theorem weight_gqGeR :
    RealOn FullInput.encode (fun E => rowWeight
      (fam (gqGeR (devLines H)) : List (SRow (FVar (fullA E) H))) (finK (fullA E) H)) := by
  simp only [weight_fam, gqGeR, weight_le, termsAbs_cons, termsAbs_nil, Fintype.card_prod,
    Nat.cast_mul, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin]
  family_cost

theorem weight_rrLeR :
    RealOn FullInput.encode (fun E => rowWeight
      (fam (rrLeR (devLines H)) : List (SRow (FVar (fullA E) H))) (finK (fullA E) H)) := by
  simp only [weight_fam, Fintype.sum_prod_type, rrLeR, reachT, weight_ite, weight_triv,
    weight_le, termsAbs_cons, termsAbs_sum]
  family_cost

theorem weight_rrGeR :
    RealOn FullInput.encode (fun E => rowWeight
      (fam (rrGeR (devLines H)) : List (SRow (FVar (fullA E) H))) (finK (fullA E) H)) := by
  simp only [weight_fam, Fintype.sum_prod_type, rrGeR, reachT, weight_ite, weight_triv,
    weight_le, termsAbs_append, termsAbs_cons, termsAbs_sum, termsAbs_nil]
  family_cost

theorem weight_rrOffR :
    RealOn FullInput.encode (fun E => rowWeight
      (fam rrOffR : List (SRow (FVar (fullA E) H))) (finK (fullA E) H)) := by
  simp only [weight_fam, Fintype.sum_prod_type, rrOffR, weight_ite, weight_triv, weight_eq,
    termsAbs_cons, termsAbs_nil]
  family_cost

theorem RealOn.joinWeight {V : FullInput → Type}
    {r s : ∀ F, List (SRow (V F))} {k : FullInput → ℝ}
    (hr : RealOn FullInput.encode (fun F => rowWeight (r F) (k F)))
    (hs : RealOn FullInput.encode (fun F => rowWeight (s F) (k F))) :
    RealOn FullInput.encode (fun F => rowWeight (r F ++ s F) (k F)) :=
  (hr.add hs).congr fun F => (weight_append (r F) (s F) (k F)).symm

set_option maxHeartbeats 600000 in
theorem liftWeight (b : Bool) :
    RealOn FullInput.encode (fun E => rowWeight
      (liftRows (fullR (fullA E)) (sideMap b (fullA E)) (devLines H)) (finK (fullA E) H)) := by
  unfold liftRows
  refine RealOn.joinWeight ?_ (weight_rrOffR H)
  refine RealOn.joinWeight ?_ (weight_rrGeR H)
  refine RealOn.joinWeight ?_ (weight_rrLeR H)
  refine RealOn.joinWeight ?_ (weight_gqGeR H)
  refine RealOn.joinWeight ?_ (weight_gqLeR H)
  refine RealOn.joinWeight ?_ (weight_gpLowR H)
  refine RealOn.joinWeight ?_ (weight_gpMinusR H)
  refine RealOn.joinWeight ?_ (weight_gpPlusR H)
  refine RealOn.joinWeight ?_ (weight_dSumR H)
  refine RealOn.joinWeight ?_ (weight_dOffR H)
  refine RealOn.joinWeight ?_ (weight_dLowR H)
  refine RealOn.joinWeight ?_ (weight_dualHR H)
  refine RealOn.joinWeight ?_ (weight_dualTR H)
  refine RealOn.joinWeight ?_ (weight_muR H)
  refine RealOn.joinWeight ?_ (weight_mu0R H)
  refine RealOn.joinWeight ?_ (weight_hboxR H)
  refine RealOn.joinWeight ?_ (weight_thiR H)
  refine RealOn.joinWeight ?_ (weight_tloR H)
  refine RealOn.joinWeight ?_ (weight_memR H)
  refine RealOn.joinWeight ?_ (weight_plusR H b)
  refine RealOn.joinWeight ?_ (weight_reachR H)
  refine RealOn.joinWeight ?_ (weight_lawSumR H)
  exact weight_lawLowR H

theorem finiteWeight :
    RealOn FullInput.encode (fun E => rowWeight (finRows (fullA E) H) (finK (fullA E) H)) := by
  simp only [finRows, weight_prod]
  exact (liftWeight H false).add (liftWeight H true)

theorem gammaProgram :
    RealOn FullInput.encode (fun E => finγ (fullA E) H) :=
  RealOn.gammaCode (E := id) (finiteWeight H)

theorem scaleProgram (lam : ℕ) :
    ∃ u : List Bool → FractionCode, Poly u ∧ ∀ E : FullInput,
      Represents (u E.encode) (finEps (fullA E) H lam * finDbar (fullA E) H) :=
  RealOn.scalePay (E := id) lam (POn.input FullInput.encode) (gammaProgram H)

end Lemmata.SparseEquilibria.Exchange
