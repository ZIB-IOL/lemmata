module

public import Lemmata.GF128Rank.ParityKernel
public import Lemmata.GF128Rank.Residual13
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! ColumnLift -/

@[expose] public section

namespace Lemmata.GF128Rank

open Finset LinearMap Module Submodule

/-- The mask of a linear form in coordinate messages. -/
def columnFormMask {d : ℕ} (f : (Fin d → F₂) →ₗ[F₂] F₂) : BitVec d :=
  packCoordinates fun i => f (Pi.single i (1 : F₂))

@[simp] theorem columnForm_mask {d : ℕ} (f : (Fin d → F₂) →ₗ[F₂] F₂) :
    columnForm (columnFormMask f) = f := by
  apply (Pi.basisFun F₂ (Fin d)).ext
  intro i
  rw [Pi.basisFun_apply, columnForm_apply, columnFormMask, rowVector_packCoordinates,
    Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- Relabel the coordinates of a presentation by a genuine list permutation. -/
theorem ColumnPresentation.perm {ι : Type*} {C : Submodule F₂ (ι → F₂)} {d : ℕ}
    {xs ys : List (BitVec d)} (h : ColumnPresentation C xs) (hp : xs.Perm ys) :
    ColumnPresentation C ys := by
  obtain ⟨order, msg, hv⟩ := h
  obtain ⟨p, hp⟩ := listPerm_reindex hp
  refine ⟨p.symm.trans order, msg, fun x j => ?_⟩
  change (msg x).val (order (p.symm j)) = _
  rw [hv, hp, p.apply_symm_apply]

/-- A binary message with an added first coordinate is a scalar and a
message on the remaining coordinates. -/
def messageSplit (d : ℕ) : (Fin (d + 1) → F₂) ≃ₗ[F₂] F₂ × (Fin d → F₂) where
  toFun x := (x 0, x ∘ Fin.succ)
  invFun x := Fin.cons x.1 x.2
  left_inv x := by funext i; exact Fin.cases rfl (fun _ => rfl) i
  right_inv x := by cases x; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem liftMask_head {d : ℕ} (b : Bool) (x : BitVec d) :
    rowVector (liftMask b x) 0 = if b then 1 else 0 := by
  rw [rowVector, liftMask, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  cases b <;> simp

theorem liftMask_tail {d : ℕ} (b : Bool) (x : BitVec d) (i : Fin d) :
    rowVector (liftMask b x) i.succ = rowVector x i := by
  have hi : i.val < d + 1 := Nat.lt_succ_of_lt i.isLt
  simp only [rowVector, liftMask, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, Fin.val_succ,
    Nat.add_sub_cancel, BitVec.getLsbD_setWidth, Nat.succ_lt_succ i.isLt, hi, decide_true,
    Bool.true_and, Nat.not_lt_of_ge (Nat.one_le_iff_ne_zero.mpr (Nat.succ_ne_zero _)),
    decide_false, Bool.not_false]
  cases b <;> simp

theorem columnForm_liftMask {d : ℕ} (b : Bool) (a : BitVec d) (x : Fin (d + 1) → F₂) :
    columnForm (liftMask b a) x = (if b then (1 : F₂) else 0) * x 0 + columnForm a (x ∘ Fin.succ) := by
  rw [columnForm_apply, columnForm_apply, Fin.sum_univ_succ, liftMask_head]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [liftMask_tail]; rfl

private theorem supportType_card {ι : Type*} [Fintype ι] (w : ι → F₂) :
    Fintype.card {i // w i ≠ 0} = wordWeight w := by
  classical
  exact Fintype.card_of_subtype (univ.filter fun i => w i ≠ 0) (fun _ => by simp)

/-- A checked residual presentation lifts to the normalized systematic
columns after adding the selected word's support. -/
theorem ColumnPresentation.lift {ι : Type*} [Fintype ι] (C : Submodule F₂ (ι → F₂))
    {d k distance : ℕ} {w : ι → F₂} (hw : w ∈ C) (hC : MinWeight C distance)
    (hwt : wordWeight w = k + 1) (hbound : wordWeight w < 2 * distance)
    {outside : List (BitVec d)} (hres : ColumnPresentation (residualCode C w) outside) :
    ∃ labels : List (BitVec d), labels.length = k ∧ labels.Pairwise (fun a b => a.toNat ≤ b.toNat) ∧
      ColumnPresentation C (liftColumns outside labels) := by
  classical
  obtain ⟨outOrder, residualMsg, hres⟩ := hres
  have hpos : 0 < (univ.filter fun i => w i ≠ 0).card := by
    change 0 < wordWeight w
    rw [hwt]
    omega
  obtain ⟨p, hp⟩ := card_pos.mp hpos
  have hpn := (mem_filter.mp hp).2
  have hp₁ : w p = 1 := (eq_zero_or_one _).resolve_left hpn
  let S := {i : ι // w i ≠ 0}
  let raw : Fin (k + 1) ≃ S := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin]; exact (supportType_card w).trans hwt |>.symm)
  let p' : S := ⟨p, hpn⟩
  let e := (Equiv.swap 0 (raw.symm p')).trans raw
  have he : e 0 = p' := by simp [e]
  let z := (residualSplit hw hp₁ hC hbound).symm
  let msg := (messageSplit d).trans
    ((LinearEquiv.prodCongr (LinearEquiv.refl F₂ F₂) residualMsg).trans z)
  let form (j : Fin k) := (liftedForm hw hp₁ hC hbound (e j.succ).val).comp residualMsg.toLinearMap
  let flags := List.ofFn (columnFormMask ∘ form)
  have hlen : (liftColumns outside flags).length = k + 1 + outside.length := by
    simp [liftColumns, flags]
    omega
  let eqOutside : Outside w ≃ {i : ι // ¬ w i ≠ 0} :=
    Equiv.subtypeEquivRight (fun i => by simp)
  let comb : Fin (k + 1) ⊕ Fin outside.length ≃ ι :=
    (Equiv.sumCongr e (outOrder.trans eqOutside)).trans (Equiv.sumCompl (fun i : ι => w i ≠ 0))
  let order := (finCongr hlen).trans (finSumFinEquiv.symm.trans comb)
  have hCol : ColumnPresentation C (liftColumns outside flags) := by
    refine ⟨order, msg, ?_⟩
    intro x j
    have hmsg : msg x = z (x 0, residualMsg (x ∘ Fin.succ)) := rfl
    rw [hmsg]
    obtain ⟨i | i, hi⟩ := finSumFinEquiv.surjective (finCongr hlen j)
    · have hindex : j.val = i.val := congrArg Fin.val hi.symm
      have hord : order j = (e i).val := by
        change comb (finSumFinEquiv.symm (finCongr hlen j)) = _
        rw [← hi, finSumFinEquiv.symm_apply_apply]
        rfl
      rw [hord]
      refine Fin.cases ?_ (fun u => ?_) i hi hindex hord
      · intro _ hindex hord
        have hj : j = ⟨0, by omega⟩ := Fin.ext hindex
        have hHead : (liftColumns outside flags).get j = liftMask true (0 : BitVec d) := by
          rw [hj]
          change 1 = _
          simp [liftMask]
        rw [hHead, columnForm_liftMask]
        simp only [↓reduceIte, one_mul]
        change ((residualSplit hw hp₁ hC hbound).symm _).val (e 0).val = _
        rw [he]
        change ((residualSplit hw hp₁ hC hbound).symm _).val p = _
        rw [residualSplit_eval, hp₁, mul_one, liftedForm_at_pivot, LinearMap.zero_apply, add_zero]
        have hzero : (0 : BitVec d) = 0#d := rfl
        simp [columnForm_apply, hzero, rowVector_zero]
      · intro _ hindex hord
        have hj : j = ⟨u.val + 1, by rw [hlen]; have := u.isLt; omega⟩ := Fin.ext hindex
        have hInside : (liftColumns outside flags).get j = liftMask true (columnFormMask (form u)) := by
          have hh : u.val < (flags.map (liftMask true)).length := by simp [flags]
          rw [hj]
          have hvalid : u.val < (flags.map (liftMask true) ++ outside.map (liftMask false)).length :=
            hh.trans_le (by rw [List.length_append]; omega)
          change ((flags.map (liftMask true) ++ outside.map (liftMask false))[u.val]'hvalid) = _
          simp only [List.getElem_append_left hh, List.getElem_map, flags, List.getElem_ofFn, Function.comp_apply]
        have hw₁ : w (e u.succ).val = 1 := (eq_zero_or_one _).resolve_left (e u.succ).property
        rw [hInside, columnForm_liftMask, columnForm_mask]
        simp only [↓reduceIte, one_mul]
        change ((residualSplit hw hp₁ hC hbound).symm _).val (e u.succ).val = _
        rw [residualSplit_eval, hw₁, mul_one]
        rfl
    · have hindex : j.val = k + 1 + i.val := congrArg Fin.val hi.symm
      have hord : order j = (outOrder i).val := by
        change comb (finSumFinEquiv.symm (finCongr hlen j)) = _
        rw [← hi, finSumFinEquiv.symm_apply_apply]
        rfl
      have hOutside : (liftColumns outside flags).get j = liftMask false (outside.get i) := by
        have hj : j = ⟨k + i.val + 1, by rw [hlen]; have := i.isLt; omega⟩ :=
          Fin.ext (by change j.val = k + i.val + 1; omega)
        have hh : (flags.map (liftMask true)).length ≤ k + i.val := by simp [flags]
        rw [hj]
        have hvalid : k + i.val < (flags.map (liftMask true) ++ outside.map (liftMask false)).length := by
          simp [flags]
        change ((flags.map (liftMask true) ++ outside.map (liftMask false))[k + i.val]'hvalid) = _
        simp only [List.getElem_append_right hh, List.getElem_map, flags, List.length_map,
          List.length_ofFn, Nat.add_sub_cancel_left, List.get_eq_getElem]
      rw [hord, hOutside, columnForm_liftMask]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
      change ((residualSplit hw hp₁ hC hbound).symm _).val (outOrder i).val = _
      rw [residualSplit_eval_outside]
      exact hres _ i
  refine ⟨sortMasks flags, by simpa [flags] using (sortMasks_perm flags).length_eq,
    sortMasks_sorted _, hCol.perm ?_⟩
  exact (((sortMasks_perm flags).symm.map (liftMask true)).append_right _).cons _

end Lemmata.GF128Rank

end

/-! CodeColumnSemantics -/

@[expose] public section

namespace Lemmata.GF128Rank

open Finset LinearMap Module Submodule

set_option maxHeartbeats 0

private theorem setWidth_and {d e : ℕ} (a b : BitVec d) :
    (a &&& b).setWidth e = a.setWidth e &&& b.setWidth e := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp

/-- The arithmetic in the packed code checks computes the actual binary
linear form on its message vector. -/
theorem codeDot_spec {d : ℕ} (hd : d ≤ 7) (a b : BitVec d) :
    (if codeDot a b then (1 : F₂) else 0) = columnForm a (rowVector b) := by
  rw [codeDot, setWidth_and, dotSeven_spec, columnForm_apply]
  let e : Fin d ⊕ Fin (7 - d) ≃ Fin 7 := finSumFinEquiv.trans (finCongr (by omega))
  let f (i : Fin 7) : F₂ := rowVector (a.setWidth 7) i * rowVector (b.setWidth 7) i
  change (∑ i, f i) = _
  rw [← Equiv.sum_comp e f, Fintype.sum_sum_type]
  have he₁ (x : BitVec d) (i : Fin d) : rowVector (x.setWidth 7) (e (Sum.inl i)) = rowVector x i := by
    have hi : i.val < 7 := i.isLt.trans_le hd
    change (if (x.setWidth 7).getLsbD i.val then (1 : F₂) else 0) = _
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, rowVector]
  have he₂ (x : BitVec d) (i : Fin (7 - d)) : rowVector (x.setWidth 7) (e (Sum.inr i)) = 0 := by
    have ho : x.getLsbD (d + i.val) = false := BitVec.getLsbD_of_ge x _ (by omega)
    change (if (x.setWidth 7).getLsbD (d + i.val) then (1 : F₂) else 0) = _
    simp only [BitVec.getLsbD_setWidth, ho, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  simp only [f, he₁, he₂, zero_mul, sum_const_zero, add_zero]

theorem codeDot_comm {d : ℕ} (a b : BitVec d) : codeDot a b = codeDot b a := by
  rw [codeDot, codeDot, BitVec.and_comm]

theorem length_filter_get {α : Type*} (xs : List α) (p : α → Bool) :
    (xs.filter p).length = (univ.filter fun i : Fin xs.length => p (xs.get i) = true).card := by
  classical
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [card_filter]
    change (List.filter p (a :: xs)).length =
      ∑ i : Fin (xs.length + 1), if p ((a :: xs).get i) = true then 1 else 0
    rw [Fin.sum_univ_succ, ← card_filter]
    change (List.filter p (a :: xs)).length = (if p a = true then 1 else 0) +
      (univ.filter fun i : Fin xs.length => p (xs.get i) = true).card
    rw [← ih]
    cases hp : p a <;> simp [hp, Nat.add_comm]

/-- Packed weights coincide with the weights of actual codewords in a
column presentation. -/
theorem codeWordWeight_spec {ι : Type*} [Fintype ι] {d : ℕ} (hd : d ≤ 7)
    (C : Submodule F₂ (ι → F₂)) (xs : List (BitVec d)) (order : Fin xs.length ≃ ι)
    (msg : (Fin d → F₂) ≃ₗ[F₂] ↥C)
    (h : ∀ x j, (msg x).val (order j) = columnForm (xs.get j) x)
    (x : BitVec d) : codeWordWeight xs x = wordWeight (msg (rowVector x)).val := by
  unfold codeWordWeight wordWeight
  rw [length_filter_get]
  apply card_bij (fun i _ => order i)
  · intro i hi
    apply mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hp := (mem_filter.mp hi).2
    rw [h, ← codeDot_spec hd, codeDot_comm, hp]
    exact one_ne_zero
  · intro i _ j _ he
    exact order.injective he
  · intro j hj
    obtain ⟨i, rfl⟩ := order.surjective j
    have hv := (mem_filter.mp hj).2
    rw [h, ← codeDot_spec hd, codeDot_comm] at hv
    change (if codeDot x (xs.get i) then (1 : F₂) else 0) ≠ 0 at hv
    cases hp : codeDot x (xs.get i)
    · rw [hp] at hv
      exact (hv rfl).elim
    · exact ⟨i, mem_filter.mpr ⟨mem_univ _, hp⟩, rfl⟩

/-- The coordinate dot product, viewed as a linear equivalence into the dual. -/
noncomputable def coordinatePairing (d : ℕ) : (Fin d → F₂) ≃ₗ[F₂] Module.Dual F₂ (Fin d → F₂) :=
  (Pi.basisFun F₂ (Fin d)).dualBasis.equivFun.symm

theorem coordinatePairing_apply {d : ℕ} (x y : Fin d → F₂) :
    coordinatePairing d x y = ∑ i, x i * y i := by
  let β := Pi.basisFun F₂ (Fin d)
  change β.dualBasis.equivFun.symm x y = _
  rw [Basis.equivFun_symm_apply, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply, smul_eq_mul, Basis.dualBasis_apply]
  rfl

set_option maxHeartbeats 1000000 in
/-- An invertible linear change in the column coordinates is compensated by
the inverse action on message covectors. -/
theorem ColumnPresentation.transport {ι : Type*} {C : Submodule F₂ (ι → F₂)} {d : ℕ}
    {xs ys : List (BitVec d)} (h : ColumnPresentation C xs) (T : (Fin d → F₂) ≃ₗ[F₂] (Fin d → F₂))
    (hp : ((xs.map rowVector).map T).Perm (ys.map rowVector)) : ColumnPresentation C ys := by
  obtain ⟨order, msg, hv⟩ := h
  obtain ⟨p, hp⟩ := listPerm_reindex hp
  let e₁ := finCongr (show ((xs.map rowVector).map T).length = xs.length by simp)
  let e₂ := finCongr (show ys.length = (ys.map rowVector).length by simp)
  let q := e₂.trans (p.symm.trans (e₁.trans order))
  let dual := T.dualMap
  let msgChange : (Fin d → F₂) ≃ₗ[F₂] ↥C :=
    ((coordinatePairing d).trans (dual.trans (coordinatePairing d).symm)).trans msg
  refine ⟨q, msgChange, ?_⟩
  intro x j
  let i := e₁ (p.symm (e₂ j))
  have hh := hp (p.symm (e₂ j))
  rw [Equiv.apply_symm_apply] at hh
  have hcol : T (rowVector (xs.get i)) = rowVector (ys.get j) := by
    simpa only [List.get_eq_getElem, List.getElem_map, i, e₁, e₂, finCongr_apply, Fin.val_cast] using hh
  let u : Fin d → F₂ := (coordinatePairing d).symm (dual (coordinatePairing d x))
  change (msg u).val (order i) = _
  rw [hv, columnForm_apply, columnForm_apply, ← hcol]
  have he : coordinatePairing d u = dual (coordinatePairing d x) := LinearEquiv.apply_symm_apply _ _
  have hh := DFunLike.congr_fun he (rowVector (xs.get i))
  change coordinatePairing d u (rowVector (xs.get i)) = coordinatePairing d x (T (rowVector (xs.get i))) at hh
  simpa only [coordinatePairing_apply, mul_comm] using hh

end Lemmata.GF128Rank

end
