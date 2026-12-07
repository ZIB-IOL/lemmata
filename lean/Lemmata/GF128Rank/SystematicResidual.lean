module

public import Lemmata.GF128Rank.ResidualCode
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! ResidualLift -/

@[expose] public section

namespace Lemmata.GF128Rank

open LinearMap Module Submodule

/-- The selected support coordinate together with the punctured word. -/
def residualSplitMap {ι : Type*} (C : Submodule F₂ (ι → F₂)) (w : ι → F₂) (j : ι) :
    C →ₗ[F₂] F₂ × residualCode C w :=
  ((LinearMap.proj j).comp C.subtype).prod ((residualMap C w).rangeRestrict)

private theorem residualMap_chosen_word {ι : Type*} {C : Submodule F₂ (ι → F₂)}
    {w : ι → F₂} (hw : w ∈ C) : residualMap C w ⟨w, hw⟩ = 0 := by
  funext i
  exact i.property

theorem residualSplitMap_chosen_word {ι : Type*} {C : Submodule F₂ (ι → F₂)}
    {w : ι → F₂} (hw : w ∈ C) {j : ι} (hj : w j = 1) :
    residualSplitMap C w j ⟨w, hw⟩ = (1, 0) := by
  apply Prod.ext hj
  apply Subtype.ext
  exact residualMap_chosen_word hw

theorem residualSplitMap_bijective {ι : Type*} [Fintype ι] {C : Submodule F₂ (ι → F₂)}
    {w : ι → F₂} (hw : w ∈ C) {j : ι} (hj : w j = 1) {d : ℕ}
    (hC : MinWeight C d) (hd : wordWeight w < 2 * d) :
    Function.Bijective (residualSplitMap C w j) := by
  constructor
  · intro x y hxy
    let z := x - y
    have hz : residualSplitMap C w j z = 0 := by
      rw [show z = x - y from rfl, map_sub, hxy, sub_self]
    have hz₁ : z.val j = 0 := congrArg Prod.fst hz
    have hk : z ∈ ker (residualMap C w) := congrArg Subtype.val (congrArg Prod.snd hz)
    rw [residualMap_ker_eq_span hw hC hd] at hk
    obtain ⟨a, ha⟩ := mem_span_singleton.mp hk
    have hc : a * w j = z.val j := congrFun (congrArg Subtype.val ha) j
    rw [hj, mul_one, hz₁] at hc
    rw [hc, zero_smul] at ha
    exact sub_eq_zero.mp ha.symm
  · rintro ⟨b, v⟩
    obtain ⟨x, hx⟩ := v.property
    let t := b - x.val j
    refine ⟨x + t • (⟨w, hw⟩ : C), ?_⟩
    rw [map_add, map_smul, residualSplitMap_chosen_word hw hj]
    apply Prod.ext
    · change x.val j + t * 1 = b
      simp [t]
    · apply Subtype.ext
      change residualMap C w x + t • (0 : Outside w → F₂) = v.val
      simpa only [smul_zero, add_zero] using hx

/-- A residual word and one binary coefficient give unique coordinates in a
lift. The selected support coordinate is the coefficient of the chosen word. -/
noncomputable def residualSplit {ι : Type*} [Fintype ι] {C : Submodule F₂ (ι → F₂)}
    {w : ι → F₂} (hw : w ∈ C) {j : ι} (hj : w j = 1) {d : ℕ}
    (hC : MinWeight C d) (hd : wordWeight w < 2 * d) : C ≃ₗ[F₂] F₂ × residualCode C w :=
  LinearEquiv.ofBijective (residualSplitMap C w j) (residualSplitMap_bijective hw hj hC hd)

/-- In an inverse residual step each position has one residual form. The
form at the selected support position is zero. -/
noncomputable def liftedForm {ι : Type*} [Fintype ι] {C : Submodule F₂ (ι → F₂)}
    {w : ι → F₂} (hw : w ∈ C) {j : ι} (hj : w j = 1) {d : ℕ}
    (hC : MinWeight C d) (hd : wordWeight w < 2 * d) (i : ι) :
    residualCode C w →ₗ[F₂] F₂ :=
  (LinearMap.proj i).comp (C.subtype.comp ((residualSplit hw hj hC hd).symm.toLinearMap.comp
    (LinearMap.inr F₂ F₂ (residualCode C w))))

theorem liftedForm_at_pivot {ι : Type*} [Fintype ι] {C : Submodule F₂ (ι → F₂)}
    {w : ι → F₂} (hw : w ∈ C) {j : ι} (hj : w j = 1) {d : ℕ}
    (hC : MinWeight C d) (hd : wordWeight w < 2 * d) :
    liftedForm hw hj hC hd j = 0 := by
  ext v
  have hh := congrArg Prod.fst ((residualSplit hw hj hC hd).apply_symm_apply ((0 : F₂), v))
  exact hh

/-- On the deleted support the mask is a residual form with the selected
word coefficient added. Outside it the coordinate is simply punctured. -/
theorem residualSplit_eval {ι : Type*} [Fintype ι] {C : Submodule F₂ (ι → F₂)}
    {w : ι → F₂} (hw : w ∈ C) {j : ι} (hj : w j = 1) {d : ℕ}
    (hC : MinWeight C d) (hd : wordWeight w < 2 * d)
    (b : F₂) (v : residualCode C w) (i : ι) :
    ((residualSplit hw hj hC hd).symm (b, v)).val i =
      b * w i + liftedForm hw hj hC hd i v := by
  let e := residualSplit hw hj hC hd
  have hW : e.symm (1, 0) = (⟨w, hw⟩ : C) := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (residualSplitMap_chosen_word hw hj).symm
  have hp : (b, v) = b • ((1 : F₂), (0 : residualCode C w)) + (0, v) := by
    ext <;> simp
  change (e.symm (b, v)).val i = _
  rw [hp, map_add, map_smul, hW]
  rfl

theorem residualSplit_eval_outside {ι : Type*} [Fintype ι] {C : Submodule F₂ (ι → F₂)}
    {w : ι → F₂} (hw : w ∈ C) {j : ι} (hj : w j = 1) {d : ℕ}
    (hC : MinWeight C d) (hd : wordWeight w < 2 * d)
    (b : F₂) (v : residualCode C w) (i : Outside w) :
    ((residualSplit hw hj hC hd).symm (b, v)).val i.val = v.val i := by
  have hh := congrArg (fun z : F₂ × residualCode C w => z.2.val i)
    ((residualSplit hw hj hC hd).apply_symm_apply (b, v))
  exact hh

end Lemmata.GF128Rank

end

/-! SystematicResidual -/

@[expose] public section

namespace Lemmata.GF128Rank

open Finset LinearMap Module Submodule

private theorem unitWord_weight {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    wordWeight (Pi.single i (1 : F₂) : ι → F₂) = 1 := by
  classical
  have h : (univ.filter fun j => (Pi.single i (1 : F₂) : ι → F₂) j ≠ 0) = {i} := by
    ext j
    simp [Pi.single_apply, eq_comm]
  unfold wordWeight
  rw [h, card_singleton]

/-- Every length-nine, dimension-five binary code of minimum at least two
has a four-row parity check with four unit columns and no zero column. -/
theorem nine_five_systematic_parity_check_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule F₂ (ι → F₂)) (hcard : Fintype.card ι = 9)
    (hC : finrank F₂ C = 5) (hmin : MinWeight C 2) :
    ∃ (H : (ι → F₂) →ₗ[F₂] (Fin 4 → F₂)) (i : Fin 4 ↪ ι),
      ker H = C ∧ (∀ j, H (Pi.single j (1 : F₂)) ≠ 0) ∧
      ∀ j, H (Pi.single (i j) (1 : F₂)) = Pi.single j (1 : F₂) := by
  classical
  let Q := (ι → F₂) ⧸ C
  have hdimQ : finrank F₂ Q = 4 := by
    have hh := C.finrank_quotient_add_finrank
    rw [hC, Module.finrank_fintype_fun_eq_card, hcard] at hh
    exact Nat.eq_sub_of_add_eq hh
  let u := Pi.basisFun F₂ ι
  let v : ι → Q := C.mkQ ∘ u
  have hV : span F₂ (Set.range v) = ⊤ := by
    rw [show v = C.mkQ ∘ u from rfl, Set.range_comp, ← Submodule.map_span, u.span_eq, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr C.mkQ_surjective
  obtain ⟨s, hsV, _, hspan, hind⟩ := exists_finset_span_eq_linearIndepOn F₂ (Set.range v)
  have hc : s.card = 4 := by
    let j : s → Q := Subtype.val
    have hfin := finrank_span_eq_card (R := F₂) (ι := s) (b := j) hind
    have hs : Set.range j = (s : Set Q) := Subtype.range_coe
    rw [hs, hspan, hV, finrank_top, hdimQ, Fintype.card_coe] at hfin
    exact hfin.symm
  let f := (Finset.equivFinOfCardEq hc).symm
  have hex (j : Fin 4) : ∃ k, v k = (f j).val := hsV (f j).property
  choose i hi using hex
  have hiinj : Function.Injective i := fun j k h =>
    f.injective (Subtype.ext ((hi j).symm.trans ((congrArg v h).trans (hi k))))
  have hLIN : LinearIndependent F₂ (v ∘ i) := by
    have hf : v ∘ i = Subtype.val ∘ f := funext hi
    rw [hf]
    exact hind.comp _ f.injective
  let B := basisOfLinearIndependentOfCardEqFinrank' (v ∘ i) hLIN (by simp [hdimQ])
  have hB (j : Fin 4) : B j = v (i j) :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' (v ∘ i) hLIN _) j
  let H := B.equivFun.toLinearMap.comp C.mkQ
  refine ⟨H, ⟨i, hiinj⟩, ?_, ?_, ?_⟩
  · ext x
    rw [LinearMap.mem_ker]
    change B.equivFun (C.mkQ x) = 0 ↔ x ∈ C
    exact ⟨fun h => (Quotient.mk_eq_zero C).mp (B.equivFun.injective (h.trans B.equivFun.map_zero.symm)),
      fun h => by
        have hh : C.mkQ x = 0 := (Quotient.mk_eq_zero C).mpr h
        rw [hh, map_zero]⟩
  · intro j hz
    have h0 := B.equivFun.injective (hz.trans B.equivFun.map_zero.symm)
    have hmem := (Quotient.mk_eq_zero C).mp h0
    have hne : (Pi.single j (1 : F₂) : ι → F₂) ≠ 0 := by
      intro h
      have hh := congrFun h j
      simp at hh
    have hl := hmin _ hmem hne
    rw [unitWord_weight] at hl
    omega
  · intro j
    change B.equivFun (C.mkQ (Pi.single (i j) (1 : F₂))) = _
    have hv (k : ι) : v k = C.mkQ (Pi.single k (1 : F₂)) := by
      simp [v, u, Pi.basisFun_apply]
    rw [← hv]
    rw [← hB, Basis.equivFun_apply, Basis.repr_self]
    funext k
    by_cases h : j = k <;> simp [h, Finsupp.single_apply, Pi.single_apply, eq_comm]

theorem nine_five_systematic_parity_check (C : Submodule F₂ (Fin 9 → F₂))
    (hC : finrank F₂ C = 5) (hmin : MinWeight C 2) :
    ∃ (H : (Fin 9 → F₂) →ₗ[F₂] (Fin 4 → F₂)) (i : Fin 4 ↪ Fin 9),
      ker H = C ∧ (∀ j, H (Pi.single j (1 : F₂)) ≠ 0) ∧
      ∀ j, H (Pi.single (i j) (1 : F₂)) = Pi.single j (1 : F₂) :=
  nine_five_systematic_parity_check_card C (Fintype.card_fin _) hC hmin

end Lemmata.GF128Rank

end
