module

public import Lemmata.GF128Rank.PackedCodes
public import Lemmata.GF128Rank.SystematicResidual
public import Lemmata.GF128Rank.ListReindex
public import Mathlib.Logic.Equiv.Sum

@[expose] public section

namespace Lemmata.GF128Rank

open Finset LinearMap Module Submodule

/-- A generator given by its column forms and an arbitrary coordinate order. -/
def ColumnPresentation {ι : Type*} (C : Submodule F₂ (ι → F₂)) {d : ℕ}
    (columns : List (BitVec d)) : Prop :=
  ∃ (order : Fin columns.length ≃ ι) (msg : (Fin d → F₂) ≃ₗ[F₂] C),
    ∀ x j, (msg x).val (order j) = columnForm (columns.get j) x

/-- A systematic parity presentation consists of a placement of its four
unit columns and its five additional columns in the code coordinates. -/
def SystematicParity {ι : Type*} [DecidableEq ι] (C : Submodule F₂ (ι → F₂))
    (tail : Fin 5 → BitVec 4) : Prop :=
  ∃ (H : (ι → F₂) →ₗ[F₂] (Fin 4 → F₂)) (order : Fin 4 ⊕ Fin 5 ≃ ι),
    ker H = C ∧
    (∀ i, H (Pi.single (order (Sum.inl i)) (1 : F₂)) = Pi.single i (1 : F₂)) ∧
    (∀ j, H (Pi.single (order (Sum.inr j)) (1 : F₂)) = rowVector (tail j))

/-- Order a systematic check's pivot and nonpivot positions. -/
theorem systematic_parity_exists_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule F₂ (ι → F₂)) (hcard : Fintype.card ι = 9)
    (hC : finrank F₂ C = 5) (hmin : MinWeight C 2) :
    ∃ tail : Fin 5 → BitVec 4, (∀ j, tail j ≠ 0) ∧ SystematicParity C tail := by
  obtain ⟨H, e, hker, hn, hunit⟩ := nine_five_systematic_parity_check_card C hcard hC hmin
  let S : Finset ι := univ.image e
  let T : Finset ι := univ \ S
  have hS : S.card = 4 := by simp [S, card_image_of_injective _ e.injective]
  have hT : T.card = 5 := by simp [T, card_sdiff_of_subset (subset_univ S), hS, hcard]
  have hsource : Set.range e = {j | j ∈ S} := by ext j; simp [S]
  let p : Fin 4 ≃ {j : ι // j ∈ S} :=
    (Equiv.ofInjective e e.injective).trans (Equiv.subtypeEquivRight (fun i => Set.ext_iff.mp hsource i))
  let q : Fin 5 ≃ {j : ι // j ∉ S} := (Finset.equivFinOfCardEq hT).symm.trans
    (Equiv.subtypeEquivRight (fun i => by simp [T]))
  let order := (Equiv.sumCongr p q).trans (Equiv.sumCompl (fun j => j ∈ S))
  let tail j := packCoordinates (H (Pi.single (order (Sum.inr j)) (1 : F₂)))
  refine ⟨tail, ?_, H, order, hker, ?_, ?_⟩
  · intro j hz
    have hh := congrArg rowVector hz
    rw [rowVector_packCoordinates] at hh
    exact hn _ (hh.trans rowVector_zero)
  · exact hunit
  · intro j
    exact (rowVector_packCoordinates _).symm

theorem systematic_parity_exists (C : Submodule F₂ (Fin 9 → F₂))
    (hC : finrank F₂ C = 5) (hmin : MinWeight C 2) :
    ∃ tail : Fin 5 → BitVec 4, (∀ j, tail j ≠ 0) ∧ SystematicParity C tail :=
  systematic_parity_exists_card C (Fintype.card_fin _) hC hmin

theorem systematic_generator_length (t : Fin 5 → BitVec 4) :
    (systematicGenerator t).length = 9 := by simp [systematicGenerator]

private theorem systematic_at_left (t : Fin 5 → BitVec 4) (i : Fin 4) (j : Fin 5) :
    rowVector ((systematicGenerator t).get ⟨i.val, by rw [systematic_generator_length]; omega⟩) j =
      rowVector (t j) i := by
  have hi : i.val < (List.ofFn fun i : Fin 4 => packBits fun j : Fin 5 => (t j).getLsbD i.val).length := by simp
  simp only [List.get_eq_getElem, systematicGenerator, List.getElem_append_left hi,
    List.getElem_ofFn, rowVector_packBits]
  rfl

private theorem systematic_at_right (t : Fin 5 → BitVec 4) (i j : Fin 5) :
    rowVector ((systematicGenerator t).get ⟨4 + i.val, by rw [systematic_generator_length]; omega⟩) j =
      (Pi.single i (1 : F₂) : Fin 5 → F₂) j := by
  have hi : (List.ofFn fun i : Fin 4 => packBits fun j : Fin 5 => (t j).getLsbD i.val).length ≤ 4 + i.val := by simp
  simp only [List.get_eq_getElem, systematicGenerator, List.getElem_append_right hi, List.getElem_ofFn]
  rw [List.length_ofFn, Nat.add_sub_cancel_left]
  exact congrFun (rowVector_unitMask i) j

/-- Solving the unit parity equations yields the systematic generator
columns. The last five coordinates are free. -/
theorem systematic_generator_presents {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule F₂ (ι → F₂)) (tail : Fin 5 → BitVec 4) (h : SystematicParity C tail) :
    ColumnPresentation C (systematicGenerator tail) := by
  obtain ⟨H, order, hker, h₁, h₂⟩ := h
  let y (x : Fin 5 → F₂) : ι → F₂ :=
    Sum.elim (fun i : Fin 4 => ∑ j : Fin 5, x j * rowVector (tail j) i) x ∘ order.symm
  have hexpand (v : ι → F₂) : H v =
      (fun i : Fin 4 => v (order (Sum.inl i))) + ∑ j : Fin 5, v (order (Sum.inr j)) • rowVector (tail j) := by
    have hV : (∑ i : ι, v i • Pi.single i (1 : F₂)) = v := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, ← ite_mul, Finset.sum_ite_eq']
    conv_lhs => rw [← hV, map_sum]
    rw [← order.sum_comp, Fintype.sum_sum_type]
    simp only [map_smul, h₁, h₂, Function.comp_apply]
    congr 1
    funext i
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, ← ite_mul, Finset.sum_ite_eq']
  have hy (x : Fin 5 → F₂) : y x ∈ C := by
    rw [← hker, LinearMap.mem_ker, hexpand]
    funext i
    simp only [y, Pi.add_apply, Finset.sum_apply, Function.comp_apply, Equiv.symm_apply_apply,
      Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact CharTwo.add_self_eq_zero _
  let projection : C →ₗ[F₂] (Fin 5 → F₂) := {
    toFun := fun v i => v.val (order (Sum.inr i))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  have hsurj : Function.Surjective projection := fun x => ⟨⟨y x, hy x⟩, by
    funext j
    change y x (order (Sum.inr j)) = x j
    exact congrArg (Sum.elim (fun i : Fin 4 => ∑ j : Fin 5, x j * rowVector (tail j) i) x)
      (order.symm_apply_apply (Sum.inr j))⟩
  have hinj : Function.Injective projection := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro v hv
    apply Subtype.ext
    have hV : H v.val = 0 := LinearMap.mem_ker.mp (hker.symm ▸ v.property)
    have hp : ∀ j, v.val (order (Sum.inr j)) = 0 := fun j => congrFun (LinearMap.mem_ker.mp hv) j
    rw [hexpand] at hV
    simp only [hp, zero_smul, sum_const_zero, add_zero] at hV
    funext i
    obtain ⟨j, rfl⟩ := order.surjective i
    cases j with
    | inl j => exact congrFun hV j
    | inr j => exact hp j
  let msg := (LinearEquiv.ofBijective projection ⟨hinj, hsurj⟩).symm
  have hmsg (x : Fin 5 → F₂) : (msg x).val = y x := by
    have he : msg x = ⟨y x, hy x⟩ := hinj (by
      change (LinearEquiv.ofBijective projection ⟨hinj, hsurj⟩) (msg x) = projection ⟨y x, hy x⟩
      rw [LinearEquiv.apply_symm_apply]
      funext j
      change x j = y x (order (Sum.inr j))
      simp [y])
    exact congrArg Subtype.val he
  let u := finSumFinEquiv (m := 4) (n := 5)
  let z := (finCongr (systematic_generator_length tail)).trans ((u.symm).trans order)
  refine ⟨z, msg, ?_⟩
  intro x j
  rw [hmsg, columnForm_apply]
  obtain ⟨i | i, hi⟩ := u.surjective (finCongr (systematic_generator_length tail) j)
  · have hz : z j = order (Sum.inl i) := by
      change order (u.symm (finCongr _ j)) = _
      rw [← hi, u.symm_apply_apply]
    have he : j.val = i.val := congrArg Fin.val hi.symm
    rw [hz]
    simp only [y, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
    apply sum_congr rfl
    intro j' _
    have hidx : j = ⟨i.val, by rw [systematic_generator_length]; omega⟩ := Fin.ext he
    rw [hidx, systematic_at_left, mul_comm]
  · have hz : z j = order (Sum.inr i) := by
      change order (u.symm (finCongr _ j)) = _
      rw [← hi, u.symm_apply_apply]
    have he : j.val = 4 + i.val := congrArg Fin.val hi.symm
    have hidx : j = ⟨4 + i.val, by rw [systematic_generator_length]; omega⟩ := Fin.ext he
    rw [hz, hidx]
    simp only [y, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, systematic_at_right]
    symm
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hne
      simp [Pi.single_apply, hne]
    · simp

end Lemmata.GF128Rank
