module

public import Lemmata.GF128Rank.Field
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Tensor -/

@[expose] public section

namespace Lemmata.GF128Rank

abbrev Coordinates := Fin 7 → F₂

/-- Coefficients of the product of the basis vectors with indices `i` and `j`. -/
def tensor (i j k : Fin 7) : F₂ :=
  let d := i.val + j.val
  if d < 7 then
    if k.val = d then 1 else 0
  else
    (if k.val = d - 7 then 1 else 0) + (if k.val = d - 6 then 1 else 0)

/-- Existence of a sum of `r` pure tensors for the fixed multiplication tensor. -/
def TensorRankLE (r : ℕ) : Prop :=
  ∃ a b c : Fin r → Coordinates,
    ∀ i j k, tensor i j k = ∑ s, a s i * b s j * c s k

theorem TensorRankLE.mono {r n : ℕ} (h : TensorRankLE r) (hrn : r ≤ n) : TensorRankLE n := by
  obtain ⟨a, b, c, h⟩ := h
  have hn : n = r + (n - r) := (Nat.add_sub_of_le hrn).symm
  rw [hn]
  refine ⟨Fin.append a (fun _ _ => 0), Fin.append b (fun _ _ => 0),
    Fin.append c (fun _ _ => 0), ?_⟩
  intro i j k
  rw [h, Fin.sum_univ_add]
  simp

/-- Existence of a bilinear multiplication algorithm with `r` terms. -/
def BilinearRankLE (r : ℕ) : Prop :=
  ∃ (a b : Fin r → GF128 →ₗ[F₂] F₂) (c : Fin r → GF128),
    ∀ x y, x * y = ∑ s, (a s x * b s y) • c s

private theorem t_pow_seven : t ^ 7 = t + 1 := by
  have h : t ^ 7 + t + 1 = 0 := by
    have hm : AdjoinRoot.mk modulus (Polynomial.X ^ 7 + Polynomial.X + 1) = 0 :=
      AdjoinRoot.mk_self
    simpa [t, map_add, map_pow, map_one] using hm
  apply eq_of_sub_eq_zero
  rwa [CharTwo.sub_eq_add, ← add_assoc]

theorem powerBasis_apply (i : Fin 7) : powerBasis i = t ^ i.val := by
  simp [powerBasis, t, finCongr]

private theorem coordinate_power {n : ℕ} (hn : n < 7) (k : Fin 7) :
    powerBasis.equivFun (t ^ n) k = if k.val = n then 1 else 0 := by
  let i : Fin 7 := ⟨n, hn⟩
  rw [← powerBasis_apply i]
  simp [i, Fin.ext_iff, eq_comm]

theorem tensor_eq_coordinates (i j k : Fin 7) :
    tensor i j k = powerBasis.equivFun (powerBasis i * powerBasis j) k := by
  rw [powerBasis_apply, powerBasis_apply, ← pow_add]
  set d := i.val + j.val with hd
  have hmax : d ≤ 12 := by omega
  change (if d < 7 then (if k.val = d then 1 else 0)
    else (if k.val = d - 7 then 1 else 0) + (if k.val = d - 6 then 1 else 0)) = _
  by_cases h : d < 7
  · rw [ite_eq_left h, coordinate_power h]
  · rw [ite_eq_right h]
    have h₁ : d - 7 < 7 := by omega
    have h₂ : d - 6 < 7 := by omega
    have hh : t ^ d = t ^ (d - 7) + t ^ (d - 6) := by
      calc
        t ^ d = t ^ (d - 7) * t ^ 7 := by rw [← pow_add]; congr 1; omega
        _ = t ^ (d - 7) * (t + 1) := by rw [t_pow_seven]
        _ = t ^ (d - 7) + t ^ (d - 6) := by
          rw [mul_add, mul_one, ← pow_succ, add_comm]
          congr 2
          omega
    rw [hh, map_add, Pi.add_apply, coordinate_power h₁, coordinate_power h₂]

/-- Every linear form is determined by its independent seven coefficients. -/
noncomputable def linearForm (a : Coordinates) : GF128 →ₗ[F₂] F₂ :=
  powerBasis.constr F₂ a

@[simp] theorem linearForm_apply_basis (a : Coordinates) (i : Fin 7) :
    linearForm a (powerBasis i) = a i := by
  simp [linearForm]

private noncomputable def algorithm
    {r : ℕ} (a b : Fin r → GF128 →ₗ[F₂] F₂) (c : Fin r → GF128) :
    GF128 →ₗ[F₂] GF128 →ₗ[F₂] GF128 :=
  ∑ s, (a s).smulRight ((b s).smulRight (c s))

private theorem algorithm_apply {r : ℕ} (a b : Fin r → GF128 →ₗ[F₂] F₂)
    (c : Fin r → GF128) (x y : GF128) :
    algorithm a b c x y = ∑ s, (a s x * b s y) • c s := by
  simp [algorithm, LinearMap.sum_apply, mul_smul]

theorem tensorRankLE_iff_bilinearRankLE (r : ℕ) : TensorRankLE r ↔ BilinearRankLE r := by
  constructor
  · rintro ⟨a, b, c, h⟩
    let a' := fun s => linearForm (a s)
    let b' := fun s => linearForm (b s)
    let c' := fun s => powerBasis.equivFun.symm (c s)
    refine ⟨a', b', c', ?_⟩
    have heq : Algebra.lmul F₂ GF128 = algorithm a' b' c' := by
      apply powerBasis.ext
      intro i
      apply powerBasis.ext
      intro j
      apply powerBasis.equivFun.injective
      funext k
      change powerBasis.equivFun (powerBasis i * powerBasis j) k =
        powerBasis.equivFun (algorithm a' b' c' (powerBasis i) (powerBasis j)) k
      rw [← tensor_eq_coordinates, algorithm_apply]
      rw [h i j k, map_sum, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro s _
      rw [map_smul]
      change _ = (linearForm (a s) (powerBasis i) * linearForm (b s) (powerBasis j)) *
        powerBasis.equivFun (powerBasis.equivFun.symm (c s)) k
      rw [LinearEquiv.apply_symm_apply, linearForm_apply_basis, linearForm_apply_basis]
    intro x y
    simpa [algorithm_apply] using DFunLike.congr_fun (DFunLike.congr_fun heq x) y
  · rintro ⟨a, b, c, h⟩
    refine ⟨fun s i => a s (powerBasis i), fun s j => b s (powerBasis j),
      fun s => powerBasis.equivFun (c s), ?_⟩
    intro i j k
    rw [tensor_eq_coordinates, h]
    simp [map_sum, map_smul, Finset.sum_apply]

end Lemmata.GF128Rank

end

/-! Slices -/

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule

abbrev Operator := GF128 →ₗ[F₂] GF128

/-- Left multiplication as a linear map into the space of operators. -/
noncomputable def slice : GF128 →ₗ[F₂] Operator :=
  (Algebra.lmul F₂ GF128).toLinearMap

@[simp] theorem slice_apply (x y : GF128) : slice x y = x * y := rfl

/-- The subspace of all multiplication operators. -/
noncomputable def sliceSpace : Submodule F₂ Operator := LinearMap.range slice

/-- Operators of rank at most one. On an independent family these have rank one. -/
def IsRankOne (A : Operator) : Prop :=
  ∃ (b : GF128 →ₗ[F₂] F₂) (c : GF128), A = b.smulRight c

theorem slice_injective : Function.Injective slice := Algebra.lmul_injective

theorem finrank_GF128 : Module.finrank F₂ GF128 = 7 := by
  rw [Module.finrank_eq_card_basis powerBasis, Fintype.card_fin]

theorem finrank_sliceSpace : Module.finrank F₂ sliceSpace = 7 := by
  rw [sliceSpace, LinearMap.finrank_range_of_inj slice_injective, finrank_GF128]

noncomputable instance : Module.Finite F₂ GF128 := Module.Finite.of_basis powerBasis

theorem finrank_operator : Module.finrank F₂ Operator = 49 := by
  rw [Module.finrank_linearMap, finrank_GF128]

/-- Coefficients for a linear family of slices extend from a basis to the
entire first-input space. -/
theorem sliceCoefficients_of_span {r : ℕ} {ι V : Type*}
    [AddCommGroup V] [Module F₂ V] (basis : Basis ι F₂ V)
    (m : V →ₗ[F₂] Operator) (A : Fin r → Operator)
    (hs : LinearMap.range m ≤ span F₂ (Set.range A)) :
    ∃ a : Fin r → V →ₗ[F₂] F₂, ∀ x, m x = ∑ i, a i x • A i := by
  classical
  have hex (j : ι) : ∃ w : Fin r → F₂, ∑ i, w i • A i = m (basis j) :=
    (mem_span_range_iff_exists_fun F₂).1 (hs ⟨basis j, rfl⟩)
  choose w hw using hex
  let a (i : Fin r) : V →ₗ[F₂] F₂ := basis.constr F₂ (fun j => w j i)
  refine ⟨a, fun x => ?_⟩
  have hlinear : m = ∑ i, (a i).smulRight (A i) := by
    apply basis.ext
    intro j
    simpa only [LinearMap.sum_apply, LinearMap.smulRight_apply, a, Basis.constr_basis]
      using (hw j).symm
  simpa only [LinearMap.sum_apply, LinearMap.smulRight_apply] using DFunLike.congr_fun hlinear x

/-- A rank-one spanning family gives an algorithm with those same operators. -/
theorem decomposition_of_sliceSpan_with_terms {r : ℕ} {ι V : Type*}
    [AddCommGroup V] [Module F₂ V] (basis : Basis ι F₂ V)
    (m : V →ₗ[F₂] Operator) (A : Fin r → Operator) (hA : ∀ i, IsRankOne (A i))
    (hs : LinearMap.range m ≤ span F₂ (Set.range A)) :
    ∃ (a : Fin r → V →ₗ[F₂] F₂) (b : Fin r → GF128 →ₗ[F₂] F₂) (c : Fin r → GF128),
      (∀ i, A i = (b i).smulRight (c i)) ∧ ∀ x y, m x y = ∑ i, (a i x * b i y) • c i := by
  choose b c he using hA
  obtain ⟨a, ha⟩ := sliceCoefficients_of_span basis m A hs
  refine ⟨a, b, c, he, fun x y => ?_⟩
  simpa [he, ← mul_smul] using DFunLike.congr_fun (ha x) y

theorem decomposition_of_sliceSpan {r : ℕ} {ι V : Type*}
    [AddCommGroup V] [Module F₂ V] (basis : Basis ι F₂ V)
    (m : V →ₗ[F₂] Operator) (A : Fin r → Operator) (hA : ∀ i, IsRankOne (A i))
    (hs : LinearMap.range m ≤ span F₂ (Set.range A)) :
    ∃ (a : Fin r → V →ₗ[F₂] F₂) (b : Fin r → GF128 →ₗ[F₂] F₂) (c : Fin r → GF128),
      ∀ x y, m x y = ∑ i, (a i x * b i y) • c i := by
  obtain ⟨a, b, c, _, h⟩ := decomposition_of_sliceSpan_with_terms basis m A hA hs
  exact ⟨a, b, c, h⟩

theorem bilinearRankLE_iff_sliceSpan (r : ℕ) :
    BilinearRankLE r ↔ ∃ A : Fin r → Operator,
      (∀ i, IsRankOne (A i)) ∧ sliceSpace ≤ span F₂ (Set.range A) := by
  constructor
  · rintro ⟨a, b, c, alg⟩
    refine ⟨fun i => (b i).smulRight (c i), fun i => ⟨b i, c i, rfl⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    refine (mem_span_range_iff_exists_fun F₂).2 ⟨fun i => a i x, ?_⟩
    ext y
    simpa [LinearMap.sum_apply, ← mul_smul] using (alg x y).symm
  · rintro ⟨A, hA, hs⟩
    exact decomposition_of_sliceSpan powerBasis slice A hA hs

theorem rankOne_span_top : span F₂ {A : Operator | IsRankOne A} = ⊤ := by
  apply eq_top_iff.mpr
  intro A _
  let f (i : Fin 7) : GF128 →ₗ[F₂] F₂ :=
    linearForm (fun j => if i = j then 1 else 0)
  have he : A = ∑ i, (f i).smulRight (A (powerBasis i)) := by
    classical
    apply powerBasis.ext
    intro j
    simp [f, LinearMap.sum_apply, Finset.sum_ite_eq']
  rw [he]
  exact sum_mem fun i _ => subset_span ⟨f i, A (powerBasis i), rfl⟩

private theorem operator_finite : Finite Operator :=
  Finite.of_injective (fun (A : Operator) (i : Fin 7) =>
    powerBasis.equivFun (A (powerBasis i))) (by
      intro A B h
      apply powerBasis.ext
      intro i
      exact powerBasis.equivFun.injective (congrFun h i))

/-- Any rank-one spanning family for the slices can be replaced by an independent
rank-one family of any prescribed intermediate length up to the ambient dimension. -/
theorem pad_sliceSpan {r n : ℕ} (hrn : r ≤ n) (hn : n ≤ 49)
    (h : BilinearRankLE r) :
    ∃ B : Fin n → Operator, LinearIndependent F₂ B ∧
      (∀ i, IsRankOne (B i)) ∧ sliceSpace ≤ span F₂ (Set.range B) := by
  classical
  let : Finite Operator := operator_finite
  obtain ⟨A, hA, hs⟩ := (bilinearRankLE_iff_sliceSpan r).1 h
  obtain ⟨s, hsA, hsc, hsSpan, hsi⟩ :=
    exists_finset_span_eq_linearIndepOn F₂ (Set.range A)
  let rankOne : Set Operator := {A | IsRankOne A}
  have hsR : (s : Set Operator) ⊆ rankOne := by
    intro x hx
    obtain ⟨i, rfl⟩ := hsA hx
    exact hA i
  obtain ⟨t, htR, hst, htSpan, hti⟩ := exists_linearIndepOn_id_extension hsi hsR
  let T := t.toFinite.toFinset
  have hT : (T : Set Operator) = t := Set.Finite.coe_toFinset _
  have htTop : span F₂ t = ⊤ := by
    apply top_unique
    rw [← rankOne_span_top]
    exact span_le.2 htSpan
  have hTc : T.card = 49 := by
    have h := finrank_span_eq_card (R := F₂) (ι := T)
      (b := ((↑) : T → Operator)) (by
        have hti' : LinearIndepOn F₂ id (T : Set Operator) := hT.symm ▸ hti
        exact hti')
    have hRange : Set.range ((↑) : T → Operator) = (T : Set Operator) := by
      ext x
      simp
    rw [hRange, hT, htTop, finrank_top, finrank_operator, Fintype.card_coe] at h
    exact h.symm
  have hsn : s.card ≤ n := by
    rw [hsc]
    exact (by simpa [Set.finrank] using finrank_range_le_card (R := F₂) A : _ ≤ r).trans hrn
  obtain ⟨u, hsu, huT, huc⟩ := Finset.exists_subsuperset_card_eq
    (by simpa only [← Finset.coe_subset, hT] using hst : s ⊆ T) hsn (hTc ▸ hn)
  let e := (Finset.equivFinOfCardEq huc).symm
  let B : Fin n → Operator := fun i => (e i).val
  have hu : (u : Set Operator) ⊆ t :=
    hT ▸ Finset.coe_subset.mpr huT
  have hRange : Set.range B = (u : Set Operator) := by
    ext x
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).property,
      fun hx => ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩⟩
  refine ⟨B, (hti.mono hu).comp _ e.injective, fun i => htR (hu (e i).property), ?_⟩
  rw [hRange]
  exact (hs.trans (le_of_eq hsSpan.symm)).trans (span_mono (Finset.coe_subset.mpr hsu))

/-- This predicate is the padded length used by the rank-20 extension argument. -/
def HasPaddedSpan20 : Prop :=
  ∃ B : Fin 20 → Operator, LinearIndependent F₂ B ∧
    (∀ i, IsRankOne (B i)) ∧ sliceSpace ≤ span F₂ (Set.range B)

theorem paddedSpan20_iff_tensorRankLE : HasPaddedSpan20 ↔ TensorRankLE 20 := by
  rw [tensorRankLE_iff_bilinearRankLE]
  constructor
  · rintro ⟨B, _, hB, h⟩
    exact (bilinearRankLE_iff_sliceSpan 20).2 ⟨B, hB, h⟩
  · exact pad_sliceSpan (by decide) (by decide)

theorem paddedSpan20_of_tensorRankLE {r : ℕ} (hr : r ≤ 20) (h : TensorRankLE r) :
    HasPaddedSpan20 :=
  pad_sliceSpan hr (by decide) ((tensorRankLE_iff_bilinearRankLE r).1 h)

theorem tensorRankLE49 : TensorRankLE 49 := by
  rw [tensorRankLE_iff_bilinearRankLE, bilinearRankLE_iff_sliceSpan]
  have h := exists_fun_fin_finrank_span_eq F₂ {A : Operator | IsRankOne A}
  rw [rankOne_span_top, finrank_top, finrank_operator] at h
  obtain ⟨A, hA, hs, _⟩ := h
  exact ⟨A, hA, hs.symm ▸ le_top⟩

/-- The tensor rank in the ordered power basis, as the minimum decomposition length. -/
noncomputable def tensorRank : ℕ := by
  classical
  exact Nat.find (show ∃ r, TensorRankLE r from ⟨49, tensorRankLE49⟩)

theorem tensorRank_le_iff (r : ℕ) : tensorRank ≤ r ↔ TensorRankLE r := by
  classical
  unfold tensorRank
  exact ⟨fun h => TensorRankLE.mono (Nat.find_spec _) h, Nat.find_min' _⟩

theorem twentyOne_le_tensorRank_iff : 21 ≤ tensorRank ↔ ¬ HasPaddedSpan20 := by
  rw [paddedSpan20_iff_tensorRankLE, ← tensorRank_le_iff]
  omega

end Lemmata.GF128Rank

end
