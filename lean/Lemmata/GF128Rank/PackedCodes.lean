module

public import Lemmata.GF128Rank.NativeResidualCodes
public import Lemmata.GF128Rank.ProjectionBits
public import Mathlib.Data.List.Sort

@[expose] public section

namespace Lemmata.GF128Rank

open LinearMap Module

/-- The linear functional corresponding to a packed column. -/
def columnForm {d : ℕ} (a : BitVec d) : (Fin d → F₂) →ₗ[F₂] F₂ :=
  ∑ i, rowVector a i • LinearMap.proj i

theorem columnForm_apply {d : ℕ} (a : BitVec d) (x : Fin d → F₂) :
    columnForm a x = ∑ i, rowVector a i * x i := by
  simp [columnForm, LinearMap.sum_apply, smul_eq_mul]

theorem maskDot_spec {d : ℕ} (a b : BitVec d) :
    (if maskDot a b then (1 : F₂) else 0) = columnForm a (rowVector b) := by
  change rowVector (xorOfFn (n := 1) (fun i : Fin d =>
    if (a &&& b).getLsbD i.val then 1 else 0)) 0 = _
  rw [rowVector_xorOfFn, Finset.sum_apply, columnForm_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← rowVector_and]
  cases h : (a &&& b).getLsbD i.val <;> simp only [h, rowVector] <;> decide

/-- The actual linear map whose basis images are the supplied masks. -/
noncomputable def maskLinear {d e : ℕ} (images : Fin d → BitVec e) :
    (Fin d → F₂) →ₗ[F₂] (Fin e → F₂) :=
  (Pi.basisFun F₂ (Fin d)).constr F₂ (rowVector ∘ images)

theorem maskLinear_apply {d e : ℕ} (f : Fin d → BitVec e) (x : Fin d → F₂) :
    maskLinear f x = ∑ i, x i • rowVector (f i) := by
  simp [maskLinear]

theorem transformMask_spec {d e : ℕ} (f : Fin d → BitVec e) (x : BitVec d) :
    rowVector (transformMask f x) = maskLinear f (rowVector x) := by
  rw [transformMask, rowVector_xorOfFn, maskLinear_apply]
  apply Finset.sum_congr rfl
  intro i _
  change rowVector (if x.getLsbD i.val then f i else 0) =
    (if x.getLsbD i.val then (1 : F₂) else 0) • rowVector (f i)
  cases x.getLsbD i.val
  · exact rowVector_zero.trans (zero_smul F₂ (rowVector (f i))).symm
  · exact (one_smul F₂ (rowVector (f i))).symm

theorem rowVector_unitMask {d : ℕ} (i : Fin d) :
    rowVector ((1 : BitVec d) <<< i.val) = Pi.single i (1 : F₂) := by
  funext j
  simp only [rowVector, BitVec.getLsbD_shiftLeft, Pi.single_apply]
  have hd : 0 < d := Nat.zero_lt_of_lt j.isLt
  have hj : j.val < d := j.isLt
  by_cases h : j = i
  · subst j
    simp [i.isLt, hd]
  · have hh : j.val ≠ i.val := fun h' => h (Fin.ext h')
    by_cases hle : i.val ≤ j.val
    · have hpos : 0 < j.val - i.val := by omega
      have hlt : ¬ j.val < i.val := Nat.not_lt_of_ge hle
      simp [h, hlt, Nat.ne_of_gt hpos]
    · have hlt : j.val < i.val := Nat.lt_of_not_ge hle
      simp [h, hlt]

theorem maskLinear_unit {d e : ℕ} (f : Fin d → BitVec e) (i : Fin d) :
    maskLinear f (Pi.single i (1 : F₂)) = rowVector (f i) := by
  rw [maskLinear_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem checkMaskInverse_iff {d : ℕ} (f g : Fin d → BitVec d) :
    checkMaskInverse f g = true ↔ (maskLinear g).comp (maskLinear f) = LinearMap.id := by
  simp only [checkMaskInverse, List.all_eq_true, List.mem_finRange, forall_const, beq_iff_eq,
    ← rowVector_injective.eq_iff, transformMask_spec, rowVector_unitMask]
  constructor
  · intro h
    apply (Pi.basisFun F₂ (Fin d)).ext
    intro i
    simpa [Pi.basisFun_apply, maskLinear_unit] using h i
  · intro h i
    simpa [maskLinear_unit] using DFunLike.congr_fun h (Pi.single i (1 : F₂))

/-- The sorted comparison and inverse test are exact. -/
theorem insertMask_perm {d : ℕ} (a : BitVec d) (xs : List (BitVec d)) :
    (insertMask a xs).Perm (a :: xs) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    by_cases h : a.toNat ≤ b.toNat
    · simp [insertMask, h]
    · simpa only [insertMask, ite_eq_right h] using (ih.cons b).trans (List.Perm.swap _ _ _)

theorem sortMasks_perm {d : ℕ} (xs : List (BitVec d)) : (sortMasks xs).Perm xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact (insertMask_perm a _).trans (ih.cons a)

private theorem insertMask_sorted {d : ℕ} (a : BitVec d) {xs : List (BitVec d)}
    (h : xs.Pairwise (fun a b => a.toNat ≤ b.toNat)) :
    (insertMask a xs).Pairwise (fun a b => a.toNat ≤ b.toNat) := by
  induction xs with
  | nil => simp [insertMask]
  | cons b xs ih =>
    by_cases hab : a.toNat ≤ b.toNat
    · rw [insertMask, ite_eq_left hab, List.pairwise_cons]
      refine ⟨?_, h⟩
      simp only [List.mem_cons]
      rintro x (rfl | hx)
      · exact hab
      · exact hab.trans ((List.pairwise_cons.mp h).1 x hx)
    · rw [insertMask, ite_eq_right hab, List.pairwise_cons]
      refine ⟨?_, ih (List.pairwise_cons.mp h).2⟩
      intro x hx
      rcases List.mem_cons.mp ((insertMask_perm a xs).mem_iff.mp hx) with rfl | hx
      · exact Nat.le_of_lt (Nat.lt_of_not_ge hab)
      · exact (List.pairwise_cons.mp h).1 x hx

theorem sortMasks_sorted {d : ℕ} (xs : List (BitVec d)) :
    (sortMasks xs).Pairwise (fun a b => a.toNat ≤ b.toNat) := by
  induction xs with
  | nil => simp [sortMasks]
  | cons a xs ih => exact insertMask_sorted a ih

theorem checkColumnEquivalence_iff {d : ℕ} (xs ys : List (BitVec d))
    (f g : Fin d → BitVec d) : checkColumnEquivalence xs ys f g = true ↔
    (maskLinear g).comp (maskLinear f) = LinearMap.id ∧
      (xs.map (transformMask f)).Perm ys := by
  rw [checkColumnEquivalence, Bool.and_eq_true, checkMaskInverse_iff, beq_iff_eq]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro h
    have hs := (sortMasks_perm (xs.map (transformMask f))).symm
    rw [h] at hs
    exact hs.trans (sortMasks_perm ys)
  · intro h
    let : Std.Antisymm (fun a b : BitVec d => a.toNat ≤ b.toNat) :=
      ⟨fun _ _ hab hba => BitVec.eq_of_toNat_eq (le_antisymm hab hba)⟩
    exact List.Perm.eq_of_pairwise' (sortMasks_sorted _) (sortMasks_sorted _)
      ((sortMasks_perm _).trans (h.trans (sortMasks_perm _).symm))

/-- Checked changes of basis identify the two multisets of columns. -/
theorem checkColumnEquivalence_sound {d : ℕ} (xs ys : List (BitVec d)) (f g : Fin d → BitVec d)
    (h : checkColumnEquivalence xs ys f g = true) :
    ∃ T : (Fin d → F₂) ≃ₗ[F₂] (Fin d → F₂),
      ((xs.map rowVector).map T).Perm (ys.map rowVector) := by
  obtain ⟨hl, hp⟩ := (checkColumnEquivalence_iff xs ys f g).mp h
  have hleft : Function.LeftInverse (maskLinear g) (maskLinear f) := fun x =>
    DFunLike.congr_fun hl x
  let e := LinearEquiv.ofBijective (maskLinear f)
    ⟨hleft.injective, Finite.surjective_of_injective hleft.injective⟩
  refine ⟨e, ?_⟩
  rw [List.map_map]
  change (xs.map (maskLinear f ∘ rowVector)).Perm (ys.map rowVector)
  simpa only [List.map_map, Function.comp_def, transformMask_spec] using hp.map rowVector

theorem mem_sortedMask {xs : List ℕ} {n upper a : ℕ} :
    xs ∈ sortedMask n upper a ↔
      xs.length = n ∧ xs.Pairwise (· ≤ ·) ∧ ∀ x ∈ xs, a ≤ x ∧ x < upper := by
  induction n generalizing xs a with
  | zero => cases xs <;> simp [sortedMask]
  | succ n ih =>
    cases xs with
    | nil => simp [sortedMask]
    | cons x xs =>
      simp only [sortedMask, List.mem_flatMap, List.mem_map, List.cons.injEq,
        List.length_cons, Nat.succ.injEq, List.pairwise_cons, List.forall_mem_cons]
      constructor
      · rintro ⟨b, hb, ys, hys, rfl, rfl⟩
        obtain ⟨j, hj, hj'⟩ := List.mem_range'.mp hb
        have hax : a ≤ b := by omega
        have hx : b < upper := by omega
        obtain ⟨hl, hs, hrest⟩ := ih.mp hys
        exact ⟨hl, ⟨fun u hu => (hrest u hu).1, hs⟩, ⟨hax, hx⟩,
          fun u hu => ⟨hax.trans (hrest u hu).1, (hrest u hu).2⟩⟩
      · rintro ⟨hl, ⟨hle, hs⟩, ⟨hax, hx⟩, hrest⟩
        refine ⟨x, List.mem_range'.mpr ⟨x - a, by omega, by omega⟩, xs,
          ih.mpr ⟨hl, hs, fun u hu => ⟨hle u hu, (hrest u hu).2⟩⟩, rfl, rfl⟩

end Lemmata.GF128Rank
