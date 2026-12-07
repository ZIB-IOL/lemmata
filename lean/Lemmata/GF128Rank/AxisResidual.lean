module

public import Lemmata.GF128Rank.ResidualCode
public import Lemmata.GF128Rank.Cuts
public import Lemmata.GF128Rank.Tetrahedron

/-! HammingBound -/

@[expose] public section

namespace Lemmata.GF128Rank

open Finset Module Submodule

/-- The error words of weight at most one, indexed by zero or a flipped coordinate. -/
noncomputable def singleError {ι : Type*} (i : Option ι) : ι → F₂ := by
  classical
  exact i.elim 0 (fun j => Pi.single j 1)

private theorem singleError_injective {ι : Type*} : Function.Injective (@singleError ι) := by
  classical
  intro i j h
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j =>
      have hh := congrFun h j
      simp [singleError] at hh
  | some i =>
    cases j with
    | none =>
      have hh := congrFun h i
      simp [singleError] at hh
    | some j =>
      have hh := congrFun h i
      by_cases he : j = i
      · simp [he]
      · simp [singleError, he] at hh

private theorem wordWeight_singleError {ι : Type*} [Fintype ι] (i : Option ι) :
    wordWeight (singleError i) ≤ 1 := by
  classical
  rcases i with _ | i
  · exact (wordWeight_zero.trans_le (by decide))
  · have h : (univ.filter fun j => singleError (some i) j ≠ 0) = {i} := by
      ext j
      simp [singleError, Pi.single_apply, eq_comm]
    unfold wordWeight
    rw [h, card_singleton]

private theorem binaryWord_add_self {ι : Type*} (x : ι → F₂) : x + x = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero _

/-- The radius-one Hamming inequality, proved by the disjoint error-ball
embedding into the ambient word space. -/
theorem hamming_bound_radius_one {ι : Type*} [Fintype ι]
    (C : Submodule F₂ (ι → F₂)) (hC : MinWeight C 3) :
    2 ^ finrank F₂ C * (Fintype.card ι + 1) ≤ 2 ^ Fintype.card ι := by
  classical
  let : Fintype C := Fintype.ofFinite C
  let f (z : C × Option ι) : ι → F₂ := z.1.val + singleError z.2
  have hf : Function.Injective f := by
    rintro ⟨x, i⟩ ⟨y, j⟩ h
    change x.val + singleError i = y.val + singleError j at h
    have hh : x.val + y.val = singleError i + singleError j := by
      calc
        _ = (x.val + singleError i) + (y.val + singleError i) := by
          rw [add_add_add_comm, binaryWord_add_self, add_zero]
        _ = _ := by
          rw [h, add_add_add_comm, binaryWord_add_self, zero_add, add_comm]
    have hl := (wordWeight_add_le (singleError i) (singleError j)).trans
      (Nat.add_le_add (wordWeight_singleError i) (wordWeight_singleError j))
    have hxy : x.val + y.val = 0 := by
      by_contra! hne
      have ha := hC _ (C.add_mem x.property y.property) hne
      rw [hh] at ha
      omega
    have he : x = y := by
      apply Subtype.ext
      have ht := congrArg (· + y.val) hxy
      simpa only [add_assoc, binaryWord_add_self, add_zero, zero_add] using ht
    subst y
    exact Prod.ext rfl (singleError_injective (add_left_cancel h))
  have hcard := Fintype.card_le_of_injective f hf
  rwa [Fintype.card_prod, Module.card_eq_pow_finrank (K := F₂), Fintype.card_option,
    Fintype.card_fun, ZMod.card] at hcard

/-- In a nonzero binary code, choose a word of smallest positive weight. -/
theorem exists_minWord {ι : Type*} [Fintype ι] (C : Submodule F₂ (ι → F₂))
    (hC : 0 < finrank F₂ C) :
    ∃ w ∈ C, w ≠ 0 ∧ MinWeight C (wordWeight w) := by
  have : Nontrivial C := (Module.finrank_pos_iff (R := F₂)).mp hC
  obtain ⟨x, hx⟩ := exists_ne (0 : C)
  let P (n : ℕ) := ∃ w ∈ C, w ≠ 0 ∧ wordWeight w = n
  have hn : ∃ n, P n := ⟨wordWeight x.val, x.val, x.property, fun h => hx (Subtype.ext h), rfl⟩
  classical
  obtain ⟨w, hw, hw₀, hweight⟩ := Nat.find_spec hn
  exact ⟨w, hw, hw₀, fun v hv hv₀ => hweight.symm ▸ Nat.find_min' hn ⟨v, hv, hv₀, rfl⟩⟩

/-- A binary code of length at most eight and dimension five has minimum
distance below three. -/
theorem no_eight_five_three {ι : Type*} [Fintype ι] (C : Submodule F₂ (ι → F₂))
    (hι : Fintype.card ι ≤ 8) (hdim : finrank F₂ C = 5) : ¬ MinWeight C 3 := by
  intro hmin
  have hh := hamming_bound_radius_one C hmin
  rw [hdim] at hh
  generalize he : Fintype.card ι = n at hι hh
  interval_cases n <;> norm_num at hh

/-- A length-thirteen dimension-six residual with minimum at least four
has a word of weight four. -/
theorem residual_thirteen_has_weight_four {ι : Type*} [Fintype ι]
    (C : Submodule F₂ (ι → F₂)) (hι : Fintype.card ι = 13)
    (hdim : finrank F₂ C = 6) (hmin : MinWeight C 4) :
    ∃ w ∈ C, wordWeight w = 4 := by
  obtain ⟨w, hw, hw₀, hmin'⟩ := exists_minWord C (by omega)
  refine ⟨w, hw, le_antisymm ?_ (hmin w hw hw₀)⟩
  by_contra! h
  have hlt : wordWeight w < 2 * wordWeight w := by omega
  have hdim' := residual_finrank hw hw₀ hmin' hlt
  have hmin'' := residual_minWeight hw hmin'
  have hn := outside_card w
  rw [hι] at hn
  exact no_eight_five_three (residualCode C w) (by omega) (by omega)
    (fun z hz hz₀ => (by omega : 3 ≤ wordWeight w - wordWeight w / 2).trans (hmin'' z hz hz₀))

end Lemmata.GF128Rank

end

/-! AxisResidual -/

@[expose] public section

namespace Lemmata.GF128Rank

open Module LinearMap

/-- The first-axis code of a bilinear decomposition. Its coordinates are the
evaluations of the independent first forms. -/
def axisMap {r : ℕ} (a : Fin r → GF128 →ₗ[F₂] F₂) : GF128 →ₗ[F₂] (Fin r → F₂) where
  toFun x i := a i x
  map_add' x y := by funext i; exact (a i).map_add x y
  map_smul' c x := by funext i; exact (a i).map_smul c x

noncomputable def axisCode {r : ℕ} (a : Fin r → GF128 →ₗ[F₂] F₂) : Submodule F₂ (Fin r → F₂) :=
  range (axisMap a)

theorem axisMap_weight {r : ℕ} (a : Fin r → GF128 →ₗ[F₂] F₂) (x : GF128) :
    wordWeight (axisMap a x) = (active a x).card := rfl

theorem axisCode_specs {r : ℕ} (a b : Fin r → GF128 →ₗ[F₂] F₂) (c : Fin r → GF128)
    (h : ∀ x y, x * y = ∑ i, (a i x * b i y) • c i) :
    finrank F₂ (axisCode a) = 7 ∧ MinWeight (axisCode a) 7 := by
  have hn (x : GF128) (hx : x ≠ 0) : 7 ≤ wordWeight (axisMap a x) :=
    seven_le_active a b c hx (h x)
  have hk : ker (axisMap a) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hmem
    by_contra! hne
    have hh := hn x hne
    rw [LinearMap.mem_ker.mp hmem, wordWeight_zero] at hh
    omega
  refine ⟨?_, ?_⟩
  · rw [axisCode, finrank_range_of_inj (LinearMap.ker_eq_bot.mp hk), finrank_GF128]
  · rintro _ ⟨x, rfl⟩ hne
    exact hn x (fun h => hne (h.symm ▸ (axisMap a).map_zero))

/-- The two residual steps taken after selecting a weight-seven codeword. -/
theorem twenty_code_residual_descent (C : Submodule F₂ (Fin 20 → F₂))
    (hC : finrank F₂ C = 7) (hm : MinWeight C 7) {w : Fin 20 → F₂}
    (hw : w ∈ C) (hwt : wordWeight w = 7) :
    Fintype.card (Outside w) = 13 ∧ finrank F₂ (residualCode C w) = 6 ∧
    MinWeight (residualCode C w) 4 ∧
    ∃ v ∈ residualCode C w, wordWeight v = 4 ∧
      Fintype.card (Outside v) = 9 ∧ finrank F₂ (residualCode (residualCode C w) v) = 5 ∧
      MinWeight (residualCode (residualCode C w) v) 2 := by
  have hw₀ : w ≠ 0 := by
    intro h
    rw [h, wordWeight_zero] at hwt
    omega
  have hι : Fintype.card (Outside w) = 13 := by rw [outside_card w, hwt, Fintype.card_fin]
  have hdim : finrank F₂ (residualCode C w) = 6 := by
    have h := residual_finrank hw hw₀ hm (by omega)
    omega
  have hmin : MinWeight (residualCode C w) 4 := by
    simpa [hwt] using residual_minWeight hw hm
  obtain ⟨v, hv, hvt⟩ := residual_thirteen_has_weight_four (residualCode C w) hι hdim hmin
  have hv₀ : v ≠ 0 := by
    intro h
    rw [h, wordWeight_zero] at hvt
    omega
  refine ⟨hι, hdim, hmin, v, hv, hvt, ?_, ?_, ?_⟩
  · rw [outside_card v, hι, hvt]
  · have h := residual_finrank hv hv₀ hmin (by omega)
    omega
  · simpa [hvt] using residual_minWeight hv hmin

def minWeightEight (m : List ℕ) : Bool :=
  (List.range 7).all fun x => 8 ≤ profileWeight m (x + 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem profileEight_checked (head : Fin 4) :
    profileShard head.val 14 3 (fun m => !minWeightEight m || m == groupedPattern5) = true := by
  fin_cases head <;> decide +kernel

/-- When all nonzero weights of a fourteen-coordinate profile are at least
eight, every nonzero form occurs twice. -/
theorem profile14_of_minWeightEight (m : List ℕ) (hlen : m.length = 7) (hsum : m.sum = 14)
    (hw : minWeightEight m = true) : m = groupedPattern5 := by
  have h7 : minWeightSeven m = true := by
    apply (minWeightSeven_iff m).mpr
    intro x hx₁ hx₇
    have h := List.all_eq_true.mp hw (x - 1) (List.mem_range.mpr (by omega))
    have h' : 8 ≤ profileWeight m (x - 1 + 1) := of_decide_eq_true h
    rw [Nat.sub_add_cancel hx₁] at h'
    omega
  have hc : ∀ x ∈ m, x ≤ 3 := by simpa [hsum] using profile_entry_bound m hlen h7
  have ht := (profileShards_iff (by decide)).mp profileEight_checked m hlen hsum hc h7
  simpa [hw] using ht

/-- The desired two-type cut theorem for the first axis. -/
def HasTwoTypeCut (a : Fin 20 → GF128 →ₗ[F₂] F₂) : Prop :=
  ∃ e : MessageThree →ₗ[F₂] GF128, Function.Injective e ∧
    ((restrictionSupport a e).card = 13 ∨ (restrictionSupport a e).card = 14 ∧
      ((axisProfileThree (fun i => (a i).comp e)).Perm type3Profile ∨
        axisProfileThree (fun i => (a i).comp e) = groupedPattern5))

/-- The cut theorem for codes with no weight-seven word is unconditional. -/
theorem twoTypeCut_of_no_weight_seven (a b : Fin 20 → GF128 →ₗ[F₂] F₂) (c : Fin 20 → GF128)
    (hmul : ∀ x y, x * y = ∑ i, (a i x * b i y) • c i)
    (hno : ∀ x : GF128, (active a x).card ≠ 7) : HasTwoTypeCut a := by
  obtain ⟨e, he, hle⟩ := exists_cut_le_fourteen a
  have hlo := thirteen_le_restrictionSupport a b c hmul e he
  refine ⟨e, he, ?_⟩
  by_cases h : (restrictionSupport a e).card = 13
  · exact Or.inl h
  · have h14 : (restrictionSupport a e).card = 14 := by omega
    let a' := fun i => (a i).comp e
    refine Or.inr ⟨h14, Or.inr (profile14_of_minWeightEight _ (axisProfileThree_length a')
      ((axisProfileThree_sum a').trans h14) ?_)⟩
    apply List.all_eq_true.mpr
    intro k hk
    have hk' : k < 7 := List.mem_range.mp hk
    let w := BitVec.ofNat 3 (k + 1)
    have hw : w.toNat = k + 1 := Nat.mod_eq_of_lt (by omega)
    let x := rowVector w
    have hx : e x ≠ 0 := by
      intro hz
      have hh := he (hz.trans e.map_zero.symm)
      have hd := rowVector_injective (hh.trans rowVector_zero.symm)
      rw [hd] at hw
      change 0 = k + 1 at hw
      omega
    have h7 := seven_le_active a b c hx (hmul (e x))
    have h8 : 8 ≤ (active a (e x)).card := by have := hno (e x); omega
    apply decide_eq_true
    rw [← hw, ← show packCoordinates x = w from packCoordinates_rowVector w,
      axisProfileThree_weight]
    exact h8

end Lemmata.GF128Rank

end
