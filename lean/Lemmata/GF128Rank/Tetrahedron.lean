module

public import Lemmata.GF128Rank.MatrixReduction
public import Lemmata.GF128Rank.Weights
public import Lemmata.GF128Rank.ProfileBridge
public import Mathlib.Data.Fin.VecNotation

/-! TightSlices -/

@[expose] public section

namespace Lemmata.GF128Rank

open Finset LinearMap Module Submodule

/-- The sub-sum of rank-one terms indexed by a finite set. -/
noncomputable def operatorSum {r : ℕ} (b : Fin r → GF128 →ₗ[F₂] F₂)
    (c : Fin r → GF128) (I : Finset (Fin r)) : Operator :=
  ∑ i ∈ I, (b i).smulRight (c i)

theorem operatorSum_rank_le {r : ℕ} (b : Fin r → GF128 →ₗ[F₂] F₂)
    (c : Fin r → GF128) (I : Finset (Fin r)) :
    finrank F₂ (range (operatorSum b c I)) ≤ I.card := by
  let v : I → GF128 := fun i => c i.val
  have hc : range (operatorSum b c I) ≤ span F₂ (Set.range v) := by
    rintro _ ⟨x, rfl⟩
    rw [operatorSum, LinearMap.sum_apply]
    exact sum_mem fun i hi => smul_mem _ _ (subset_span ⟨⟨i, hi⟩, rfl⟩)
  exact (finrank_mono hc).trans (by simpa [Set.finrank] using
    (finrank_range_le_card (R := F₂) v))

theorem operatorSum_sdiff {r : ℕ} (b : Fin r → GF128 →ₗ[F₂] F₂)
    (c : Fin r → GF128) {I J : Finset (Fin r)} (h : J ⊆ I) :
    operatorSum b c (I \ J) = operatorSum b c I - operatorSum b c J := by
  rw [eq_sub_iff_add_eq]
  exact sum_sdiff h

/-- If a set of terms attains its rank bound, every subset is a direct summand
and both parts attain their own rank bounds. -/
theorem operatorSum_tight_subset {r : ℕ} (b : Fin r → GF128 →ₗ[F₂] F₂)
    (c : Fin r → GF128) {I J : Finset (Fin r)} (hJ : J ⊆ I)
    (hI : finrank F₂ (range (operatorSum b c I)) = I.card) :
    finrank F₂ (range (operatorSum b c J)) = J.card ∧
    finrank F₂ (range (operatorSum b c (I \ J))) = I.card - J.card ∧
    range (operatorSum b c J) ≤ range (operatorSum b c I) ∧
    ∀ x, operatorSum b c I x ∈ range (operatorSum b c J) →
      operatorSum b c J x = operatorSum b c I x := by
  let P := operatorSum b c I
  let E := operatorSum b c J
  let F := operatorSum b c (I \ J)
  have heq : F = P - E := operatorSum_sdiff b c hJ
  have hp : E + F = P := by rw [heq, add_comm, sub_add_cancel]
  have hle : finrank F₂ (range P) ≤ finrank F₂ (range E) + finrank F₂ (range F) := by
    rw [← hp]
    exact (finrank_mono (range_add_le E F)).trans (finrank_add_le_finrank_add_finrank _ _)
  have he := operatorSum_rank_le b c J
  have hf := operatorSum_rank_le b c (I \ J)
  rw [card_sdiff_of_subset hJ] at hf
  have hc := card_le_card hJ
  change finrank F₂ (range P) = I.card at hI
  change finrank F₂ (range E) ≤ J.card at he
  change finrank F₂ (range F) ≤ I.card - J.card at hf
  have hE : finrank F₂ (range E) = J.card := by omega
  have hF : finrank F₂ (range F) = I.card - J.card := by omega
  have hdrop := (rankDrop_iff P E).mp (by rw [← heq, hI, hE, hF]; omega)
  exact ⟨hE, hF, hdrop⟩

/-- The active terms sum to the multiplication operator of a message. -/
theorem slice_eq_operatorSum_active {r : ℕ} {V : Type*} [AddCommGroup V] [Module F₂ V]
    (a : Fin r → V →ₗ[F₂] F₂) (b : Fin r → GF128 →ₗ[F₂] F₂) (c : Fin r → GF128)
    {x : V} {u : GF128} (h : ∀ y, u * y = ∑ i, (a i x * b i y) • c i) :
    slice u = operatorSum b c (active a x) := by
  ext y
  rw [slice_apply, h, operatorSum, LinearMap.sum_apply]
  rw [← sum_filter_of_ne (p := fun i => a i x ≠ 0)]
  · apply sum_congr rfl
    intro i hi
    have ho := (eq_zero_or_one (a i x)).resolve_left (mem_filter.mp hi).2
    simp [ho]
  · intro i _ hne
    by_contra! hz
    simp [hz] at hne

theorem finrank_slice_of_ne_zero {u : GF128} (hu : u ≠ 0) :
    finrank F₂ (range (slice u)) = 7 := by
  rw [LinearMap.range_eq_top.mpr, finrank_top, finrank_GF128]
  intro y
  exact ⟨u⁻¹ * y, by simp [hu]⟩

/-- Every subset active at a tight multiplication slice is a direct summand. -/
theorem tight_slice_subset {r : ℕ} {V : Type*} [AddCommGroup V] [Module F₂ V]
    (a : Fin r → V →ₗ[F₂] F₂) (b : Fin r → GF128 →ₗ[F₂] F₂) (c : Fin r → GF128)
    {x : V} {u : GF128} (hu : u ≠ 0)
    (hmul : ∀ y, u * y = ∑ i, (a i x * b i y) • c i)
    (htight : (active a x).card = 7) {J : Finset (Fin r)} (hJ : J ⊆ active a x) :
    finrank F₂ (range (operatorSum b c J)) = J.card ∧
    finrank F₂ (range (slice u - operatorSum b c J)) = 7 - J.card ∧
    range (operatorSum b c J) ≤ range (slice u) ∧
    ∀ z, slice u z ∈ range (operatorSum b c J) →
      operatorSum b c J z = slice u z := by
  have hs := slice_eq_operatorSum_active a b c hmul
  have hh := operatorSum_tight_subset b c hJ (by rw [← hs, htight, finrank_slice_of_ne_zero hu])
  rw [operatorSum_sdiff b c hJ, ← hs, htight] at hh
  exact hh

end Lemmata.GF128Rank

end

/-! Tetrahedron -/

@[expose] public section

namespace Lemmata.GF128Rank

/-- The order on the seven groups is 01, 02, 03, 12, 13, 23, common. -/
def tetrahedronIncidence : Fin 7 → BitVec 4 :=
  ![3, 5, 9, 6, 10, 12, 15]

/-- The first three vertices use the three fields of the frame word. The
fourth is determined by the affine-plane relation. -/
def frameVertex (w : BitVec 9) : Fin 4 → BitVec 3 :=
  let v₀ : BitVec 3 := w.setWidth 3
  let v₁ : BitVec 3 := (w >>> 3).setWidth 3
  let v₂ : BitVec 3 := (w >>> 6).setWidth 3
  ![v₀, v₁, v₂, v₀ ^^^ v₁ ^^^ v₂]

/-- The support of a form in the order of the four frame vertices. -/
def frameSupport (w : BitVec 9) (a : BitVec 3) : BitVec 4 :=
  packCoordinates fun i => if dot3 a.toNat (frameVertex w i).toNat then 1 else 0

/-- Each edge or common group is identified by its set of active vertices. -/
def frameGroup (w : BitVec 9) (g : Fin 7) : BitVec 3 :=
  (((List.range' 1 7).map (BitVec.ofNat 3)).find?
    (fun a => frameSupport w a == tetrahedronIncidence g)).getD 0

/-- Conditions on a frame independent of the multiplicities of its groups. -/
def validFrame (w : BitVec 9) : Bool :=
  decide (Function.Injective (frameVertex w)) &&
  decide (∀ i, frameVertex w i ≠ 0) &&
  decide (Function.Injective (frameGroup w)) &&
  decide (∀ j, frameGroup w j ≠ 0 ∧ frameSupport w (frameGroup w j) = tetrahedronIncidence j) &&
  decide (∀ a : BitVec 3, a ≠ 0 → ∃ j, frameGroup w j = a)

theorem validFrame_spec (w : BitVec 9) :
    validFrame w = true ↔
      Function.Injective (frameVertex w) ∧ (∀ i, frameVertex w i ≠ 0) ∧
      Function.Injective (frameGroup w) ∧
      (∀ j, frameGroup w j ≠ 0 ∧ frameSupport w (frameGroup w j) = tetrahedronIncidence j) ∧
      (∀ a : BitVec 3, a ≠ 0 → ∃ j, frameGroup w j = a) := by
  simp [validFrame, and_assoc]

/-- Test the group sizes and the tight vertices required by the generator. -/
def frameMatches (m target : List ℕ) (tight : ℕ) (w : BitVec 9) : Bool :=
  ((List.range tight).all fun i => profileWeight m (frameVertex w (Fin.ofNat 4 i)).toNat == 7) &&
  ((List.ofFn fun g : Fin 7 => m[(frameGroup w g).toNat - 1]?.getD 0) == target) &&
  validFrame w

theorem frameMatches_spec (m target : List ℕ) {tight : ℕ} (ht : tight ≤ 4) (w : BitVec 9) :
    frameMatches m target tight w = true ↔ validFrame w = true ∧
      (List.ofFn (fun g : Fin 7 => m[(frameGroup w g).toNat - 1]?.getD 0)) = target ∧
      (∀ i : Fin 4, i.val < tight → profileWeight m (frameVertex w i).toNat = 7) := by
  simp only [frameMatches, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨h, hg⟩, hw⟩
    exact ⟨hw, hg, fun i hi => by simpa using h i.val hi⟩
  · rintro ⟨hw, hg, h⟩
    refine ⟨⟨fun i hi => h (Fin.ofNat 4 i) ?_, hg⟩, hw⟩
    change i % 4 < tight
    rwa [Nat.mod_eq_of_lt (hi.trans_le ht)]

/-- Frames suggested by the packed profile checker. -/
def candidateFrames : List (BitVec 9) :=
  (List.range 512).filterMap fun n =>
    let w := BitVec.ofNat 9 n
    let a := frameVertex w 0
    let b := frameVertex w 1
    let c := frameVertex w 2
    if a == 0 || b == 0 || c == 0 || a == b || a == c || b == c || a ^^^ b == c
    then none else some w

def groupedPattern13 : List ℕ := [2, 2, 2, 2, 2, 2, 1]

def groupedPattern3 : List ℕ := [2, 2, 2, 1, 3, 3, 1]

def groupedPattern5 : List ℕ := [2, 2, 2, 2, 2, 2, 2]

def hasFrame (m target : List ℕ) (tight : ℕ) : Bool :=
  candidateFrames.any (frameMatches m target tight)

/-- Acceptance of the frame finder is equivalent to an explicit certified
frame among the enumerated candidates. -/
theorem hasFrame_iff (m target : List ℕ) {tight : ℕ} (ht : tight ≤ 4) :
    hasFrame m target tight = true ↔ ∃ w ∈ candidateFrames, validFrame w = true ∧
      (List.ofFn (fun g : Fin 7 => m[(frameGroup w g).toNat - 1]?.getD 0)) = target ∧
      (∀ i : Fin 4, i.val < tight → profileWeight m (frameVertex w i).toNat = 7) := by
  simp only [hasFrame, List.any_eq_true, frameMatches_spec _ _ ht]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem frames13_checked (head : Fin 3) :
    profileShard head.val 13 2 (fun m => hasFrame m groupedPattern13 4) = true := by
  fin_cases head <;> decide +kernel

/-- Every length-thirteen profile admits a tetrahedron with a singleton
common group and four tight vertices. -/
theorem profile13_hasFrame (m : List ℕ) (hlen : m.length = 7) (hsum : m.sum = 13)
    (hw : minWeightSeven m = true) : hasFrame m groupedPattern13 4 = true := by
  have hc : ∀ x ∈ m, x ≤ 2 := by simpa [hsum] using profile_entry_bound m hlen hw
  exact (profileShards_iff (by decide)).mp frames13_checked m hlen hsum hc hw

def type3Profile : List ℕ := [1, 1, 2, 2, 2, 3, 3]

def isType3 (m : List ℕ) : Bool :=
  decide (m.count 1 = 2 ∧ m.count 2 = 3 ∧ m.count 3 = 2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem frames3_checked (head : Fin 4) :
    profileShard head.val 14 3
      (fun m => !isType3 m || hasFrame m groupedPattern3 3) = true := by
  fin_cases head <;> decide +kernel

/-- Every type-3 profile has a tetrahedron whose first three vertices are
tight and whose groups have the prescribed labeled ranks. -/
theorem profile3_hasFrame (m : List ℕ) (hlen : m.length = 7) (hm : m.Perm type3Profile)
    (hw : minWeightSeven m = true) : hasFrame m groupedPattern3 3 = true := by
  have hsum : m.sum = 14 := hm.sum_eq.trans (by decide)
  have hc : ∀ x ∈ m, x ≤ 3 := by simpa [hsum] using profile_entry_bound m hlen hw
  have hp : isType3 m = true := by
    simp only [isType3, decide_eq_true_eq]
    exact ⟨(hm.count_eq 1).trans (by decide), (hm.count_eq 2).trans (by decide),
      (hm.count_eq 3).trans (by decide)⟩
  have hh := (profileShards_iff (by decide)).mp frames3_checked m hlen hsum hc hw
  simpa [hp] using hh

/-- Every nonzero form occurs as the common group of some labeled frame. -/
theorem frame_exists_with_common (a : BitVec 3) (ha : a ≠ 0) :
    ∃ w ∈ candidateFrames, validFrame w = true ∧ frameGroup w 6 = a := by
  have h : ∀ a : BitVec 3, a ≠ 0 → candidateFrames.any
      (fun w => validFrame w && frameGroup w 6 == a) = true := by
    decide +kernel
  simpa only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] using h a ha

end Lemmata.GF128Rank

end
