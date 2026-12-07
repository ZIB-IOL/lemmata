module

public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Range
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FinCases
public import Lemmata.GF128Rank.Packing
public import Lemmata.GF128Rank.Weights

/-! Profiles -/

@[expose] public section

namespace Lemmata.GF128Rank

/-- All ordered lists of a given length and sum, with each entry bounded by `cap`. -/
def compositions (cap : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, total => if total = 0 then [[]] else []
  | length + 1, total =>
      (List.range (min cap total + 1)).flatMap fun head =>
        (compositions cap length (total - head)).map (List.cons head)

theorem mem_compositions {cap length total : ℕ} {l : List ℕ} :
    l ∈ compositions cap length total ↔
      l.length = length ∧ l.sum = total ∧ ∀ x ∈ l, x ≤ cap := by
  induction length generalizing total l with
  | zero =>
    cases l <;> cases total <;> simp [compositions]
  | succ length ih =>
    cases l with
    | nil => simp [compositions]
    | cons head tail =>
      simp only [compositions, List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq,
        List.length_cons, Nat.succ.injEq, List.sum_cons]
      constructor
      · rintro ⟨a, ha, b, hb, rfl, rfl⟩
        obtain ⟨hlen, hsum, hcap⟩ := ih.mp hb
        refine ⟨hlen, by omega, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hh
        · omega
        · exact hcap x hh
      · rintro ⟨hlen, hsum, hcap⟩
        have hhead := hcap head (by simp)
        exact ⟨head, by omega, tail, ih.mpr ⟨hlen, by omega,
          fun x hx => hcap x (List.mem_cons_of_mem _ hx)⟩, rfl, rfl⟩

/-- The nonzero forms and messages are encoded by the masks 1 through 7. -/
def dot3 (a x : ℕ) : Bool :=
  xor (a.testBit 0 && x.testBit 0)
    (xor (a.testBit 1 && x.testBit 1) (a.testBit 2 && x.testBit 2))

/-- Weight at a message mask, for the seven multiplicities in mask order. -/
def profileWeight (multiplicities : List ℕ) (x : ℕ) : ℕ :=
  (multiplicities.zipIdx 1).foldl (fun w (n, a) => if dot3 a x then w + n else w) 0

def minWeightSeven (multiplicities : List ℕ) : Bool :=
  (List.range 7).all fun x => 7 ≤ profileWeight multiplicities (x + 1)

theorem minWeightSeven_iff (m : List ℕ) :
    minWeightSeven m = true ↔ ∀ x : ℕ, 1 ≤ x → x ≤ 7 → 7 ≤ profileWeight m x := by
  simp only [minWeightSeven, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h x h₁ h₇
    simpa [Nat.sub_add_cancel h₁] using h (x - 1) (by omega)
  · intro h x hx
    exact h (x + 1) (by omega) (by omega)

/-- The three complementary triples through a position count its multiplicity
three times and each other position once. The complementary triples have
weight at most the total minus seven. -/
theorem profile_entry_bound (m : List ℕ) (hlen : m.length = 7) (hw : minWeightSeven m = true) :
    ∀ x ∈ m, x ≤ m.sum - 11 := by
  rcases m with _ | ⟨a, m⟩
  · simp at hlen
  rcases m with _ | ⟨b, m⟩
  · simp at hlen
  rcases m with _ | ⟨c, m⟩
  · simp at hlen
  rcases m with _ | ⟨d, m⟩
  · simp at hlen
  rcases m with _ | ⟨e, m⟩
  · simp at hlen
  rcases m with _ | ⟨f, m⟩
  · simp at hlen
  rcases m with _ | ⟨g, m⟩
  · simp at hlen
  have hm : m = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
  subst m
  have h := (minWeightSeven_iff _).mp hw
  have h₁ : 7 ≤ 0 + a + c + e + g := h 1 (by decide) (by decide)
  have h₂ : 7 ≤ 0 + b + c + f + g := h 2 (by decide) (by decide)
  have h₃ : 7 ≤ 0 + a + b + e + f := h 3 (by decide) (by decide)
  have h₄ : 7 ≤ 0 + d + e + f + g := h 4 (by decide) (by decide)
  have h₅ : 7 ≤ 0 + a + c + d + f := h 5 (by decide) (by decide)
  have h₆ : 7 ≤ 0 + b + c + d + e := h 6 (by decide) (by decide)
  have h₇ : 7 ≤ 0 + a + b + d + g := h 7 (by decide) (by decide)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

def sortedProfiles14 : List (List ℕ) :=
  [[0, 1, 1, 3, 3, 3, 3], [0, 2, 2, 2, 2, 3, 3], [1, 1, 1, 2, 3, 3, 3],
    [1, 1, 2, 2, 2, 3, 3], [1, 2, 2, 2, 2, 2, 3], [2, 2, 2, 2, 2, 2, 2]]

def insertCount (n : ℕ) : List ℕ → List ℕ
  | [] => [n]
  | a :: rest => if n ≤ a then n :: a :: rest else a :: insertCount n rest

def sortCounts : List ℕ → List ℕ
  | [] => []
  | a :: rest => insertCount a (sortCounts rest)

private theorem insertCount_perm (n : ℕ) (l : List ℕ) : (insertCount n l).Perm (n :: l) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    by_cases h : n ≤ a
    · simp [insertCount, h]
    · simpa only [insertCount, ite_eq_right h] using (ih.cons a).trans (List.Perm.swap _ _ _)

theorem sortCounts_perm (l : List ℕ) : (sortCounts l).Perm l := by
  induction l with
  | nil => rfl
  | cons a rest ih => exact (insertCount_perm a _).trans (ih.cons a)

def profileShard (head total cap : ℕ) (accept : List ℕ → Bool) : Bool :=
  (compositions cap 6 (total - head)).all fun tail =>
    !minWeightSeven (head :: tail) || accept (head :: tail)

theorem profileShards_iff {total cap : ℕ} {accept : List ℕ → Bool} (hct : cap ≤ total) :
    (∀ head : Fin (cap + 1), profileShard head.val total cap accept = true) ↔
      ∀ m : List ℕ, m.length = 7 → m.sum = total → (∀ x ∈ m, x ≤ cap) →
        minWeightSeven m = true → accept m = true := by
  simp only [profileShard, List.all_eq_true, mem_compositions, Bool.or_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff]
  constructor
  · intro h m hlen hsum hcap hw
    cases m with
    | nil => simp at hlen
    | cons a rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.sum_cons] at hsum
      have ha := hcap a (by simp)
      exact (h ⟨a, by omega⟩ rest ⟨hlen, by change rest.sum = total - a; omega,
        fun x hx => hcap x (List.mem_cons_of_mem _ hx)⟩).resolve_left (by simpa using hw)
  · intro h a rest ⟨hlen, hsum, hcap⟩
    by_cases hw : minWeightSeven (a.val :: rest) = true
    · refine Or.inr (h (a.val :: rest) (by simp [hlen]) ?_ ?_ hw)
      · have ha := (Nat.le_of_lt_succ a.isLt).trans hct
        simp only [List.sum_cons]
        omega
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.le_of_lt_succ a.isLt
        · exact hcap x hx
    · exact Or.inl hw

private def isProfile13 (m : List ℕ) : Bool :=
  sortCounts m == [1, 2, 2, 2, 2, 2, 2]

private def isProfile14 (m : List ℕ) : Bool :=
  sortedProfiles14.any fun p => sortCounts m == p

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem profiles13_checked (head : Fin 3) : profileShard head.val 13 2 isProfile13 = true := by
  fin_cases head <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem profiles14_checked (head : Fin 4) : profileShard head.val 14 3 isProfile14 = true := by
  fin_cases head <;> decide +kernel

/-- A thirteen-term profile satisfying the seven weight inequalities has a singleton and
two terms in each of the other directions. -/
theorem profile13 (m : List ℕ) (hlen : m.length = 7) (hsum : m.sum = 13)
    (hw : minWeightSeven m = true) :
    m.Perm [1, 2, 2, 2, 2, 2, 2] := by
  have hcap : ∀ x ∈ m, x ≤ 2 := by simpa [hsum] using profile_entry_bound m hlen hw
  have hh := (profileShards_iff (by decide)).mp profiles13_checked m hlen hsum hcap hw
  change (sortCounts m == [1, 2, 2, 2, 2, 2, 2]) = true at hh
  exact (sortCounts_perm m).symm.trans (beq_iff_eq.mp hh ▸ List.Perm.refl _)

/-- The six possible multiplicity patterns for a fourteen-term restriction. -/
theorem profile14 (m : List ℕ) (hlen : m.length = 7) (hsum : m.sum = 14)
    (hw : minWeightSeven m = true) :
    ∃ p ∈ sortedProfiles14, m.Perm p := by
  have hcap : ∀ x ∈ m, x ≤ 3 := by simpa [hsum] using profile_entry_bound m hlen hw
  have hh := (profileShards_iff (by decide)).mp profiles14_checked m hlen hsum hcap hw
  obtain ⟨p, hp, he⟩ := List.any_eq_true.mp hh
  exact ⟨p, hp, (sortCounts_perm m).symm.trans (beq_iff_eq.mp he ▸ List.Perm.refl _)⟩

/-- Find a nonzero mask whose four nonzero evaluations are the tight slices. -/
def hasTightProfile13 (m : List ℕ) : Bool :=
  (List.range' 1 7).any fun q =>
    (List.range' 1 7).all fun x =>
      profileWeight m x == (if dot3 q x then 7 else 8)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem tightProfiles13_checked (head : Fin 3) :
    profileShard head.val 13 2 hasTightProfile13 = true := by
  fin_cases head <;> decide +kernel

/-- The seven nonzero slice weights of a thirteen-term restriction are seven
on a nonzero form's affine plane and eight on its complement. -/
theorem profile13_tight_weights (m : List ℕ) (hlen : m.length = 7) (hsum : m.sum = 13)
    (hw : minWeightSeven m = true) :
    ∃ q, 1 ≤ q ∧ q ≤ 7 ∧ ∀ x, 1 ≤ x → x ≤ 7 →
      profileWeight m x = if dot3 q x then 7 else 8 := by
  have hcap : ∀ x ∈ m, x ≤ 2 := by simpa [hsum] using profile_entry_bound m hlen hw
  have hh := (profileShards_iff (by decide)).mp tightProfiles13_checked m hlen hsum hcap hw
  obtain ⟨q, hq, htest⟩ := List.any_eq_true.mp hh
  have hq' := List.mem_range'.mp hq
  refine ⟨q, by omega, by omega, fun x hx hx' => ?_⟩
  exact beq_iff_eq.mp (List.all_eq_true.mp htest x
    (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩))

end Lemmata.GF128Rank

end

/-! ProfileBridge -/

@[expose] public section

namespace Lemmata.GF128Rank

abbrev MessageThree := Fin 3 → F₂

/-- Dual coordinates of a form on a three-dimensional binary message space. -/
def formMaskThree (f : MessageThree →ₗ[F₂] F₂) : BitVec 3 :=
  packCoordinates fun i => f (Pi.single i (1 : F₂))

private theorem dot3_checked (a x : Fin 8) :
    (∑ i : Fin 3, rowVector (⟨a⟩ : BitVec 3) i * rowVector (⟨x⟩ : BitVec 3) i) =
      (if dot3 a.val x.val then 1 else 0 : F₂) := by
  revert a x
  decide +kernel

/-- The mask dot product computes evaluation in the dual coordinate basis. -/
theorem dot3_eq_coordinates (a x : BitVec 3) :
    (∑ i : Fin 3, rowVector a i * rowVector x i) =
      (if dot3 a.toNat x.toNat then 1 else 0 : F₂) :=
  dot3_checked a.toFin x.toFin

theorem formMaskThree_eval (f : MessageThree →ₗ[F₂] F₂) (x : MessageThree) :
    f x = (if dot3 (formMaskThree f).toNat (packCoordinates x).toNat then 1 else 0 : F₂) := by
  rw [← dot3_eq_coordinates, rowVector_packCoordinates, formMaskThree, rowVector_packCoordinates]
  have hx : (∑ i : Fin 3, x i • (Pi.single i (1 : F₂) : MessageThree)) = x := by
    funext j
    simp [Pi.single_apply, Finset.sum_apply]
  calc
    f x = f (∑ i : Fin 3, x i • (Pi.single i (1 : F₂) : MessageThree)) :=
      congrArg f hx.symm
    _ = _ := by simp [map_sum, map_smul, smul_eq_mul, mul_comm]

theorem formMaskThree_eq_zero (f : MessageThree →ₗ[F₂] F₂) :
    formMaskThree f = 0 ↔ f = 0 := by
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    rw [formMaskThree_eval, h]
    rfl
  · rintro rfl
    apply rowVector_injective
    have hz : rowVector (0 : BitVec 3) = 0 := rowVector_zero
    rw [hz, formMaskThree, rowVector_packCoordinates]
    rfl

def profileIndex (f : MessageThree →ₗ[F₂] F₂) : Fin 7 :=
  ⟨(formMaskThree f).toNat - 1, by have := (formMaskThree f).toFin.isLt; omega⟩

private theorem profileIndex_spec (f : MessageThree →ₗ[F₂] F₂) (hf : f ≠ 0) :
    (profileIndex f).val + 1 = (formMaskThree f).toNat := by
  have hh : (formMaskThree f).toNat ≠ 0 := by
    intro hz
    exact hf ((formMaskThree_eq_zero f).mp (BitVec.eq_of_toNat_eq hz))
  change (formMaskThree f).toNat - 1 + 1 = _
  omega

open Finset

/-- Count the nonzero forms of an axis in mask order. Positions with zero
form are outside the histogram. -/
noncomputable def axisProfileThree {r : ℕ} (a : Fin r → MessageThree →ₗ[F₂] F₂) : List ℕ :=
  List.ofFn fun j : Fin 7 => ((supportOfForms a).filter (fun i => profileIndex (a i) = j)).card

theorem axisProfileThree_length {r : ℕ} (a : Fin r → MessageThree →ₗ[F₂] F₂) :
    (axisProfileThree a).length = 7 := List.length_ofFn

theorem axisProfileThree_sum {r : ℕ} (a : Fin r → MessageThree →ₗ[F₂] F₂) :
    (axisProfileThree a).sum = (supportOfForms a).card := by
  classical
  rw [axisProfileThree, List.sum_ofFn]
  exact (card_eq_sum_card_fiberwise
    (f := fun i => profileIndex (a i)) (s := supportOfForms a) (t := univ)
    (fun _ _ => mem_univ _)).symm

/-- The positions whose forms have a given dual coordinate mask. -/
def maskGroup {r : ℕ} (a : Fin r → MessageThree →ₗ[F₂] F₂) (m : BitVec 3) :
    Finset (Fin r) := univ.filter (fun i => formMaskThree (a i) = m)

theorem card_maskGroup {r : ℕ} (a : Fin r → MessageThree →ₗ[F₂] F₂) {m : BitVec 3}
    (hm : m ≠ 0) : (maskGroup a m).card = (axisProfileThree a)[m.toNat - 1]?.getD 0 := by
  have hpos : m.toNat ≠ 0 := fun h => hm (BitVec.eq_of_toNat_eq h)
  let j : Fin 7 := ⟨m.toNat - 1, by have := m.toFin.isLt; omega⟩
  have hj : j.val + 1 = m.toNat := by change m.toNat - 1 + 1 = _; omega
  have hn : m.toNat - 1 < (axisProfileThree a).length := by
    rw [axisProfileThree_length]
    exact j.isLt
  rw [List.getElem?_eq_getElem hn, Option.getD_some]
  simp only [axisProfileThree, List.getElem_ofFn]
  congr 1
  ext i
  simp only [maskGroup, supportOfForms, mem_filter, mem_univ, true_and]
  change formMaskThree (a i) = m ↔ a i ≠ 0 ∧ profileIndex (a i) = j
  constructor
  · intro h
    have hi : a i ≠ 0 := fun hz => hm (h.symm.trans ((formMaskThree_eq_zero _).mpr hz))
    exact ⟨hi, Fin.ext (by change (formMaskThree (a i)).toNat - 1 = m.toNat - 1; rw [h])⟩
  · rintro ⟨hi, h⟩
    apply BitVec.eq_of_toNat_eq
    rw [← profileIndex_spec (a i) hi, h, hj]

private theorem profileWeight_ofFn (p : Fin 7 → ℕ) (x : ℕ) :
    profileWeight (List.ofFn p) x = ∑ j : Fin 7, if dot3 (j.val + 1) x then p j else 0 := by
  have hadd (b : Bool) (a c : ℕ) :
      (if b then a + c else a) = a + (if b then c else 0) := by cases b <;> simp
  simp only [profileWeight, List.ofFn_succ, List.ofFn_zero, List.zipIdx_cons, List.zipIdx_nil,
    List.foldl_cons, List.foldl_nil, hadd, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero,
    Fin.val_succ, Nat.zero_add, Nat.add_zero, Nat.add_assoc]

/-- At each message the histogram weight is exactly the number of active
terms, independently of any symmetry between the tensor axes. -/
theorem axisProfileThree_weight {r : ℕ} (a : Fin r → MessageThree →ₗ[F₂] F₂) (x : MessageThree) :
    profileWeight (axisProfileThree a) (packCoordinates x).toNat = (active a x).card := by
  classical
  rw [axisProfileThree, profileWeight_ofFn]
  have hfib := card_eq_sum_card_fiberwise
    (f := fun i => profileIndex (a i)) (s := active a x) (t := (univ : Finset (Fin 7)))
    (fun _ _ => mem_univ _)
  rw [hfib]
  apply sum_congr rfl
  intro j _
  have hev (i) (hi : a i ≠ 0) (hj : profileIndex (a i) = j) :
      a i x = if dot3 (j.val + 1) (packCoordinates x).toNat then 1 else 0 := by
    rw [formMaskThree_eval, ← profileIndex_spec (a i) hi, hj]
  by_cases h : dot3 (j.val + 1) (packCoordinates x).toNat = true
  · rw [ite_eq_left h]
    congr 1
    ext i
    simp only [mem_filter, supportOfForms, active, mem_univ, true_and]
    constructor
    · rintro ⟨hi, hj⟩
      exact ⟨by rw [hev i hi hj, ite_eq_left h]; exact one_ne_zero, hj⟩
    · rintro ⟨hi, hj⟩
      exact ⟨fun hz => hi (by rw [hz]; rfl), hj⟩
  · rw [ite_eq_right h]
    symm
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    simp only [active, mem_filter, mem_univ, true_and] at hi
    obtain ⟨hi, hj⟩ := hi
    have hn : a i ≠ 0 := fun hz => hi (by rw [hz]; rfl)
    exact hi (by rw [hev i hn hj, ite_eq_right h])

/-- The mask checker accepts exactly the axes whose nonzero messages each
activate at least seven positions. -/
theorem axisProfileThree_minWeightSeven {r : ℕ} (a : Fin r → MessageThree →ₗ[F₂] F₂) :
    minWeightSeven (axisProfileThree a) = true ↔
      ∀ x : MessageThree, x ≠ 0 → 7 ≤ (active a x).card := by
  rw [minWeightSeven_iff]
  constructor
  · intro h x hx
    rw [← axisProfileThree_weight]
    have hn : (packCoordinates x).toNat ≠ 0 := by
      intro hz
      have hh : packCoordinates x = (0 : BitVec 3) := BitVec.eq_of_toNat_eq hz
      apply hx
      rw [← rowVector_packCoordinates x, hh]
      exact rowVector_zero
    have hlt : (packCoordinates x).toNat < 8 := (packCoordinates x).toFin.isLt
    exact h _ (by omega) (by omega)
  · intro h k hk₁ hk₇
    let x := rowVector (BitVec.ofNat 3 k)
    have hval : (packCoordinates x).toNat = k := by
      rw [show packCoordinates x = BitVec.ofNat 3 k from packCoordinates_rowVector _]
      exact Nat.mod_eq_of_lt (by omega : k < 8)
    have hx : x ≠ 0 := by
      intro hz
      have hzero : (packCoordinates (0 : MessageThree)).toNat = 0 := by decide
      rw [hz, hzero] at hval
      omega
    rw [← hval, axisProfileThree_weight]
    exact h x hx

/-- The linear form with the given dual coordinate mask. -/
def maskFormThree (w : BitVec 3) : MessageThree →ₗ[F₂] F₂ :=
  ∑ j : Fin 3, (rowVector w j) • LinearMap.proj j

theorem maskFormThree_eval (w : BitVec 3) (x : MessageThree) :
    maskFormThree w x =
      (if dot3 w.toNat (packCoordinates x).toNat then 1 else 0 : F₂) := by
  rw [← dot3_eq_coordinates, rowVector_packCoordinates]
  simp [maskFormThree, LinearMap.sum_apply, smul_eq_mul]

theorem formMaskThree_maskFormThree (w : BitVec 3) : formMaskThree (maskFormThree w) = w := by
  apply rowVector_injective
  rw [formMaskThree, rowVector_packCoordinates]
  funext i
  simp [maskFormThree, LinearMap.sum_apply, Pi.single_apply, smul_eq_mul]

/-- Every embedded three-dimensional multiplication restriction whose support
has size thirteen has a tight affine plane of first-input messages. -/
theorem restricted_thirteen_tight_plane {r : ℕ} (a : Fin r → MessageThree →ₗ[F₂] F₂)
    (b : Fin r → GF128 →ₗ[F₂] F₂) (c : Fin r → GF128) (e : MessageThree →ₗ[F₂] GF128)
    (he : Function.Injective e)
    (hmul : ∀ x y, e x * y = ∑ i, (a i x * b i y) • c i)
    (hcount : (supportOfForms a).card = 13) :
    ∃ l : MessageThree →ₗ[F₂] F₂, l ≠ 0 ∧
      ∀ x, x ≠ 0 → (active a x).card = if l x = 1 then 7 else 8 := by
  have hh := (axisProfileThree_minWeightSeven a).mpr (fun x hx =>
    seven_le_active a b c (fun hz => hx (he (hz.trans e.map_zero.symm))) (hmul x))
  obtain ⟨q, hq₁, hq₇, hq⟩ := profile13_tight_weights (axisProfileThree a)
    (axisProfileThree_length a) ((axisProfileThree_sum a).trans hcount) hh
  let w := BitVec.ofNat 3 q
  have hw : w.toNat = q := Nat.mod_eq_of_lt (by omega : q < 8)
  refine ⟨maskFormThree w, ?_, ?_⟩
  · intro hn
    have hz := (formMaskThree_eq_zero _).mpr hn
    rw [formMaskThree_maskFormThree] at hz
    rw [hz] at hw
    change 0 = q at hw
    omega
  · intro x hx
    have hb : (packCoordinates x).toNat ≠ 0 := by
      intro hz
      have he' : packCoordinates x = (0 : BitVec 3) := BitVec.eq_of_toNat_eq hz
      apply hx
      rw [← rowVector_packCoordinates x, he']
      exact rowVector_zero
    have hlt : (packCoordinates x).toNat < 8 := (packCoordinates x).toFin.isLt
    rw [← axisProfileThree_weight, hq _ (by omega) (by omega), maskFormThree_eval, hw]
    by_cases h : dot3 q (packCoordinates x).toNat = true <;> simp [h]

end Lemmata.GF128Rank

end
