module

public import Lemmata.GF128Rank.ProjectionPrune

@[expose] public section

namespace Lemmata.GF128Rank

/-- A coverage tree either checks the remaining block directly, proves it has
no low-rank members by projecting, or splits on the next generator. -/
inductive LowRankCover where
  | direct
  | project (l r : ℕ) (p : BitVec (l * 7)) (q : BitVec (7 * r))
  | split (zero one : LowRankCover)

theorem testPackedRankTwo_iff (w : BitVec 49) :
    testPackedRankTwo w = true ↔ (matrixOfPacked (m := 7) (n := 7) w).rank ≤ 2 :=
  packedRankLETwo_iff_packedMatrix (m := 7) (n := 7) w

theorem affineWords_cons (base a : BitVec 49) (xs : List (BitVec 49)) :
    affineWords base (a :: xs) =
      affineWords base xs ++ affineWords (base ^^^ a) xs := by
  simp only [affineWords, spanWords, List.map_append, List.map_map, Function.comp_def,
    BitVec.xor_assoc]

/-- A successful traversal collects exactly the low-rank words in its affine
block. A certificate can always fall back to the direct test at any node. -/
def runLowRankCover : LowRankCover → BitVec 49 → List (BitVec 49) → Option (List (BitVec 49))
  | .direct, base, xs => some ((affineWords base xs).filter testPackedRankTwo)
  | .project _ _ p q, base, xs =>
    if checkProjectionPrune p q base xs then some [] else none
  | .split t0 t1, base, a :: xs => do
    let r0 ← runLowRankCover t0 base xs
    let r1 ← runLowRankCover t1 (base ^^^ a) xs
    pure (r0 ++ r1)
  | .split _ _, _, [] => none

theorem runLowRankCover_spec (cert : LowRankCover) (base : BitVec 49) (xs : List (BitVec 49))
    (out : List (BitVec 49)) (h : runLowRankCover cert base xs = some out) :
    ∀ w, w ∈ out ↔ w ∈ affineWords base xs ∧ (matrixOfPacked (m := 7) (n := 7) w).rank ≤ 2 := by
  induction cert generalizing base xs out with
  | direct =>
    simp only [runLowRankCover, Option.some.injEq] at h
    rw [← h]
    simp only [List.mem_filter, testPackedRankTwo_iff, implies_true]
  | project l r p q =>
    by_cases hc : checkProjectionPrune p q base xs = true
    · simp [runLowRankCover, hc] at h
      subst out
      intro w
      constructor
      · intro hh
        simp at hh
      · rintro ⟨hw, hr⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
        exact (not_le_of_gt (checkProjectionPrune_sound p q base xs hc x hx) hr).elim
    · simp [runLowRankCover, hc] at h
  | split t0 t1 ih0 ih1 =>
    cases xs with
    | nil => simp [runLowRankCover] at h
    | cons a xs =>
      cases h0 : runLowRankCover t0 base xs <;>
        cases h1 : runLowRankCover t1 (base ^^^ a) xs <;>
          simp [runLowRankCover, h0, h1] at h
      subst out
      intro w
      rw [List.mem_append, ih0 _ _ _ h0, ih1 _ _ _ h1, affineWords_cons, List.mem_append]
      exact or_and_right.symm

/-- The direct certificate is complete unconditionally, so an optimizer may
always replace an unavailable pruning certificate by direct enumeration. -/
theorem runLowRankCover_direct (base : BitVec 49) (xs : List (BitVec 49)) :
    ∃ ys, runLowRankCover .direct base xs = some ys :=
  ⟨_, rfl⟩

theorem checkSamePackedSpan_iff {n : ℕ} (xs ys : List (BitVec n)) :
    checkSamePackedSpan xs ys = true ↔ rowSpan xs = rowSpan ys := by
  rw [checkSamePackedSpan, Bool.and_eq_true,
    echelonContainsRows_iff _ (buildEchelon_spec xs).1,
    echelonContainsRows_iff _ (buildEchelon_spec ys).1,
    (buildEchelon_spec xs).2, (buildEchelon_spec ys).2]
  constructor
  · exact fun ⟨hl, hr⟩ => le_antisymm hr hl
  · intro h
    exact ⟨h.symm.le, h.le⟩

/-- Check a traversal for the larger span and discard memberships in the
smaller span. The generator ordering is part of the untrusted input. -/
def runExternalLowRankCover (small large generators : List (BitVec 49))
    (certificate : LowRankCover) : Option (List (BitVec 49)) :=
  if checkSamePackedSpan large generators then
    (runLowRankCover certificate 0 generators).map fun out =>
      out.filter (fun w => reduceEchelon (buildEchelon small) w != 0)
  else none

theorem runExternalLowRankCover_spec (small large generators out : List (BitVec 49))
    (cert : LowRankCover) (h : runExternalLowRankCover small large generators cert = some out) :
    ∀ w, w ∈ out ↔ w ∈ externalLowRank small large := by
  by_cases hs : checkSamePackedSpan large generators = true
  · cases hr : runLowRankCover cert 0 generators with
    | none =>
      simp only [runExternalLowRankCover, hs, ite_true, hr, Option.map_none] at h
      cases h
    | some results =>
      simp only [runExternalLowRankCover, hs, ite_true, hr, Option.map_some, Option.some.injEq] at h
      rw [← h]
      intro w
      rw [List.mem_filter, bne_iff_ne, runLowRankCover_spec _ _ _ _ hr,
        mem_externalLowRank, finrank_packedOperator]
      have ha : affineWords 0 generators = spanWords generators := by
        simp [affineWords]
      rw [ha, mem_spanWords_iff, ← (checkSamePackedSpan_iff _ _).mp hs,
        ← mem_spanWords_iff, ← packedOperator_mem_packedSpan_iff]
      have hz : reduceEchelon (buildEchelon small) w = 0 ↔
          packedOperator w ∈ packedSpan small := by
        rw [reduceEchelon_eq_zero_iff _ (buildEchelon_spec small).1, (buildEchelon_spec small).2,
          ← mem_spanWords_iff, packedOperator_mem_packedSpan_iff]
      constructor
      · rintro ⟨⟨hl, hq⟩, hn⟩
        exact ⟨hl, (not_congr hz).mp hn, hq⟩
      · rintro ⟨hl, hn, hq⟩
        exact ⟨⟨hl, hq⟩, (not_congr hz).mpr hn⟩
  · simp [runExternalLowRankCover, hs] at h

/-- Read a finite coverage claim from a successful traversal and a membership
check against a proposed list of external words. -/
theorem externalLowRank_covered_by_check (small large generators words : List (BitVec 49))
    (cert : LowRankCover)
    (h : (match runExternalLowRankCover small large generators cert with
      | none => false
      | some found => found.all (fun w => words.contains w)) = true) :
    ∀ w ∈ externalLowRank small large, w ∈ words := by
  cases hrun : runExternalLowRankCover small large generators cert with
  | none =>
    rw [hrun] at h
    cases h
  | some found =>
    rw [hrun] at h
    intro w hw
    have hm := (runExternalLowRankCover_spec _ _ _ _ _ hrun w).mpr hw
    exact List.contains_iff_mem.mp (List.all_eq_true.mp h w hm)

end Lemmata.GF128Rank
