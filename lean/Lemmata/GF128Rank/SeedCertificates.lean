module

public import Lemmata.GF128Rank.SeedCompute
public import Lemmata.GF128Rank.LowRankCover
public import Lemmata.GF128Rank.RankTwoFactors

/-! SeedInput -/

@[expose] public section

namespace Lemmata.GF128Rank

/-- The reference atom number stores the output mask in the upper seven bits
and the covector mask in the lower seven bits. -/
def packedSeedAtom (id : Nat) : BitVec 49 :=
  packedAtom (BitVec.ofNat 7 (id / 128)) (BitVec.ofNat 7 (id % 128))

end Lemmata.GF128Rank

end

/-! SharedProjectionCover -/

@[expose] public section

namespace Lemmata.GF128Rank

theorem checkProjectionEntry_iff (generators : List (BitVec 49)) (e : ProjectionEntry) :
    checkProjectionEntry generators e = true ↔
      e.images = generators.map (projectPacked (l := 3) (r := 3) e.left e.right) :=
  beq_iff_eq

theorem chosenXor_append_choice {n : ℕ} (bs : List Bool) (xs : List (BitVec n))
    (b : Bool) (x : BitVec n) (rs : List (BitVec n)) (h : xs.drop bs.length = x :: rs) :
    chosenXor (bs ++ [b]) xs = chosenXor bs xs ^^^ (if b then x else 0) := by
  induction bs generalizing xs with
  | nil =>
    simp only [List.length_nil, List.drop_zero] at h
    subst xs
    simp [chosenXor]
  | cons a rest ih =>
    cases xs with
    | nil => simp at h
    | cons y ys =>
      have hy : ys.drop rest.length = x :: rs := h
      rw [List.cons_append, chosenXor, chosenXor, ih ys hy, BitVec.xor_assoc]

theorem projectPacked_chosenXor {l r : ℕ} (p : BitVec (l * 7)) (q : BitVec (7 * r))
    (bs : List Bool) (gs : List (BitVec 49)) :
    projectPacked p q (chosenXor bs gs) = chosenXor bs (gs.map (projectPacked p q)) := by
  have hzero : projectPacked p q (0#49) = 0#(l * r) := projectPacked_zero p q
  induction bs generalizing gs with
  | nil => exact hzero
  | cons b bs ih =>
    cases gs with
    | nil => exact hzero
    | cons a gs =>
      simp only [List.map_cons, chosenXor, projectPacked_xor, ih]
      cases b <;> simp [hzero]

theorem checkSharedPrune_sound (e : ProjectionEntry) (choices : List Bool)
    (gs : List (BitVec 49)) (hg : checkProjectionEntry gs e = true)
    (h : checkSharedPrune e choices = true) :
    checkProjectionPrune (l := 3) (r := 3) e.left e.right (chosenXor choices gs)
      (gs.drop choices.length) = true := by
  have he := (checkProjectionEntry_iff gs e).mp hg
  rw [checkSharedPrune, he, ← List.map_drop, List.all_map, ← projectPacked_chosenXor] at h
  exact h

theorem runSharedTree_spec (gs : List (BitVec 49)) (table : List ProjectionEntry)
    (ht : table.all (checkProjectionEntry gs) = true)
    (tree : SharedLowRankCover) (bs : List Bool) (xs : List (BitVec 49))
    (hs : gs.drop bs.length = xs) (out : List (BitVec 49))
    (h : runSharedTree gs table tree bs xs = some out) :
    ∀ w, w ∈ out ↔ w ∈ affineWords (chosenXor bs gs) xs ∧
      (matrixOfPacked (m := 7) (n := 7) w).rank ≤ 2 := by
  induction tree generalizing bs xs out with
  | direct =>
    simp only [runSharedTree, Option.some.injEq] at h
    rw [← h]
    simp only [List.mem_filter, testPackedRankTwo_iff, implies_true]
  | project i =>
    cases he : table[i]? with
    | none => simp [runSharedTree, he] at h
    | some entry =>
      by_cases hp : checkSharedPrune entry bs = true
      · simp [runSharedTree, he, hp] at h
        subst out
        intro w
        constructor
        · intro hz
          simp at hz
        · rintro ⟨hw, hr⟩
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
          have hg := List.all_eq_true.mp ht entry (List.mem_of_getElem? he)
          have hh := checkSharedPrune_sound entry bs gs hg hp
          rw [hs] at hh
          exact (not_le_of_gt (checkProjectionPrune_sound _ _ _ _ hh x hx) hr).elim
      · simp [runSharedTree, he, hp] at h
  | split t0 t1 ih0 ih1 =>
    cases xs with
    | nil => simp [runSharedTree] at h
    | cons a xs =>
      have hnext (b : Bool) : gs.drop (bs ++ [b]).length = xs := by
        rw [List.length_append, List.length_singleton]
        have hh := congrArg (List.drop 1) hs
        simpa [List.drop_drop, Nat.add_comm] using hh
      have hb₀ : chosenXor (bs ++ [false]) gs = chosenXor bs gs := by
        rw [chosenXor_append_choice bs gs false a xs hs]
        simp
      have hb₁ : chosenXor (bs ++ [true]) gs = chosenXor bs gs ^^^ a := by
        rw [chosenXor_append_choice bs gs true a xs hs]
        simp
      cases h0 : runSharedTree gs table t0 (bs ++ [false]) xs <;>
        cases h1 : runSharedTree gs table t1 (bs ++ [true]) xs <;>
          simp [runSharedTree, h0, h1] at h
      subst out
      intro w
      rw [List.mem_append, ih0 _ _ (hnext false) _ h0, ih1 _ _ (hnext true) _ h1,
        hb₀, hb₁, affineWords_cons, List.mem_append]
      exact or_and_right.symm

theorem runSharedExternalCover_spec (small large : List (BitVec 49))
    (cert : SharedCoverCertificate) (out : List (BitVec 49))
    (h : runSharedExternalCover small large cert = some out) :
    ∀ w, w ∈ out ↔ w ∈ externalLowRank small large := by
  by_cases hc : (checkSamePackedSpan large cert.generators &&
      cert.table.all (checkProjectionEntry cert.generators)) = true
  · cases hr : runSharedTree cert.generators cert.table cert.tree [] cert.generators with
    | none => simp [runSharedExternalCover, hc, hr] at h
    | some results =>
      simp only [runSharedExternalCover, hc, ite_true, hr, Option.map_some, Option.some.injEq] at h
      rw [← h]
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hs, ht⟩ := hc
      intro w
      have ha : affineWords (chosenXor [] cert.generators) cert.generators =
          spanWords cert.generators := by simp [chosenXor, affineWords]
      rw [List.mem_filter, bne_iff_ne, runSharedTree_spec _ _ ht _ _ _ rfl _ hr,
        List.length_nil, List.drop_zero, ha,
        mem_externalLowRank, finrank_packedOperator, mem_spanWords_iff,
        ← (checkSamePackedSpan_iff _ _).mp hs, ← mem_spanWords_iff, ← packedOperator_mem_packedSpan_iff]
      have hz : reduceEchelon (buildEchelon small) w = 0 ↔
          packedOperator w ∈ packedSpan small := by
        rw [reduceEchelon_eq_zero_iff _ (buildEchelon_spec small).1, (buildEchelon_spec small).2,
          ← mem_spanWords_iff, packedOperator_mem_packedSpan_iff]
      exact ⟨fun ⟨⟨hl, hq⟩, hn⟩ => ⟨hl, (not_congr hz).mp hn, hq⟩,
        fun ⟨hl, hn, hq⟩ => ⟨⟨hl, hq⟩, (not_congr hz).mpr hn⟩⟩
  · simp [runSharedExternalCover, hc] at h

end Lemmata.GF128Rank

end

/-! SeedCertificates -/

@[expose] public section

namespace Lemmata.GF128Rank

theorem readSharedTree_sound (fuel : ℕ) (xs rest : List ℕ) (t : SharedLowRankCover)
    (h : readSharedTree fuel xs = some (t, rest)) : xs = t.tokens ++ rest := by
  induction fuel generalizing xs rest t with
  | zero => simp [readSharedTree] at h
  | succ fuel ih =>
    match xs with
    | [] => simp [readSharedTree] at h
    | 0 :: xs =>
      simp only [readSharedTree, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
    | 1 :: xs =>
      cases ha : readSharedTree fuel xs with
      | none => simp [readSharedTree, ha] at h
      | some a =>
        obtain ⟨a, remain⟩ := a
        cases hb : readSharedTree fuel remain with
        | none => simp [readSharedTree, ha, hb] at h
        | some b =>
          obtain ⟨b, last⟩ := b
          simp [readSharedTree, ha, hb] at h
          rcases h with ⟨rfl, rfl⟩
          rw [ih _ _ _ ha, ih _ _ _ hb, SharedLowRankCover.tokens, List.cons_append,
            List.append_assoc]
    | (i + 2) :: xs =>
      simp only [readSharedTree, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl

theorem readSharedTree_complete (t : SharedLowRankCover) (rest : List ℕ) (fuel : ℕ)
    (h : t.tokens.length ≤ fuel) :
    readSharedTree fuel (t.tokens ++ rest) = some (t, rest) := by
  induction t generalizing fuel rest with
  | direct =>
    cases fuel <;> simp [SharedLowRankCover.tokens, readSharedTree] at *
  | project i =>
    cases fuel <;> simp [SharedLowRankCover.tokens, readSharedTree] at *
  | split a b iha ihb =>
    cases fuel with
    | zero => simp [SharedLowRankCover.tokens] at h
    | succ fuel =>
      simp only [SharedLowRankCover.tokens, List.length_cons, List.length_append, Nat.succ_le_succ_iff] at h
      rw [SharedLowRankCover.tokens, List.cons_append, List.append_assoc, readSharedTree]
      simp [iha _ _ (by omega : a.tokens.length ≤ fuel), ihb _ _ (by omega : b.tokens.length ≤ fuel)]

noncomputable def seedOperators (cert : PackedSeedCertificate) : Fin 14 → Operator :=
  packedOperator ∘ fun i => cert.rows[i.val]?.getD 0

theorem checkSeedCensus_sound (cert : PackedSeedCertificate) (h : checkSeedCensus cert = true) :
    ∀ w ∈ externalLowRank cert.rows (addPackedSlices cert.rows), w ∈ cert.words := by
  unfold checkSeedCensus at h
  split at h
  · rename_i tree ht
    split at h
    · rename_i found hf
      intro w hw
      have hh := (runSharedExternalCover_spec _ _ _ _ hf w).mpr hw
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h w hh)
    · contradiction
  · contradiction

theorem seed_rows_eq_ofFn (cert : PackedSeedCertificate) (h : cert.rows.length = 14) :
    List.ofFn (fun i : Fin 14 => cert.rows[i.val]?.getD 0) = cert.rows := by
  apply List.ext_getElem
  · simp [h]
  · intro i h₁ h₂
    simp only [List.getElem_ofFn, List.getElem?_eq_getElem h₂, Option.getD_some]

/-- Every checked seed excludes all independent six-term extensions whose
span contains all multiplication slices. -/
theorem checkPackedSeed_sound (cert : PackedSeedCertificate) (h : checkPackedSeed cert = true)
    (C : Fin 6 → Operator) (hC : ∀ i, IsRankOne (C i))
    (hspan : sliceSpace ≤ Submodule.span F₂ (Set.range (Sum.elim (seedOperators cert) C))) :
    ¬ LinearIndependent F₂ (Sum.elim (seedOperators cert) C) := by
  simp only [checkPackedSeed, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hlen, h14⟩, h18⟩, hRank⟩, hcheck⟩, hc⟩ := h
  let seed : Fin 14 → BitVec 49 := fun i => cert.rows[i.val]?.getD 0
  have he : List.ofFn seed = cert.rows := seed_rows_eq_ofFn cert hlen
  have hf : PairFibreConditions (packedOperator ∘ seed) := by
    apply pairFibreConditions_of_checked_words seed cert.words
    · rw [he]
      exact checkSeedCensus_sound cert hc
    · exact hRank
    · rwa [he]
  have hi := packedSeed_intersection seed (he.symm ▸ h14) (he.symm ▸ h18)
  exact rank14_extension_excluded _ _ hC hspan hi hf

/-- The batch conclusion refers to the original word list, with coverage
verified for every accepted record. -/
theorem checkPackedSeeds_sound (records : List PackedSeedCertificate)
    (h : records.all checkPackedSeed = true)
    (rows : List (BitVec 49)) (hr : rows ∈ records.map PackedSeedCertificate.rows)
    (C : Fin 6 → Operator) (hC : ∀ i, IsRankOne (C i))
    (hspan : sliceSpace ≤ Submodule.span F₂ (Set.range
      (Sum.elim (packedOperator ∘ fun i : Fin 14 => rows[i.val]?.getD 0) C))) :
    ¬ LinearIndependent F₂
      (Sum.elim (packedOperator ∘ fun i : Fin 14 => rows[i.val]?.getD 0) C) := by
  obtain ⟨cert, hc, rfl⟩ := List.mem_map.mp hr
  exact checkPackedSeed_sound cert (List.all_eq_true.mp h cert hc) C hC hspan

/-- A seed excludes arbitrary independent six-term extensions by rank-one
operators even when the input forms of the two axes differ. -/
def ExcludesPackedSeed (rows : List (BitVec 49)) : Prop :=
  let B : Fin 14 → Operator := packedOperator ∘ fun i => rows[i.val]?.getD 0
  ∀ C : Fin 6 → Operator, (∀ i, IsRankOne (C i)) →
    sliceSpace ≤ Submodule.span F₂ (Set.range (Sum.elim B C)) →
    ¬ LinearIndependent F₂ (Sum.elim B C)

theorem checkedSeedList_excludesPackedSeed (records : List PackedSeedCertificate)
    (h : records.all checkPackedSeed = true) (rows : List (List (BitVec 49)))
    (he : records.map PackedSeedCertificate.rows = rows) :
    ∀ row ∈ rows, ExcludesPackedSeed row := by
  intro row hrow
  exact checkPackedSeeds_sound records h row (he.symm ▸ hrow)

theorem excludesPackedSeed_append (rows₁ rows₂ : List (List (BitVec 49)))
    (h₁ : ∀ row ∈ rows₁, ExcludesPackedSeed row)
    (h₂ : ∀ row ∈ rows₂, ExcludesPackedSeed row) :
    ∀ row ∈ rows₁ ++ rows₂, ExcludesPackedSeed row := by
  intro row h
  exact (List.mem_append.mp h).elim (h₁ row) (h₂ row)

theorem excludesPackedSeed_rawIds (ids : List (List ℕ))
    (rows : List (List (BitVec 49)))
    (he : ids.map (List.map packedSeedAtom) = rows)
    (h : ∀ row ∈ rows, ExcludesPackedSeed row) :
    ∀ ks ∈ ids, ExcludesPackedSeed (ks.map packedSeedAtom) := by
  intro ks hks
  apply h
  rw [← he]
  exact List.mem_map.mpr ⟨ks, hks, rfl⟩

end Lemmata.GF128Rank

end
