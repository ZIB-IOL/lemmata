module

public import Lemmata.GF128Rank.ProjectedSearch
public import Lemmata.GF128Rank.ProjectedTagsCompute

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule

private def boundedIndices (xs : List (Nat × SearchWord)) : Prop :=
  ∀ p ∈ xs, p.1 < 64

/-- Store the latest position in the low six bits. A leading one marks
the end of the sequence, including when a position is zero. -/
private def indexCode : List (Nat × SearchWord) → Nat
  | [] => 1
  | (i, _) :: rest => i + 64 * indexCode rest

private theorem indexCode_bounds (xs : List (Nat × SearchWord)) (h : boundedIndices xs) :
    1 ≤ indexCode xs ∧ indexCode xs < 2 ^ (6 * xs.length + 1) := by
  induction xs with
  | nil => decide
  | cons p xs ih =>
    obtain ⟨i,w⟩ := p
    have hi := h (i,w) (by simp)
    obtain ⟨hl,hu⟩ := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    change i + 64 * indexCode xs ≥ 1 ∧ i + 64 * indexCode xs < 2 ^ (6 * (xs.length + 1) + 1)
    rw [show 6 * (xs.length + 1) + 1 = (6 * xs.length + 1) + 6 by omega, Nat.pow_add]
    have hi' : i < 64 := hi
    omega

private theorem indexCode_fits {xs : List (Nat × SearchWord)} (h : boundedIndices xs)
    (hlen : xs.length ≤ 10) : indexCode xs < 2 ^ 64 :=
  (indexCode_bounds xs h).2.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

private theorem lowSearchIndex_nat (w : UInt64) : lowSearchIndex w = w.toNat % 64 := by
  unfold lowSearchIndex
  rw [UInt64.toNat_and]
  change w.toNat &&& (2 ^ 6 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]

private theorem index_shift_nat (w : UInt64) (n : Nat) (hn : n < 64) :
    (w >>> n.toUInt64).toNat = w.toNat / 2 ^ n := by
  have hn' : n < 2 ^ 64 := by omega
  rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hn', Nat.mod_eq_of_lt hn,
    Nat.shiftRight_eq_div_pow]

private theorem shiftSix_nat (w : UInt64) : (w >>> 6).toNat = w.toNat / 64 :=
  index_shift_nat w 6 (by decide)

private theorem shiftTwelve_nat (w : UInt64) : (w >>> 12).toNat = w.toNat / 4096 :=
  index_shift_nat w 12 (by decide)

private theorem indexCode_push (i : Nat) (w : SearchWord) (xs : List (Nat × SearchWord))
    (h : boundedIndices ((i,w) :: xs)) (hlen : xs.length < 10) :
    ((indexCode xs).toUInt64 <<< 6) + i.toUInt64 = (indexCode ((i,w) :: xs)).toUInt64 := by
  have hi := h (i,w) (by simp)
  have ht := indexCode_fits (fun p hp => h p (List.mem_cons_of_mem _ hp)) (by omega)
  have hh := indexCode_fits h (by simp; omega)
  have hi' : i < 2 ^ 64 := by change i < 64 at hi; omega
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat_of_lt' ht,
    UInt64.toNat_ofNat_of_lt' hi', UInt64.toNat_ofNat_of_lt' hh]
  change ((indexCode xs <<< 6) % 2 ^ 64 + i) % 2 ^ 64 = _
  rw [Nat.shiftLeft_eq]
  have hpos : i + 64 * indexCode xs < 2 ^ 64 := hh
  have hshift : indexCode xs * 2 ^ 6 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hshift, Nat.mod_eq_of_lt (by omega : indexCode xs * 2 ^ 6 + i < 2 ^ 64)]
  change indexCode xs * 64 + i = i + 64 * indexCode xs
  omega

private theorem projectIndices_eq (blocks : List PrefixBlock) (xs : List (Nat × SearchWord))
    (h : boundedIndices xs) (hl : xs.length ≤ 10) :
    projectIndices blocks (indexCode xs).toUInt64 = projectedPrefix blocks xs := by
  cases blocks with
  | nil => rfl
  | cons block blocks =>
    cases block with
    | one table =>
      cases blocks with
      | cons => rfl
      | nil =>
        match xs with
        | [] => rfl
        | [(i,w)] =>
          have hi : i < 64 := h (i,w) (by simp)
          have hu := indexCode_fits h hl
          unfold projectIndices projectedPrefix
          have hd : ((indexCode [(i,w)]).toUInt64 >>> 6).toNat = 1 := by
            rw [shiftSix_nat, UInt64.toNat_ofNat_of_lt' hu]
            change (i + 64) / 64 = 1
            omega
          have hm : lowSearchIndex (indexCode [(i,w)]).toUInt64 = i := by
            rw [lowSearchIndex_nat, UInt64.toNat_ofNat_of_lt' hu]
            change (i + 64) % 64 = i
            omega
          rw [show (indexCode [(i,w)]).toUInt64 >>> 6 = 1 from UInt64.toNat_inj.mp hd]
          simp [hm]
        | (i,w) :: (j,v) :: rest =>
          have hu := indexCode_fits h hl
          have hp := (indexCode_bounds rest (fun p hp => h p (by simp [hp]))).1
          have hd : ((indexCode ((i,w) :: (j,v) :: rest)).toUInt64 >>> 6).toNat ≠ 1 := by
            rw [shiftSix_nat, UInt64.toNat_ofNat_of_lt' hu]
            change (i + 64 * (j + 64 * indexCode rest)) / 64 ≠ 1
            omega
          simp [projectIndices, projectedPrefix, show (indexCode ((i,w) :: (j,v) :: rest)).toUInt64 >>> 6 ≠ 1 from
            fun he => hd (congrArg UInt64.toNat he)]
    | two rows =>
      match xs with
      | [] => rfl
      | [(i,w)] =>
        have hi : i < 64 := h (i,w) (by simp)
        have hu := indexCode_fits h hl
        have hsmall : (indexCode [(i,w)]).toUInt64 < 4096 := by
          change (indexCode [(i,w)]).toUInt64.toNat < 4096
          rw [UInt64.toNat_ofNat_of_lt' hu]
          change i + 64 < 4096
          omega
        simp [projectIndices, projectedPrefix, hsmall]
      | (i,w) :: (j,v) :: rest =>
        have hi : i < 64 := h (i,w) (by simp)
        have hj : j < 64 := h (j,v) (by simp)
        have hr : boundedIndices rest := fun p hp => h p (by simp [hp])
        have hu := indexCode_fits h hl
        have hp := (indexCode_bounds rest hr).1
        have hrlen : rest.length ≤ 10 := by simp at hl; omega
        let n := indexCode ((i,w) :: (j,v) :: rest)
        have hlarge : ¬ n.toUInt64 < 4096 := by
          change ¬ n.toUInt64.toNat < 4096
          rw [UInt64.toNat_ofNat_of_lt' hu]
          change ¬ i + 64 * (j + 64 * indexCode rest) < 4096
          omega
        have hfirst : lowSearchIndex n.toUInt64 = i := by
          rw [lowSearchIndex_nat, UInt64.toNat_ofNat_of_lt' hu]
          change (i + 64 * (j + 64 * indexCode rest)) % 64 = i
          omega
        have hsecond : lowSearchIndex (n.toUInt64 >>> 6) = j := by
          rw [lowSearchIndex_nat, shiftSix_nat, UInt64.toNat_ofNat_of_lt' hu]
          change ((i + 64 * (j + 64 * indexCode rest)) / 64) % 64 = j
          omega
        have htail : n.toUInt64 >>> 12 = (indexCode rest).toUInt64 := by
          apply UInt64.toNat_inj.mp
          rw [shiftTwelve_nat, UInt64.toNat_ofNat_of_lt' hu,
            UInt64.toNat_ofNat_of_lt' (indexCode_fits hr hrlen)]
          change (i + 64 * (j + 64 * indexCode rest)) / 4096 = indexCode rest
          omega
        change projectIndices (.two rows :: blocks) n.toUInt64 = _
        rw [projectIndices, if_neg hlarge, hfirst, hsecond, htail, projectedPrefix,
          projectIndices_eq blocks rest hr hrlen]

private theorem anyCompletionChoices_eq (step : ActiveSearchStep)
    (xs : List (Nat × SearchWord)) (h : boundedIndices xs) (hl : xs.length ≤ 10)
    (test : (Nat × SearchWord) → Bool) :
    anyCompletionChoices step (indexCode xs).toUInt64 test =
      (completionChoices step xs).any test := by
  unfold anyCompletionChoices completionChoices
  simp only [projectIndices_eq _ _ h hl]
  split
  · rfl
  ·
    split
    · rename_i hzero
      rw [beq_iff_eq.mp hzero]
      simp only [List.any_filter, UInt64.toBitVec_zero, BitVec.getLsbD_zero, Bool.false_and]
      induction step.choices <;> simp_all
    · simp only [List.any_filter, wordMaskHas_eq]

private theorem mem_completionChoices_in_step (step : ActiveSearchStep)
    (xs : List (Nat × SearchWord)) {p : Nat × SearchWord}
    (h : p ∈ completionChoices step xs) : p ∈ step.choices := by
  unfold completionChoices at h
  split at h
  · exact h
  · exact (List.mem_filter.mp h).1

private theorem any_nonempty_flatMap {α β : Type} (xs : List α) (f : α → List β) :
    xs.any (fun x => !(f x).isEmpty) = !(xs.flatMap f).isEmpty := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem]
  constructor
  · rintro ⟨x,hx,y,hy⟩
    exact ⟨y,List.mem_flatMap.mpr ⟨x,hx,hy⟩⟩
  · rintro ⟨y,hy⟩
    obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp hy
    exact ⟨x,hx,y,hy⟩

private theorem anyRankTwo_eq (f : SearchWord) (steps : List ActiveSearchStep)
    (xs : List (Nat × SearchWord)) (w : UInt64)
    (hxs : boundedIndices xs) (hlen : xs.length + steps.length ≤ 10)
    (hsteps : ∀ s ∈ steps, boundedIndices s.choices) :
    anyRankTwo steps (indexCode xs).toUInt64 w = !(searchLowRank 2 f steps xs w).isEmpty := by
  induction steps generalizing xs w with
  | nil =>
    simp only [anyRankTwo, searchLowRank]
    split <;> simp_all
  | cons step steps ih =>
    have hl : xs.length ≤ 10 := by simp at hlen; omega
    rw [anyRankTwo, searchLowRank]
    simp only [projectIndices_eq _ _ hxs hl]
    cases htest : step.tests.all (fun (start, p) =>
        searchWordRank 2 (start ^^^ projectedPrefix p xs))
    · simp
    · simp only [Bool.true_and, ite_true]
      rw [anyCompletionChoices_eq step xs hxs hl, ← any_nonempty_flatMap]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      have he (p : Nat × SearchWord) (hp : p ∈ completionChoices step xs) :
          anyRankTwo steps (((indexCode xs).toUInt64 <<< 6) + p.1.toUInt64) (w ^^^ matrixWord p.2) =
            !(searchLowRank 2 f steps (p :: xs) (w ^^^ matrixWord p.2)).isEmpty := by
        have hindex := hsteps step (by simp) p (mem_completionChoices_in_step step xs hp)
        have hxs' : boundedIndices (p :: xs) := by
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hindex
          · exact hxs q hq
        obtain ⟨i,a⟩ := p
        rw [indexCode_push i a xs hxs' (by simp at hlen; omega)]
        exact ih _ _ hxs' (by simp at hlen ⊢; omega) (fun s hs => hsteps s (List.mem_cons_of_mem _ hs))
      exact ⟨fun ⟨p,hp,h⟩ => ⟨p,hp,(he p hp).symm ▸ h⟩,
        fun ⟨p,hp,h⟩ => ⟨p,hp,he p hp ▸ h⟩⟩

private theorem tagRankAtMostTwo_span (test : SearchWord → Bool) (ts : List SearchWord)
    (a b : SearchWord) (h : tagRankAtMostTwo test ts a b = true) :
    ∃ a' b', (∀ f, inSpanTwo a b f = true → inSpanTwo a' b' f = true) ∧
      ∀ f ∈ ts, test f = true → inSpanTwo a' b' f = true := by
  induction ts generalizing a b with
  | nil => exact ⟨a,b,fun _ => id,by simp⟩
  | cons t ts ih =>
    rw [tagRankAtMostTwo] at h
    split at h
    · rename_i hskip
      obtain ⟨a',b',hs,ht⟩ := ih a b h
      refine ⟨a',b',hs,?_⟩
      intro f hf htest
      rcases List.mem_cons.mp hf with rfl | hf
      · have ht' : inSpanTwo a b f = true := by simpa [htest] using hskip
        exact hs f ht'
      · exact ht f hf htest
    · split at h
      · rename_i ha
        obtain rfl := beq_iff_eq.mp ha
        obtain ⟨a',b',hspan,ht⟩ := ih t b h
        have hsub (f : SearchWord) (hf : inSpanTwo 0 b f = true) : inSpanTwo t b f = true := by
          simp [inSpanTwo] at hf ⊢
          tauto
        refine ⟨a',b',fun f hf => hspan f (hsub f hf),?_⟩
        intro f hf htest
        rcases List.mem_cons.mp hf with rfl | hf
        · exact hspan f (by simp [inSpanTwo])
        · exact ht f hf htest
      · split at h
        · rename_i hb
          obtain rfl := beq_iff_eq.mp hb
          obtain ⟨a',b',hspan,ht⟩ := ih a t h
          have hsub (f : SearchWord) (hf : inSpanTwo a 0 f = true) : inSpanTwo a t f = true := by
            simp [inSpanTwo] at hf ⊢
            tauto
          refine ⟨a',b',fun f hf => hspan f (hsub f hf),?_⟩
          intro f hf htest
          rcases List.mem_cons.mp hf with rfl | hf
          · exact hspan f (by simp [inSpanTwo])
          · exact ht f hf htest
        · contradiction

private theorem searchLowRank_shift (budget : Nat) (f : SearchWord) (steps : List ActiveSearchStep)
    (xs : List (Nat × SearchWord)) (w : UInt64) {h : ProjectedHit}
    (hh : h ∈ searchLowRank budget f steps xs w) : h.shift = f := by
  induction steps generalizing xs w with
  | nil =>
    simp only [searchLowRank] at hh
    split at hh
    · obtain rfl := List.mem_singleton.mp hh
      rfl
    · contradiction
  | cons step steps ih =>
    simp only [searchLowRank] at hh
    split at hh
    · obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp hh
      exact ih _ _ hp
    · contradiction

private theorem completionPlan_length (budget : Nat) (tail : List ProjectionSpace)
    (preceding : List (List SearchWord)) (omitted : List SearchProjection) :
    (prepareCompletionPlan budget tail preceding omitted).length = tail.length := by
  induction tail generalizing preceding omitted with
  | nil => rfl
  | cons g gs ih => simp [prepareCompletionPlan, ih]

theorem checkProjectedTags_sound (groups : SplitBox) (shifts : List SearchWord)
    (h : checkProjectedTags groups shifts = true) :
    packedRankLETwo ((projectedHits 2 groups shifts).map ProjectedHit.shift) = true := by
  let steps := prepareCompletionPlan 2 (groups.map projectionSpace) [] []
  let test := fun f => anyRankTwo (activateSearch steps f) 1 (matrixWord f)
  let ts := (spanWords shifts).filter (· != 0)
  change (decide (groups.length ≤ 10) &&
    steps.all (fun step => step.step.choices.all fun p => p.1 < 64) &&
    tagRankAtMostTwo test ts 0 0) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlen,hindex⟩,htest⟩ := h
  obtain ⟨a,b,_,hspan⟩ := tagRankAtMostTwo_span test ts 0 0 htest
  have hbound (f : SearchWord) : ∀ s ∈ activateSearch steps f, boundedIndices s.choices := by
    intro s hs p hp
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hindex t ht) p hp)
  have hl (f : SearchWord) : (activateSearch steps f).length ≤ 10 := by
    simpa [steps, activateSearch, completionPlan_length] using hlen
  have htag (hit : ProjectedHit) (hh : hit ∈ projectedHits 2 groups shifts) :
      inSpanTwo a b hit.shift = true := by
    obtain ⟨f,hf,hh⟩ := List.mem_flatMap.mp hh
    split at hh
    · contradiction
    · rename_i hn
      have hshift := searchLowRank_shift 2 f (activateSearch steps f) [] _ hh
      rw [hshift]
      apply hspan f (List.mem_filter.mpr ⟨hf, bne_iff_ne.mpr (fun he => hn (beq_iff_eq.mpr he))⟩)
      change anyRankTwo (activateSearch steps f) (indexCode []).toUInt64 (matrixWord f) = true
      rw [anyRankTwo_eq f _ [] _ (by simp [boundedIndices]) (by simpa using hl f) (hbound f)]
      rw [Bool.not_eq_true']
      exact List.isEmpty_eq_false_iff_exists_mem.mpr ⟨hit,hh⟩
  apply (packedRankLETwo_iff _).mpr
  have hs : rowSpan ((projectedHits 2 groups shifts).map ProjectedHit.shift) ≤
      span F₂ {rowVector a,rowVector b} := by
    apply span_le.mpr
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨hit,hh,rfl⟩ := List.mem_map.mp hs
    exact inSpanTwo_iff_span.mp (htag hit hh)
  exact (finrank_mono hs).trans (dim_span_pair_le _ _)

end Lemmata.GF128Rank
