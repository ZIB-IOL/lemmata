module

public import Lemmata.GF128Rank.NativeWords
public import Lemmata.GF128Rank.SmallMatrix
public import Lemmata.GF128Rank.FastRankTwo
public import Lemmata.GF128Rank.GroupExclusion
public import Lemmata.GF128Rank.RowLane
public import Lemmata.GF128Rank.MatrixRankNative

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule

private def SearchProjection.packed (p : SearchProjection) (w : SearchWord) : SearchWord :=
  projectPacked (l := 7) (r := 7) p.left
    (ofMatrixWord (matrixTranspose (matrixWord p.rightTranspose))) w

@[simp] private theorem SearchProjection.packed_zero (p : SearchProjection) : p.packed 0#49 = 0#49 :=
  projectPacked_zero (l := 7) (r := 7) _ _

private theorem SearchProjection.packed_xor (p : SearchProjection) (a b : SearchWord) :
    p.packed (a ^^^ b) = p.packed a ^^^ p.packed b :=
  projectPacked_xor (l := 7) (r := 7) _ _ _ _

@[simp] private theorem ofMatrixWord_xor (a b : SearchWord) :
    ofMatrixWord (matrixWord a ^^^ matrixWord b) = a ^^^ b := by
  rw [← matrixWord_xor, ofMatrixWord_matrixWord]

private theorem SearchProjection.run_eq (p : SearchProjection) (w : SearchWord) :
    p.run w = matrixWord (p.packed w) := by
  rw [SearchProjection.packed, ← fastProjectMatrix_spec]
  exact (matrixWord_ofMatrixWord _).symm

private theorem projection_mem {tail spaces p} (h : p ∈ searchProjections tail spaces) :
    ∀ g ∈ tail, ∀ w ∈ g, p.packed w = 0 := by
  unfold searchProjections at h
  split at h
  · simp at h
  · obtain ⟨⟨cs,rs⟩,_,hp⟩ := List.mem_filterMap.mp h
    dsimp only at hp
    split at hp
    · contradiction
    · split at hp
      · rename_i hcheck
        have he := Option.some.inj hp
        subst p
        intro g hg w hw
        have hz := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hcheck g hg) w hw)
        have := congrArg ofMatrixWord hz
        rw [SearchProjection.run_eq, ofMatrixWord_matrixWord] at this
        exact this
      · contradiction

/-- Select one contribution from each group in order. -/
def WordChoices (groups : List (List SearchWord)) (values : List SearchWord) : Prop :=
  List.Forall₂ (fun g v => v ∈ g) groups values

@[simp] theorem sumPackedWords_nil : sumPackedWords [] = 0 := rfl
@[simp] theorem sumPackedWords_cons (v : SearchWord) (vs : List SearchWord) :
    sumPackedWords (v :: vs) = v ^^^ sumPackedWords vs := rfl

theorem sumPackedWords_append (a b : List SearchWord) :
    sumPackedWords (a ++ b) = sumPackedWords a ^^^ sumPackedWords b := by
  induction a with
  | nil => simp
  | cons x a ih => simp [ih, BitVec.xor_assoc]

theorem sumPackedWords_reverse (a : List SearchWord) :
    sumPackedWords a.reverse = sumPackedWords a := by
  induction a with
  | nil => rfl
  | cons v vs ih => simp [List.reverse_cons, sumPackedWords_append, ih, BitVec.xor_comm]

private theorem projection_sum_zero (p : SearchProjection) {tail choices : List _}
    (h : ∀ g ∈ tail, ∀ w ∈ g, p.packed w = 0) (hc : WordChoices tail choices) :
    p.packed (sumPackedWords choices) = 0 := by
  induction hc with
  | nil => simp
  | @cons g a gs rest ha _ ih =>
    rw [sumPackedWords_cons, SearchProjection.packed_xor,
      h g (by simp) a ha, ih (fun g hg => h g (by simp [hg]))]
    rfl

private def ValidPrefix : List (List SearchWord) → List (Nat × SearchWord) → Prop
  | g :: gs, (i, a) :: is => g[i]? = some a ∧ ValidPrefix gs is
  | [], [] => True
  | _, _ => False

private theorem projectedPrefix_spec (p : SearchProjection) (groups : List (List SearchWord))
    (indices : List (Nat × SearchWord)) (h : ValidPrefix groups indices) :
    projectedPrefix (preparePrefixBlocks (groups.map (fun xs => (xs.map p.run).toArray))) indices =
      matrixWord (p.packed (sumPackedWords (indices.map Prod.snd))) := by
  match groups, indices with
  | [], [] => simp [preparePrefixBlocks, projectedPrefix, matrixWord]
  | [xs], [(i,a)] =>
    have ha := h.1
    simp [preparePrefixBlocks, projectedPrefix, ha, SearchProjection.run_eq]
  | xs :: ys :: rest, (i,a) :: (j,b) :: indices =>
    obtain ⟨ha,hb,ht⟩ := h
    rw [List.map_cons, List.map_cons, preparePrefixBlocks, projectedPrefix,
      List.map_cons, List.map_cons, sumPackedWords_cons, sumPackedWords_cons,
      p.packed_xor, p.packed_xor, matrixWord_xor, matrixWord_xor,
      projectedPrefix_spec p rest indices ht]
    simp [ha, hb, SearchProjection.run_eq, UInt64.xor_assoc]
  | [], _ :: _ | _ :: _, [] | [_], (_,_) :: _ :: _ | _ :: _ :: _, [(_,_)] => simp [ValidPrefix] at h

theorem searchSmallRank_iff (budget : Nat) (w : SearchWord) :
    searchSmallRank budget w = true ↔ finrank F₂ (LinearMap.range (packedOperator w)) ≤ budget := by
  unfold searchSmallRank
  split
  · rename_i h
    obtain rfl := beq_iff_eq.mp h
    rw [packedRankTwoFast_eq, packedSmallRank_iff]
  · split
    · rename_i h
      obtain rfl := beq_iff_eq.mp h
      rw [packedRankThreeFast_eq, packedSmallRank_iff]
    · exact packedSmallRank_iff _ _

private theorem searchSmallRank_iff_matrix (budget : Nat) (w : SearchWord) :
    searchSmallRank budget w = true ↔ (matrixOfPacked (m := 7) (n := 7) w).rank ≤ budget := by
  rw [searchSmallRank_iff, finrank_packedOperator]

private theorem searchWordRank_eq (budget : Nat) (w : UInt64) :
    searchWordRank budget w = searchSmallRank budget (ofMatrixWord w) := by
  unfold searchWordRank
  split
  · rename_i h
    obtain rfl := beq_iff_eq.mp h
    apply Bool.eq_iff_iff.mpr
    rw [← matrixWord_ofMatrixWord, matrixRankTwoWord_iff, ofMatrixWord_matrixWord,
      searchSmallRank_iff_matrix]
    have := (ofMatrixWord w).isLt
    change (matrixWord (ofMatrixWord w)).toNat < 2 ^ 49
    rw [matrixWord_ofMatrixWord, UInt64.toNat_and]
    exact (Nat.and_le_right (n := w.toNat)).trans_lt (by decide)
  · rfl

private def VerifiedCompletion (batch : LastGroupBatch) (g : ProjectionSpace)
    (tail : List SearchWord) (preceding : List (List SearchWord)) : Prop :=
  ∃ p : SearchProjection,
    batch = ⟨prepareProjection p preceding, buildCompletionFilter (g.1.map p.run)⟩ ∧
      (∀ w ∈ tail, p.packed w = 0) ∧ (∀ w ∈ g.1, p.run w >>> 21 = 0)

private theorem prepareCompletion_verified {g : ProjectionSpace} {tail : List SearchWord}
    {p : SearchProjection} {preceding : List (List SearchWord)} {batch : LastGroupBatch}
    (h : prepareCompletion g.1 tail p preceding = some batch) :
    VerifiedCompletion batch g tail preceding := by
  unfold prepareCompletion at h
  dsimp only at h
  split at h
  · rename_i hcheck
    refine ⟨p, (Option.some.inj h).symm, ?_, ?_⟩
    · intro w hw
      have hz := beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hcheck).1 w hw)
      have hw' := congrArg ofMatrixWord hz
      rw [SearchProjection.run_eq, ofMatrixWord_matrixWord] at hw'
      exact hw'
    · intro w hw
      exact beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hcheck).2 _
        (List.mem_map_of_mem hw))
  · contradiction

private theorem adaptCompletion_verified {g : ProjectionSpace} {tail : List SearchWord}
    {p : SearchProjection} {preceding : List (List SearchWord)} {batch : LastGroupBatch}
    (h : adaptCompletion g tail p preceding = some batch) :
    VerifiedCompletion batch g tail preceding := by
  unfold adaptCompletion at h
  dsimp only at h
  split at h
  · contradiction
  · exact prepareCompletion_verified h

private theorem prepareCompletions_verified {g : ProjectionSpace} {gs : List ProjectionSpace}
    {preceding : List (List SearchWord)} {batch : LastGroupBatch}
    (h : batch ∈ prepareCompletions g gs preceding) :
    g.1.length ≤ 64 ∧ VerifiedCompletion batch g (gs.flatMap Prod.fst) preceding := by
  unfold prepareCompletions prepareCompletionsWith at h
  split at h
  · simp at h
  · rename_i hlen
    refine ⟨by omega, ?_⟩
    split at h
    · split at h
      · obtain ⟨p,_,hp⟩ := List.mem_filterMap.mp h
        split at hp
        · exact prepareCompletion_verified hp
        · contradiction
      · simp at h
    · cases gs with
      | nil =>
        apply adaptCompletion_verified
        exact Option.mem_toList.mp h
      | cons h' gs =>
        cases gs with
        | nil =>
          obtain ⟨p,_,hp⟩ := List.mem_filterMap.mp h
          simpa using adaptCompletion_verified hp
        | cons g' gs => simp at h

private theorem keepFold_bit (tests : List (UInt64 × LastGroupBatch)) (i : Nat)
    (indices : List (Nat × SearchWord)) (keep : UInt64)
    (h : ∀ (start : UInt64) (b : LastGroupBatch), (start,b) ∈ tests →
      (b.filter.mask (start ^^^ projectedPrefix b.projection.choices indices)).toBitVec.getLsbD i = true)
    (hk : keep.toBitVec.getLsbD i = true) :
    ((tests.foldl (fun keep (start,batch) =>
      keep &&& batch.filter.mask (start ^^^ projectedPrefix batch.projection.choices indices)) keep).toBitVec.getLsbD i) = true := by
  induction tests generalizing keep with
  | nil => exact hk
  | cons p ps ih =>
    obtain ⟨start,b⟩ := p
    rw [List.foldl_cons]
    apply ih _ (fun start b hmem => h start b (by simp [hmem]))
    change (keep &&& b.filter.mask (start ^^^ projectedPrefix b.projection.choices indices)).toBitVec.getLsbD i = true
    simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, hk, h start b (by simp), Bool.and_self]

private theorem completionChoices_keeps (budget : Nat) (g : ProjectionSpace)
    (gs : List ProjectionSpace) (groups : List (List SearchWord)) (indices : List (Nat × SearchWord))
    (f a : SearchWord) (rest : List SearchWord) (i : Nat)
    (hp : ValidPrefix groups indices) (ha : g.1[i]? = some a)
    (hb : WordChoices (gs.map Prod.fst) rest)
    (hr : searchSmallRank budget (f ^^^ sumPackedWords ((indices.map Prod.snd).reverse ++ a :: rest)) = true)
    (T : List (UInt64 × List PrefixBlock)) :
    let batches := if budget == 2 then prepareCompletions g gs groups else []
    (i,a) ∈ completionChoices
      ⟨g.1.zipIdx.map Prod.swap,T,batches.map (fun b => (b.projection.projection.run f,b)),
         decide (g.1.length ≤ 8)⟩ indices := by
  have hc : (i,a) ∈ g.1.zipIdx.map Prod.swap :=
    List.mem_map.mpr ⟨(a,i), List.mem_zipIdx_iff_getElem?.mpr ha, rfl⟩
  by_cases hbudget : budget = 2
  · subst budget
    let tests := (prepareCompletions g gs groups).map fun b => (b.projection.projection.run f,b)
    change (i,a) ∈ completionChoices ⟨g.1.zipIdx.map Prod.swap,T,tests,decide (g.1.length ≤ 8)⟩ indices
    unfold completionChoices
    split
    · exact hc
    · rename_i hnot
      apply List.mem_filter.mpr
      refine ⟨hc,?_⟩
      have hnonempty : ∃ b ∈ prepareCompletions g gs groups, True := by
        cases hh : prepareCompletions g gs groups with
        | nil =>
          have : tests.isEmpty = true := by simp [tests,hh]
          exact False.elim (hnot this)
        | cons b bs => exact ⟨b,by simp,True.intro⟩
      obtain ⟨b,hb',_⟩ := hnonempty
      have hil := (List.getElem?_eq_some_iff.mp ha).1
      have hi : i < 64 := hil.trans_le (prepareCompletions_verified hb').1
      simp only [decide_eq_true_eq]
      apply keepFold_bit
      · intro start b hmem
        obtain ⟨b',hb',he⟩ := List.mem_map.mp hmem
        cases he
        obtain ⟨_,p,rfl,hzero,hsmall⟩ := prepareCompletions_verified hb'
        have hmemZero : ∀ h ∈ gs.map Prod.fst, ∀ w ∈ h, p.packed w = 0 := by
          intro h hh w hw
          obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hh
          exact hzero w (List.mem_flatMap.mpr ⟨x,hx,hw⟩)
        have hlen : (g.1.map p.run).length = g.1.length := List.length_map p.run
        rw [← hlen]
        apply completionFilter_has _ _ (p.run a) i (by simp [ha]) hi
          (hsmall a (List.mem_of_getElem? ha))
        unfold prepareProjection
        rw [projectedPrefix_spec p _ _ hp, SearchProjection.run_eq p f, SearchProjection.run_eq p a,
          ← matrixWord_xor, ← matrixWord_xor, ofMatrixWord_matrixWord, ← p.packed_xor, ← p.packed_xor]
        have he : p.packed (f ^^^ sumPackedWords ((indices.map Prod.snd).reverse ++ a :: rest)) =
            p.packed (f ^^^ sumPackedWords (indices.map Prod.snd) ^^^ a) := by
          rw [sumPackedWords_append, sumPackedWords_reverse, sumPackedWords_cons, p.packed_xor,
            p.packed_xor, p.packed_xor, p.packed_xor, p.packed_xor,
            projection_sum_zero p hmemZero hb]
          rw [BitVec.xor_assoc]
          congr 2
          exact BitVec.xor_zero
        rw [← he, SearchProjection.packed, projectPacked_spec]
        exact (rank_project_le _ _ _).trans ((searchSmallRank_iff_matrix _ _).mp hr)
      · change (BitVec.allOnes 64).getLsbD (if g.1.length ≤ 8 then 8 * i + 7 else i) = true
        rw [BitVec.getLsbD_allOnes]
        apply decide_eq_true
        split <;> omega
  · simpa [completionChoices, hbudget] using hc

set_option maxHeartbeats 1500000 in
private theorem searchLowRank_complete (budget : Nat)
    (tail : List (List SearchWord × List (BitVec 7) × List (BitVec 7)))
    (groups : List (List SearchWord)) (indices : List (Nat × SearchWord)) (f : SearchWord)
    (vs : List SearchWord) (omitted : List SearchProjection) (hp : ValidPrefix groups indices) (hv : WordChoices (tail.map Prod.fst) vs)
    (hr : searchSmallRank budget (f ^^^ sumPackedWords ((indices.map Prod.snd).reverse ++ vs)) = true) :
    ⟨f ^^^ sumPackedWords ((indices.map Prod.snd).reverse ++ vs), f,
      (indices.map Prod.snd).reverse ++ vs⟩ ∈
      searchLowRank budget f (activateSearch (prepareCompletionPlan budget tail groups omitted) f) indices
        (matrixWord (f ^^^ sumPackedWords (indices.map Prod.snd))) := by
  induction tail generalizing groups indices vs omitted with
  | nil =>
    cases hv
    simpa [prepareCompletionPlan, activateSearch, searchLowRank, sumPackedWords_reverse, searchWordRank_eq] using hr
  | cons g gs ih =>
    have htests : ∀ p ∈ searchProjections ((g :: gs).map Prod.fst) ((g :: gs).map Prod.snd),
        searchSmallRank budget (ofMatrixWord (p.run f ^^^
          projectedPrefix (prepareProjection p groups).choices indices)) = true := by
      intro p h
      rw [prepareProjection, projectedPrefix_spec p _ _ hp, SearchProjection.run_eq, ← matrixWord_xor,
        ofMatrixWord_matrixWord]
      have he : p.packed (f ^^^ sumPackedWords ((indices.map Prod.snd).reverse ++ vs)) =
          p.packed f ^^^ p.packed (sumPackedWords (indices.map Prod.snd)) := by
        rw [sumPackedWords_append, sumPackedWords_reverse, p.packed_xor, p.packed_xor,
          projection_sum_zero p (projection_mem h) hv]
        change p.packed f ^^^ (p.packed (sumPackedWords (indices.map Prod.snd)) ^^^ 0#49) = _
        rw [BitVec.xor_zero]
      rw [← he, searchSmallRank_iff_matrix]
      unfold SearchProjection.packed
      rw [projectPacked_spec]
      exact (rank_project_le _ _ _).trans ((searchSmallRank_iff_matrix _ _).mp hr)
    rw [prepareCompletionPlan, activateSearch, List.map_cons, searchLowRank]
    simp only [searchWordRank_eq]
    have ht : (List.map (fun p => (p.projection.run f, p.choices))
          (((searchProjections ((g :: gs).map Prod.fst) ((g :: gs).map Prod.snd)).filter
            (fun p => !(omitted.contains p))).map
            (prepareProjection · groups))).all
        (fun (start, choices) =>
          searchSmallRank budget (ofMatrixWord (start ^^^ projectedPrefix choices indices))) = true := by
      simp only [List.map_map, List.all_eq_true, List.mem_map, Function.comp_apply]
      rintro - ⟨p,hp,rfl⟩
      exact htests p (List.mem_filter.mp hp).1
    simp only [ht, ite_true, List.mem_flatMap]
    cases hv with
    | @cons _ a _ rest ha hb =>
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ha
      refine ⟨(i,a), ?_, ?_⟩
      · exact completionChoices_keeps budget g gs groups indices f a rest i hp hi hb hr _
      · have hall : ((List.map Prod.snd ((i,a) :: indices)).reverse ++ rest) =
            (indices.map Prod.snd).reverse ++ a :: rest := by simp
        have hbase : f ^^^ sumPackedWords (List.map Prod.snd ((i,a) :: indices)) =
            (f ^^^ sumPackedWords (indices.map Prod.snd)) ^^^ a := by
          simp only [List.map_cons, sumPackedWords_cons]
          ac_rfl
        let batches := if budget == 2 then prepareCompletions g gs groups else []
        have hh := ih (g.1 :: groups) ((i,a) :: indices) rest
          (batches.map fun b => b.projection.projection) ⟨hi,hp⟩ hb (hall.symm ▸ hr)
        simpa only [hall, hbase, matrixWord_xor, activateSearch] using hh

theorem projectedHits_complete (budget : Nat) (groups : SplitBox) (shifts : List SearchWord)
    (f : SearchWord) (values : List SearchWord) (hf : f ∈ spanWords shifts) (hn : f ≠ 0)
    (hv : WordChoices (groups.map groupContributions) values)
    (hr : searchSmallRank budget (f ^^^ sumPackedWords values) = true) :
    ⟨f ^^^ sumPackedWords values, f, values⟩ ∈ projectedHits budget groups shifts := by
  unfold projectedHits projectedHitsWith
  apply List.mem_flatMap.mpr
  refine ⟨f,hf,?_⟩
  simp only [beq_iff_eq, hn, ite_false]
  have he : (groups.map projectionSpace).map Prod.fst = groups.map groupContributions := by
    rw [List.map_map]; rfl
  have hh := searchLowRank_complete budget (groups.map projectionSpace) [] [] f values [] trivial
    (he.symm ▸ hv) (by simpa using hr)
  simpa using hh

private theorem spanWords_parts (parts : List (List SearchWord)) (w : SearchWord)
    (hw : w ∈ spanWords parts.flatten) :
    ∃ values, WordChoices (parts.map spanWords) values ∧ sumPackedWords values = w := by
  induction parts generalizing w with
  | nil =>
    have : w = 0 := by simpa [spanWords] using hw
    exact ⟨[], List.Forall₂.nil, this.symm⟩
  | cons p ps ih =>
    obtain ⟨v,hv,u,hu,rfl⟩ := (mem_spanWords_append p ps.flatten w).mp hw
    obtain ⟨values,hc,rfl⟩ := ih u hu
    exact ⟨v :: values, List.Forall₂.cons hv hc, rfl⟩

private theorem wordChoices_of_split (groups : SplitBox) (parts : List (List SearchWord))
    (values : List SearchWord) (hp : parts ∈ chooseSplittings groups)
    (h : WordChoices (parts.map spanWords) values) :
    WordChoices (groups.map groupContributions) values := by
  induction groups generalizing parts values with
  | nil =>
    have : parts = [] := by simpa [chooseSplittings] using hp
    subst parts
    exact h
  | cons g gs ih =>
    obtain ⟨p,hpg,ps,hps,rfl⟩ : ∃ p ∈ g, ∃ ps ∈ chooseSplittings gs, p :: ps = parts := by
      simpa only [chooseSplittings, List.mem_flatMap, List.mem_map] using hp
    cases h with
    | cons hval hrest =>
      refine List.Forall₂.cons ?_ (ih ps _ hps hrest)
      exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨p,hpg,hval⟩)

theorem groupSumWords_mem (groups : SplitBox) (parts : List (List (BitVec 49)))
    (h : groups.all (fun opts => opts.all (fun atoms => sumPackedWords atoms == sumPackedWords (opts.headD []))) = true)
    (hp : parts ∈ chooseSplittings groups) :
    packedSpan (groupSumWords groups) ≤ packedSpan parts.flatten := by
  have hsum (xs : List (BitVec 49)) : sumPackedWords xs ∈ spanWords xs := by
    induction xs with
    | nil => simp [sumPackedWords,spanWords]
    | cons x xs ih =>
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨_,ih,rfl⟩
  have he : groupSumWords groups = parts.map sumPackedWords := by
    induction groups generalizing parts with
    | nil =>
      have hp' : parts = [] := by simpa [chooseSplittings] using hp
      subst parts
      rfl
    | cons g gs ih =>
      obtain ⟨p,hp',ps,hps,rfl⟩ : ∃ p ∈ g, ∃ ps ∈ chooseSplittings gs, p :: ps = parts := by
        simpa only [chooseSplittings,List.mem_flatMap,List.mem_map] using hp
      obtain ⟨hg,hgs⟩ := Bool.and_eq_true_iff.mp h
      exact congrArg₂ List.cons (beq_iff_eq.mp (List.all_eq_true.mp hg p hp')).symm (ih ps hgs hps)
  rw [he,packedSpan_eq]
  apply span_le.mpr
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
  have hsub : packedSpan p ≤ packedSpan parts.flatten := by
    rw [packedSpan_eq,packedSpan_eq]
    apply span_mono
    rintro A ⟨x,hx,rfl⟩
    exact ⟨x,List.mem_flatten.mpr ⟨p,hp,hx⟩,rfl⟩
  exact hsub ((packedOperator_mem_packedSpan_iff _ _).mpr (hsum _))

theorem checkGroupSumComplement_span (groups : SplitBox) (parts : List (List SearchWord))
    (field : List SearchWord) (hp : parts ∈ chooseSplittings groups)
    (hc : checkGroupSumComplement groups field = true) :
    packedSpan (parts.flatten ++ field) = packedSpan (addPackedSlices parts.flatten) := by
  obtain ⟨hcheck,hspan⟩ := Bool.and_eq_true_iff.mp hc
  have hb : packedSpan (groupSumWords groups) ≤ packedSpan parts.flatten :=
    groupSumWords_mem _ _ hcheck hp
  have hh := congrArg (Submodule.map flatOperator.toLinearMap) ((checkSamePackedSpan_iff _ _).mp hspan)
  change packedSpan (groupSumWords groups ++ field) = packedSpan (addPackedSlices (groupSumWords groups)) at hh
  rw [packedSpan_append,addPackedSlices,packedSpan_append,packedSpan_slices] at hh
  have he := congrArg (fun S : Submodule F₂ Operator => packedSpan parts.flatten ⊔ S) hh
  rw [← sup_assoc,← sup_assoc,sup_eq_left.mpr hb] at he
  rw [packedSpan_append, addPackedSlices, packedSpan_append, packedSpan_slices]
  exact he

/-- Only external low-rank words are needed. Their witnesses record group
contributions compatible with each actual split, and their field shift. -/
theorem projectedHits_cover (budget : Nat) (groups : SplitBox) (parts : List (List SearchWord))
    (field : List SearchWord) (hp : parts ∈ chooseSplittings groups)
    (hc : checkGroupSumComplement groups field = true) (w : SearchWord)
    (hS : packedOperator w ∈ packedSpan (addPackedSlices parts.flatten))
    (hU : packedOperator w ∉ packedSpan parts.flatten)
    (hr : finrank F₂ (LinearMap.range (packedOperator w)) ≤ budget) :
    ∃ hit ∈ projectedHits budget groups field, hit.word = w ∧
      packedOperator (w ^^^ hit.shift) ∈ packedSpan parts.flatten ∧
      WordChoices (parts.map spanWords) hit.contributions := by
  rw [← checkGroupSumComplement_span groups parts field hp hc,
    packedOperator_mem_packedSpan_iff] at hS
  obtain ⟨s,hs,f,hf,he⟩ := (mem_spanWords_append _ _ _).mp hS
  have hn : f ≠ 0 := by
    rintro rfl
    simp at he
    exact hU (he ▸ (packedOperator_mem_packedSpan_iff _ _).mpr hs)
  obtain ⟨values,hval,hv⟩ := spanWords_parts _ _ hs
  have he' : f ^^^ sumPackedWords values = w := by rwa [hv, BitVec.xor_comm]
  refine ⟨⟨w,f,values⟩, ?_, rfl, ?_, hval⟩
  · rw [← he']
    exact projectedHits_complete budget groups field f values hf hn
      (wordChoices_of_split groups parts values hp hval) ((searchSmallRank_iff _ _).mpr (he'.symm ▸ hr))
  · rw [← he, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    exact (packedOperator_mem_packedSpan_iff _ _).mpr hs

end Lemmata.GF128Rank
