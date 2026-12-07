module

public import Lemmata.GF128Rank.CodeColumnSemantics
public import Lemmata.GF128Rank.AxisResidual
public import Lemmata.GF128Rank.FinalCutCompute
public import Lemmata.GF128Rank.RankThreeFactors
public import Lemmata.GF128Rank.ParityOrbitCompute
public import Lemmata.GF128Rank.PackedCodes
public import Lemmata.GF128Rank.ParityKernel
public import Lemmata.GF128Rank.LowerReduction

/-! PackedLiftSemantics -/

@[expose] public section

namespace Lemmata.GF128Rank

theorem liftMask_zero {d : ℕ} : liftMask false (0 : BitVec d) = 0 := by
  simp [liftMask]

theorem liftMask_one {d : ℕ} : liftMask true (0 : BitVec d) = 1 := by
  simp [liftMask]

theorem liftMask_injective {d : ℕ} {a b : Bool} {v w : BitVec d}
    (h : liftMask a v = liftMask b w) : a = b ∧ v = w := by
  refine ⟨?_, ?_⟩
  · have he := congrArg (fun x => rowVector x 0) h
    rw [liftMask_head, liftMask_head] at he
    cases a <;> cases b <;> simp_all
  · apply rowVector_injective
    funext j
    have he := congrArg (fun x : BitVec (d + 1) => rowVector x j.succ) h
    rwa [liftMask_tail, liftMask_tail] at he

theorem exists_liftMask {d : ℕ} (w : BitVec (d + 1)) :
    ∃ (b : Bool) (v : BitVec d), w = liftMask b v := by
  let b := w.getLsbD 0
  let v := packCoordinates (fun i : Fin d => rowVector w i.succ)
  refine ⟨b, v, rowVector_injective ?_⟩
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [liftMask_head]
    rfl
  · rw [liftMask_tail, rowVector_packCoordinates]

theorem codeDot_liftMask {d : ℕ} (hd : d + 1 ≤ 7)
    (a b : Bool) (v w : BitVec d) :
    codeDot (liftMask a v) (liftMask b w) = (codeDot v w ^^ (a && b)) := by
  apply Bool.eq_iff_iff.mpr
  have h := codeDot_spec hd (liftMask b w) (liftMask a v)
  rw [codeDot_comm (liftMask b w), columnForm_liftMask, liftMask_head,
    show rowVector (liftMask a v) ∘ Fin.succ = rowVector v by
      funext i; exact liftMask_tail a v i, ← codeDot_spec (by omega : d ≤ 7), codeDot_comm w v] at h
  cases a <;> cases b <;> cases hv : codeDot v w <;>
    cases he : codeDot (liftMask _ v) (liftMask _ w) <;>
    simp_all [CharTwo.add_self_eq_zero]

theorem codeWordWeight_lift {d : ℕ} (hd : d + 1 ≤ 7)
    (outside inside : List (BitVec d)) (b : Bool) (x : BitVec d) :
    codeWordWeight (liftColumns outside inside) (liftMask b x) =
      codeWordWeight outside x +
        (if b then inside.length + 1 - codeWordWeight inside x else codeWordWeight inside x) := by
  have hz : codeDot x (0 : BitVec d) = false := by simp [codeDot, paritySeven]
  have hc : (inside.filter (fun y => !codeDot x y)).length =
      inside.length - (inside.filter (codeDot x ·)).length := by
    have hl := List.length_eq_countP_add_countP (codeDot x ·) (l := inside)
    have hb (y) : decide (¬ codeDot x y = true) = !codeDot x y := by
      cases codeDot x y <;> rfl
    simp only [List.countP_eq_length_filter, hb] at hl
    omega
  unfold liftColumns codeWordWeight
  rw [← liftMask_one (d := d)]
  cases b <;>
    simp only [codeDot_liftMask hd, Bool.false_and, Bool.true_and, Bool.xor_false, Bool.xor_true,
      hz, Bool.not_false, List.filter_cons, List.filter_append, List.filter_map,
      Function.comp_def, List.length_append, List.length_cons, List.length_map,
      Bool.false_eq_true, ite_false, ite_true, hc]
  all_goals have hl := List.length_filter_le (p := (codeDot x ·)) (l := inside); omega

theorem ColumnPresentation.minWeight_masks {ι : Type*} [Fintype ι] {d k : ℕ}
    {C : Submodule F₂ (ι → F₂)} {xs : List (BitVec d)}
    (hx : ColumnPresentation C xs) (hd : d ≤ 7) (hm : MinWeight C k)
    {x : BitVec d} (hn : x ≠ 0) : k ≤ codeWordWeight xs x := by
  obtain ⟨order, msg, h⟩ := hx
  rw [codeWordWeight_spec hd C xs order msg h]
  refine hm _ (msg _).property ?_
  intro he
  apply hn
  apply rowVector_injective
  rw [show rowVector (0 : BitVec d) = 0 from rowVector_zero]
  apply msg.injective
  rw [map_zero]
  exact Subtype.ext he

theorem codeWordWeight_zero {d : ℕ} (xs : List (BitVec d)) : codeWordWeight xs 0 = 0 := by
  have he (y : BitVec d) : codeDot (0#d) y = false := by simp [codeDot, paritySeven]
  simp [codeWordWeight, he]

theorem ColumnPresentation.lift_minWeight {ι : Type*} [Fintype ι] {d k : ℕ}
    {C : Submodule F₂ (ι → F₂)} {outside inside : List (BitVec d)}
    (hp : ColumnPresentation C (liftColumns outside inside)) (hd : d + 1 ≤ 7)
    (hinside : inside.length + 1 = k) (hm : MinWeight C k)
    (x : BitVec d) (hx : x ≠ 0) :
    k - codeWordWeight outside x ≤ codeWordWeight inside x ∧
      codeWordWeight inside x ≤ codeWordWeight outside x := by
  have hn (b : Bool) : liftMask b x ≠ 0 := by
    rw [← liftMask_zero (d := d)]
    exact fun h => hx (liftMask_injective h).2
  have ha := hp.minWeight_masks hd hm (hn false)
  have hb := hp.minWeight_masks hd hm (hn true)
  rw [codeWordWeight_lift hd] at ha hb
  have hv : codeWordWeight inside x ≤ inside.length := List.length_filter_le _ _
  change k ≤ codeWordWeight outside x + codeWordWeight inside x at ha
  change k ≤ codeWordWeight outside x + (inside.length + 1 - codeWordWeight inside x) at hb
  omega

private theorem codeWordWeight_three (a b c x : BitVec 5) :
    codeWordWeight [a,b,c] x =
      labelCount (codeDot x a) (codeDot x b) + (if codeDot x c then 1 else 0) := by
  cases ha : codeDot x a <;> cases hb : codeDot x b <;> cases hc : codeDot x c <;>
    simp [codeWordWeight, labelCount, ha, hb, hc]

/-- Every minimum-weight-four presentation extending a length-nine
systematic generator satisfies the checked normalization inequalities. -/
theorem normalizedResidual13_labels {ι : Type*} [Fintype ι] {C : Submodule F₂ (ι → F₂)}
    (tail : Fin 5 → BitVec 4) (a b c : BitVec 5) (hbc : b.toNat ≤ c.toNat)
    (hp : ColumnPresentation C (normalizeResidual13 tail a b c)) (hm : MinWeight C 4) :
    c ∈ remainingResidualLabels (residualNineWeights tail) a b := by
  apply (remainingResidualLabels_iff _ _ _ _).mpr
  refine ⟨hbc, ?_⟩
  intro w hw hn _
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hw
  have h := ColumnPresentation.lift_minWeight
    (show ColumnPresentation C (liftColumns (systematicGenerator tail) [a,b,c]) from hp)
    (by decide) (by rfl) hm x hn
  simpa only [codeWordWeight_three] using h

theorem mem_tightLiftWords_iff (tail : Fin 5 → BitVec 4) (a b c : BitVec 5) (w : BitVec 6) :
    w ∈ tightLiftWords (residualNineWeights tail) a b c ↔
      codeWordWeight (normalizeResidual13 tail a b c) w = 4 := by
  obtain ⟨b₀,x,rfl⟩ := exists_liftMask w
  unfold normalizeResidual13
  rw [codeWordWeight_lift (by decide), codeWordWeight_three]
  unfold tightLiftWords residualNineWeights
  simp only [List.flatMap_map, List.mem_flatMap, List.mem_append]
  have hcheck (t : Bool) (x y : BitVec 5) (n : Nat) :
      liftMask b₀ x ∈ (if n == 4 then [liftMask t y] else []) ↔ n = 4 ∧ b₀ = t ∧ x = y := by
    by_cases h : n = 4
    · simp only [h, beq_self_eq_true, ite_true, List.mem_singleton, true_and]
      exact ⟨liftMask_injective, by rintro ⟨rfl,rfl⟩; rfl⟩
    · simp [h]
  simp only [hcheck]
  constructor
  · rintro ⟨y, _, ⟨hw, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩⟩ <;> exact hw
  · intro h
    refine ⟨x, mem_maskWords x, ?_⟩
    cases b₀
    · exact Or.inl ⟨h, rfl, rfl⟩
    · exact Or.inr ⟨h, rfl, rfl⟩

end Lemmata.GF128Rank

end

/-! CutWitness -/

@[expose] public section

namespace Lemmata.GF128Rank

open Finset LinearMap Module Submodule

set_option maxHeartbeats 0

theorem axisMap_injective (a b : Fin 20 → GF128 →ₗ[F₂] F₂) (c : Fin 20 → GF128)
    (hmul : ∀ x y, x * y = ∑ i, (a i x * b i y) • c i) : Function.Injective (axisMap a) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  by_contra hn
  have hl := seven_le_active a b c hn (hmul x)
  rw [← axisMap_weight, LinearMap.mem_ker.mp hx, wordWeight_zero] at hl
  omega

theorem cutWords_independent {x y z : BitVec 7} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
    (hz : inSpanTwo x y z = false) :
    LinearIndependent F₂ (![rowVector x, rowVector y, rowVector z] : Fin 3 → Fin 7 → F₂) := by
  let v : Fin 2 → Fin 7 → F₂ := ![rowVector x, rowVector y]
  have hv : LinearIndependent F₂ v := by
    rw [linearIndependent_fin2]
    change rowVector y ≠ 0 ∧ ∀ t : F₂, t • rowVector y ≠ rowVector x
    refine ⟨fun h => hy (rowVector_injective (h.trans rowVector_zero.symm)), ?_⟩
    intro t h
    rcases eq_zero_or_one t with rfl | rfl
    · rw [zero_smul] at h
      exact hx (rowVector_injective (h.symm.trans rowVector_zero.symm))
    · rw [one_smul] at h
      exact hxy (rowVector_injective h.symm)
  have hr : Set.range v = {rowVector x, rowVector y} := by
    ext w
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [v]
    · rintro (rfl | h)
      · exact ⟨0, rfl⟩
      · obtain rfl : w = rowVector y := h
        exact ⟨1, rfl⟩
  let u : Fin 3 → Fin 7 → F₂ := ![rowVector x, rowVector y, rowVector z]
  have he : Fin.snoc v (rowVector z) = u := by funext i; fin_cases i <;> rfl
  change LinearIndependent F₂ u
  rw [← he]
  apply hv.finSnoc
  rw [hr, ← inSpanTwo_iff_span]
  simp [hz]

private theorem packThree_val (a b c : Bool) :
    (packCoordinates (![if a then 1 else 0, if b then 1 else 0, if c then 1 else 0] :
      Fin 3 → F₂)).toNat =
      labelCount a false + 2 * labelCount b false + 4 * labelCount c false := by
  cases a <;> cases b <;> cases c <;> decide +kernel

/-- Convert the packed profile of three messages into the actual
multiplicities of the restricted first forms. -/
theorem packedCutCounts_spec (a b : Fin 20 → GF128 →ₗ[F₂] F₂) (c : Fin 20 → GF128)
    (hmul : ∀ x y, x * y = ∑ i, (a i x * b i y) • c i)
    (cols : List (BitVec 7)) (h : ColumnPresentation (axisCode a) cols)
    (cut : CutWitness) (hind : LinearIndependent F₂
      (![rowVector cut.x, rowVector cut.y, rowVector cut.z] : Fin 3 → Fin 7 → F₂)) :
    ∃ e : MessageThree →ₗ[F₂] GF128, Function.Injective e ∧
      axisProfileThree (fun i => (a i).comp e) = packedCutCounts cols cut.x cut.y cut.z := by
  obtain ⟨order, msg, hv⟩ := h
  let e₀ : GF128 ≃ₗ[F₂] axisCode a := LinearEquiv.ofInjective (axisMap a)
    (axisMap_injective a b c hmul)
  let liftMsg := msg.trans e₀.symm
  let v : Fin 3 → Fin 7 → F₂ := ![rowVector cut.x, rowVector cut.y, rowVector cut.z]
  let f := (Pi.basisFun F₂ (Fin 3)).constr F₂ v
  let e := liftMsg.toLinearMap.comp f
  refine ⟨e, liftMsg.injective.comp ((Pi.basisFun F₂ (Fin 3)).injective_constr_of_linearIndependent hind), ?_⟩
  have eval (i : Fin 3) (j : Fin cols.length) :
      a (order j) (e (Pi.single i (1 : F₂))) = columnForm (cols.get j) (v i) := by
    change (axisMap a (liftMsg (f (Pi.single i (1 : F₂))))) (order j) = _
    have hf : f (Pi.single i (1 : F₂)) = v i := by
      simpa only [Pi.basisFun_apply] using (Pi.basisFun F₂ (Fin 3)).constr_basis F₂ v i
    rw [hf]
    change (e₀ (e₀.symm (msg (v i)))).val (order j) = _
    rw [LinearEquiv.apply_symm_apply, hv]
  let mask (j : Fin 20) := formMaskThree ((a j).comp e)
  have hmask (j : Fin cols.length) :
      (mask (order j)).toNat = cutColumnMask cut.x cut.y cut.z (cols.get j) := by
    change (packCoordinates (fun i => a (order j) (e (Pi.single i (1 : F₂))))).toNat = _
    have hvalues : (fun i => a (order j) (e (Pi.single i (1 : F₂)))) =
        ![columnForm (cols.get j) (rowVector cut.x), columnForm (cols.get j) (rowVector cut.y),
          columnForm (cols.get j) (rowVector cut.z)] := by
      funext i
      fin_cases i
      · exact eval 0 j
      · exact eval 1 j
      · exact eval 2 j
    rw [hvalues]
    rw [← codeDot_spec (by decide : 7 ≤ 7), ← codeDot_spec (by decide : 7 ≤ 7),
      ← codeDot_spec (by decide : 7 ≤ 7)]
    simpa only [cutColumnMask, codeDot_comm (cols.get j)] using packThree_val
      (codeDot (cols.get j) cut.x) (codeDot (cols.get j) cut.y) (codeDot (cols.get j) cut.z)
  let vals := cols.map (cutColumnMask cut.x cut.y cut.z)
  have hcount (i : Fin 7) :
      (maskGroup (fun j => (a j).comp e) (BitVec.ofNat 3 (i.val + 1))).card = vals.count (i.val + 1) := by
    classical
    have hm : (BitVec.ofNat 3 (i.val + 1)).toNat = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [List.count_eq_length_filter, show vals = cols.map (cutColumnMask cut.x cut.y cut.z) from rfl,
      List.filter_map, List.length_map, length_filter_get]
    symm
    apply Finset.card_bij (fun j _ => order j)
    · intro j hj
      apply mem_filter.mpr
      refine ⟨mem_univ _, BitVec.eq_of_toNat_eq ?_⟩
      rw [hm, hmask]
      exact beq_iff_eq.mp (mem_filter.mp hj).2
    · exact fun j _ k _ hj => order.injective hj
    · intro j hj
      obtain ⟨k, rfl⟩ := order.surjective j
      have h := congrArg BitVec.toNat (mem_filter.mp hj).2
      rw [hmask, hm] at h
      exact ⟨k, mem_filter.mpr ⟨mem_univ _, beq_iff_eq.mpr h⟩, rfl⟩
  have hp (i : Fin 7) : (axisProfileThree (fun j => (a j).comp e))[i.val]?.getD 0 =
      vals.count (i.val + 1) := by
    let m := BitVec.ofNat 3 (i.val + 1)
    have hm : m.toNat = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hn : m ≠ 0 := by intro h; rw [h] at hm; change 0 = i.val + 1 at hm; omega
    have h := card_maskGroup (fun j => (a j).comp e) hn
    rw [hm, Nat.add_sub_cancel] at h
    exact h.symm.trans (hcount i)
  have hv' : (List.ofFn fun i : Fin 7 => vals.count (i.val + 1)) =
      packedCutCounts cols cut.x cut.y cut.z := rfl
  rw [← hv']
  apply List.ext_getElem
  · simp [axisProfileThree_length]
  · intro j hj hk
    have hi : j < 7 := by simpa [axisProfileThree_length] using hj
    have hh := hp ⟨j, hi⟩
    rw [List.getElem?_eq_getElem hj, Option.getD_some] at hh
    simpa only [List.getElem_ofFn] using hh

theorem sortSmallCounts_perm (xs : List ℕ) (h : ∀ x ∈ xs, x < 32) :
    (sortSmallCounts xs).Perm xs := by
  have he : (xs.map (BitVec.ofNat 5)).map BitVec.toNat = xs := by
    rw [List.map_map]
    calc
      _ = xs.map id := List.map_congr_left (fun x hx => Nat.mod_eq_of_lt (h x hx))
      _ = xs := List.map_id _
  unfold sortSmallCounts
  simpa only [he] using (sortMasks_perm (xs.map (BitVec.ofNat 5))).map BitVec.toNat

private theorem entry_le_sum (xs : List ℕ) {x : ℕ} (h : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl | hh
    · simp
    · have h := ih hh; simp only [List.sum_cons]; omega

/-- Acceptance proves the two-type cut disjunction for the original
bilinear decomposition and its actual first forms. -/
theorem checkCutWitness_sound (a b : Fin 20 → GF128 →ₗ[F₂] F₂) (c : Fin 20 → GF128)
    (hmul : ∀ x y, x * y = ∑ i, (a i x * b i y) • c i)
    (cols : List (BitVec 7)) (hp : ColumnPresentation (axisCode a) cols)
    (cut : CutWitness) (h : checkCutWitness cols cut = true) : HasTwoTypeCut a := by
  simp only [checkCutWitness, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
    Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hx, hy⟩, hxy⟩, hz⟩, hc⟩ := h
  obtain ⟨e, he, hprof⟩ := packedCutCounts_spec a b c hmul cols hp cut
    (cutWords_independent hx hy hxy hz)
  have hs : (packedCutCounts cols cut.x cut.y cut.z).sum = (restrictionSupport a e).card := by
    rw [← hprof]
    exact axisProfileThree_sum _
  refine ⟨e, he, ?_⟩
  rcases hc with hle | ⟨hn, h3 | h5⟩
  · exact Or.inl (le_antisymm (hs ▸ hle) (thirteen_le_restrictionSupport a b c hmul e he))
  · refine Or.inr ⟨hs ▸ hn, Or.inl ?_⟩
    rw [hprof]
    have hsort := sortSmallCounts_perm (packedCutCounts cols cut.x cut.y cut.z)
      (fun x hx => by have h := entry_le_sum _ hx; omega)
    rw [h3] at hsort
    exact hsort.symm
  · exact Or.inr ⟨hs ▸ hn, Or.inr (hprof.trans h5)⟩

end Lemmata.GF128Rank

end

/-! AnchoredLiftCuts -/

@[expose] public section

namespace Lemmata.GF128Rank

open Finset LinearMap

set_option maxHeartbeats 0

theorem codeDot_xor {d : ℕ} (hd : d ≤ 7) (x y a : BitVec d) :
    codeDot (x ^^^ y) a = (codeDot x a ^^ codeDot y a) := by
  have h := codeDot_spec hd a (x ^^^ y)
  rw [rowVector_xor, map_add, ← codeDot_spec hd, ← codeDot_spec hd,
    codeDot_comm a (x ^^^ y), codeDot_comm a x, codeDot_comm a y] at h
  cases hx : codeDot x a <;> cases hy : codeDot y a <;>
    cases hz : codeDot (x ^^^ y) a <;> simp_all [CharTwo.add_self_eq_zero]

theorem liftMask_xor {d : ℕ} (p q : Bool) (x y : BitVec d) :
    liftMask p x ^^^ liftMask q y = liftMask (p ^^ q) (x ^^^ y) := by
  apply rowVector_injective
  rw [rowVector_xor]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Pi.add_apply, liftMask_head, liftMask_head, liftMask_head]
    cases p <;> cases q <;> simp [CharTwo.add_self_eq_zero]
  · rw [Pi.add_apply, liftMask_tail, liftMask_tail, liftMask_tail, rowVector_xor]
    rfl

def residualPairMask {d : ℕ} (x y a : BitVec d) : Nat :=
  labelCount (codeDot x a) false + 2 * labelCount (codeDot y a) false

theorem residualPairMask_lt {d : ℕ} (x y a : BitVec d) : residualPairMask x y a < 4 := by
  unfold residualPairMask labelCount
  cases codeDot x a <;> cases codeDot y a <;> decide

/-- In the four cells of the residual line, the three nonzero weights
count the corresponding pairs of cells. -/
theorem codeWordWeight_pairCounts {d : ℕ} (hd : d ≤ 7) (cols : List (BitVec d)) (x y : BitVec d) :
    let m := cols.map (residualPairMask x y)
    codeWordWeight cols x = m.count 1 + m.count 3 ∧
      codeWordWeight cols y = m.count 2 + m.count 3 ∧
        codeWordWeight cols (x ^^^ y) = m.count 1 + m.count 2 := by
  induction cols with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons a xs ih =>
    have h (z : BitVec d) : codeWordWeight (a :: xs) z =
        codeWordWeight xs z + (if codeDot z a then 1 else 0) := by
      unfold codeWordWeight
      rw [List.filter_cons]
      cases codeDot z a <;> simp
    rw [h, h, h, codeDot_xor hd]
    obtain ⟨h₁, h₂, h₃⟩ := ih
    rw [h₁, h₂, h₃]
    simp only [List.map_cons, residualPairMask, labelCount, Bool.false_eq_true, ite_false, Nat.add_zero]
    cases hx : codeDot x a <;> cases hy : codeDot y a <;>
      simp <;> omega

theorem codeWordWeight_sum_pairCounts {d : ℕ} (hd : d ≤ 7)
    (cols : List (BitVec d)) (x y : BitVec d) :
    let m := cols.map (residualPairMask x y)
    codeWordWeight cols x + codeWordWeight cols y + codeWordWeight cols (x ^^^ y) =
      2 * (m.count 1 + m.count 2 + m.count 3) := by
  obtain ⟨h₁, h₂, h₃⟩ := codeWordWeight_pairCounts hd cols x y
  rw [h₁, h₂, h₃]
  omega

private theorem count_affine (l : List Nat) (k c : Nat) :
    (l.map (fun x => c + 2 * x)).count (c + 2 * k) = l.count k := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have h : (c + 2 * x == c + 2 * k) = (x == k) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      omega
    simp only [List.map_cons, List.count_cons, h, ih]

private theorem count_other_parity (l : List Nat) (k c d : Nat) (hcd : c % 2 ≠ d % 2) :
    (l.map (fun x => c + 2 * x)).count (d + 2 * k) = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have h : (c + 2 * x == d + 2 * k) = false := by
      apply beq_eq_false_iff_ne.mpr
      omega
    simp only [List.map_cons, List.count_cons, h, Bool.false_eq_true, ite_false, ih, Nat.add_zero]

private theorem anchoredMask_lift (b : Bool) (x y a : BitVec 6) :
    cutColumnMask 1 (liftMask false x) (liftMask false y) (liftMask b a) =
      (if b then 1 else 0) + 2 * residualPairMask x y a := by
  have hz : codeDot (0 : BitVec 6) a = false := by simp [codeDot, paritySeven]
  rw [← liftMask_one (d := 6), cutColumnMask, codeDot_liftMask (by decide),
    codeDot_liftMask (by decide), codeDot_liftMask (by decide)]
  simp only [residualPairMask, labelCount, Bool.true_and, Bool.false_and, Bool.xor_false,
    hz, Bool.false_xor, Bool.false_eq_true, ite_false, Nat.add_zero]
  omega

/-- The profile of the anchor and two lifted residual messages interleaves
the inside and outside counts. -/
theorem packedCutCounts_anchored (outside inside : List (BitVec 6)) (x y : BitVec 6) :
    let u := (0 :: inside).map (residualPairMask x y)
    let v := outside.map (residualPairMask x y)
    packedCutCounts (liftColumns outside inside) 1 (liftMask false x) (liftMask false y) =
      [u.count 0, v.count 1, u.count 1, v.count 2, u.count 2, v.count 3, u.count 3] := by
  let u := (0 :: inside).map (residualPairMask x y)
  let v := outside.map (residualPairMask x y)
  let mask := cutColumnMask 1 (liftMask false x) (liftMask false y)
  have hCols : liftColumns outside inside =
      (0 :: inside).map (liftMask true) ++ outside.map (liftMask false) := by
    simp only [liftColumns, List.map_cons, List.cons_append, List.cons.injEq, and_true]
    exact liftMask_one.symm
  have hm : (liftColumns outside inside).map mask =
      u.map (fun z => 1 + 2 * z) ++ v.map (fun z => 0 + 2 * z) := by
    rw [hCols]
    simp only [List.map_append, List.map_map, Function.comp_def, mask, anchoredMask_lift, ite_true,
      Bool.false_eq_true, ite_false, u, v]
  have hpos (k : Nat) : ((liftColumns outside inside).map mask).count (1 + 2 * k) = u.count k := by
    rw [hm, List.count_append, count_affine, count_other_parity _ _ _ _ (by decide), Nat.add_zero]
  have hneg (k : Nat) : ((liftColumns outside inside).map mask).count (0 + 2 * k) = v.count k := by
    rw [hm, List.count_append, count_other_parity _ _ _ _ (by decide), count_affine, Nat.zero_add]
  let m := (liftColumns outside inside).map mask
  change [m.count 1, m.count 2, m.count 3, m.count 4, m.count 5, m.count 6, m.count 7] =
    [u.count 0, v.count 1, u.count 1, v.count 2, u.count 2, v.count 3, u.count 3]
  rw [show m.count 1 = u.count 0 from hpos 0, show m.count 2 = v.count 1 from hneg 1,
    show m.count 3 = u.count 1 from hpos 1, show m.count 4 = v.count 2 from hneg 2,
    show m.count 5 = u.count 2 from hpos 2, show m.count 6 = v.count 3 from hneg 3,
    show m.count 7 = u.count 3 from hpos 3]

theorem anchoredCut_independent (x y : BitVec 6) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    LinearIndependent F₂
      (![rowVector (1 : BitVec 7), rowVector (liftMask false x), rowVector (liftMask false y)] :
        Fin 3 → Fin 7 → F₂) := by
  have hz {b : Bool} (w : BitVec 6) (he : liftMask false y = liftMask b w) : y = w :=
    (liftMask_injective he).2
  apply cutWords_independent (by decide) (fun he => hx (liftMask_injective (he.trans liftMask_zero.symm)).2)
    (fun he => Bool.noConfusion (liftMask_injective (liftMask_one.trans he)).1)
  apply Bool.eq_false_iff.mpr
  intro h
  rcases (inSpanTwo_iff_values _ _ _).mp h with h | h | h | h
  · exact hy (hz _ (h.trans liftMask_zero.symm))
  · exact hy (hz _ (h.trans liftMask_one.symm))
  · exact hxy (hz _ h).symm
  · have hx₀ : (0 : BitVec 6) ^^^ x = x := BitVec.zero_xor
    rw [← liftMask_one (d := 6), liftMask_xor, hx₀] at h
    exact hxy (hz _ h).symm

theorem packedCutCounts_anchored_support (outside inside : List (BitVec 6)) (x y : BitVec 6)
    (h : inside.length = 6) :
    (packedCutCounts (liftColumns outside inside) 1 (liftMask false x) (liftMask false y)).sum =
      7 + (codeWordWeight outside x + codeWordWeight outside y + codeWordWeight outside (x ^^^ y)) / 2 := by
  let u := (0 :: inside).map (residualPairMask x y)
  let v := outside.map (residualPairMask x y)
  have hU : u.count 0 + u.count 1 + u.count 2 + u.count 3 = 7 := by
    have hRange : ∀ a ∈ u, a < 4 := by
      intro a ha
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp ha
      exact residualPairMask_lt _ _ _
    have hlen : u.length = 7 := by simp [u, h]
    clear_value u
    rw [← hlen]
    clear hlen
    induction u with
    | nil => rfl
    | cons a u ih =>
      have ha := hRange a List.mem_cons_self
      have hu := ih (fun z hz => hRange z (List.mem_cons_of_mem _ hz))
      have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
      rcases ha' with rfl | rfl | rfl | rfl <;> simp <;> omega
  have hv := codeWordWeight_sum_pairCounts (by decide) outside x y
  change _ = 2 * (v.count 1 + v.count 2 + v.count 3) at hv
  rw [packedCutCounts_anchored]
  change u.count 0 + (v.count 1 + (u.count 1 + (v.count 2 + (u.count 2 + (v.count 3 + (u.count 3 + 0)))))) =
    7 + (codeWordWeight outside x + codeWordWeight outside y + codeWordWeight outside (x ^^^ y)) / 2
  omega

end Lemmata.GF128Rank

end

/-! AnchorPatterns -/

@[expose] public section

namespace Lemmata.GF128Rank

/-- Interleave the three outside cells and four inside cells in mask order. -/
def liftedProfile (out inside : List Nat) : List Nat :=
  [inside[0]?.getD 0, out[0]?.getD 0, inside[1]?.getD 0, out[1]?.getD 0,
    inside[2]?.getD 0, out[2]?.getD 0, inside[3]?.getD 0]

def outsideLineWeights (out : List Nat) : List Nat :=
  let a := out[0]?.getD 0
  let b := out[1]?.getD 0
  let c := out[2]?.getD 0
  [a + c, b + c, a + b]

def outsideLineTwoTight (out : List Nat) : Bool := (outsideLineWeights out).count 4 == 2

/-- Check the allowed inside pattern at a line from its four bucket counts. -/
def checkAnchorCounts (twoTight : Bool) (counts : List Nat) : Bool :=
  let s := sortSmallCounts counts
  if twoTight then s == [0, 1, 3, 3] || s == [1, 1, 2, 3]
  else s == [0, 2, 2, 3] || s == [1, 2, 2, 2]

def checkAnchorProfilePair (out inside : List Nat) : Bool :=
  let m := liftedProfile out inside
  !(outsideLineWeights out).all (4 ≤ ·) || !minWeightSeven m ||
    sortCounts m == type3Profile || m == groupedPattern5 ||
    checkAnchorCounts (outsideLineTwoTight out) inside

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem all_anchor_profiles_checked :
    (compositions 7 3 7).all (fun out => (compositions 7 4 7).all (checkAnchorProfilePair out)) =
      true := by decide +kernel

private theorem entry_le_total (xs : List Nat) (x : Nat) (h : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl | hx
    · simp
    · have h := ih hx; simp only [List.sum_cons]; omega

theorem anchoredProfile_type_or_allowed (out inside : List Nat)
    (ho : out.length = 3) (hi : inside.length = 4) (hto : out.sum = 7) (hti : inside.sum = 7)
    (hw : ∀ w ∈ outsideLineWeights out, 4 ≤ w)
    (hm : minWeightSeven (liftedProfile out inside) = true) :
    (liftedProfile out inside).Perm type3Profile ∨ liftedProfile out inside = groupedPattern5 ∨
      checkAnchorCounts (outsideLineTwoTight out) inside = true := by
  have ho' : out ∈ compositions 7 3 7 := (mem_compositions).mpr
    ⟨ho, hto, fun t ht => hto ▸ entry_le_total _ _ ht⟩
  have hi' : inside ∈ compositions 7 4 7 := (mem_compositions).mpr
    ⟨hi, hti, fun t ht => hti ▸ entry_le_total _ _ ht⟩
  have hx := List.all_eq_true.mp (List.all_eq_true.mp all_anchor_profiles_checked _ ho') _ hi'
  have hw' : (outsideLineWeights out).all (4 ≤ ·) = true :=
    List.all_eq_true.mpr (fun x hx => decide_eq_true (hw x hx))
  simp only [checkAnchorProfilePair, hw', hm, Bool.not_true, Bool.false_or, Bool.or_eq_true,
    beq_iff_eq] at hx
  rcases hx with (h3 | h5) | h
  · exact Or.inl (h3 ▸ (sortCounts_perm (liftedProfile out inside)).symm)
  · exact Or.inr (Or.inl h5)
  · exact Or.inr (Or.inr h)

theorem maskWords_weight_lookup {d : Nat} (xs : List (BitVec d)) (w : BitVec d) :
    ((maskWords d).map (codeWordWeight xs))[w.toNat]?.getD 0 = codeWordWeight xs w := by
  have hl : w.toNat < ((maskWords d).map (codeWordWeight xs)).length := by
    simpa [maskWords] using w.isLt
  rw [List.getElem?_eq_getElem hl, Option.getD_some]
  simp only [List.getElem_map, maskWords, List.getElem_range, BitVec.ofNat_toNat]
  rw [BitVec.setWidth_eq]

theorem mem_residualLines_iff (cols : List (BitVec 6)) (line : ResidualLine) :
    line ∈ residualLines cols ↔
      line.x ≠ 0 ∧ line.x.toNat < line.y.toNat ∧ line.y.toNat ≤ (line.x ^^^ line.y).toNat ∧
      (codeWordWeight cols line.x + codeWordWeight cols line.y + codeWordWeight cols (line.x ^^^ line.y) = 14) ∧
      line.hasTwoTight =
        ([codeWordWeight cols line.x, codeWordWeight cols line.y,
          codeWordWeight cols (line.x ^^^ line.y)].count 4 == 2) := by
  unfold residualLines
  simp only [List.mem_flatMap, List.mem_filterMap, maskWords_weight_lookup]
  have hb (a b c : Nat) : labelCount (a == 4) (b == 4) + (if c == 4 then 1 else 0) =
      ([a,b,c] : List Nat).count 4 := by
    rw [List.count_cons, List.count_cons, List.count_cons]
    simp only [labelCount, List.count_nil, Nat.zero_add]
    omega
  simp only [hb]
  constructor
  · rintro ⟨x, _, y, _, h⟩
    split at h
    · contradiction
    · rename_i hxy
      split at h
      · rename_i hweight
        injection h with h
        subst line
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not,
          decide_eq_true_eq, not_or, Nat.not_lt] at hxy hweight
        exact ⟨hxy.1.1, Nat.lt_of_not_ge hxy.1.2, hxy.2, hweight, rfl⟩
      · contradiction
  · rintro ⟨hx, hxy, hy, hw, hf⟩
    refine ⟨line.x, mem_maskWords _, line.y, mem_maskWords _, ?_⟩
    have hx' : (line.x == (0 : BitVec 6)) = false := beq_eq_false_iff_ne.mpr hx
    simp only [hx', hxy, Nat.not_lt.mpr hy, decide_true, decide_false, Bool.not_true,
      Bool.false_or, Bool.false_eq_true, ite_false, hw, beq_self_eq_true, ite_true, Option.some.injEq]
    rcases line with ⟨x, y, flag⟩
    dsimp only at hf ⊢
    exact congrArg (ResidualLine.mk x y) hf.symm

end Lemmata.GF128Rank

end

/-! ParityOrbit -/

@[expose] public section

namespace Lemmata.GF128Rank

/-- The expected cases in an accepted shard each have a verified linear
change of parity-check coordinates. -/
theorem checkParityOrbitShard_covers (reps : List (List Nat)) (a b : Nat)
    (rows : List ParityOrbitRow) (h : checkParityOrbitShard reps a b rows = true)
    (tail : List Nat) (ht : tail ∈ sortedMask 3 16 b) :
    ∃ dst ∈ reps, ∃ T : (Fin 4 → F₂) ≃ₗ[F₂] (Fin 4 → F₂),
      (((parityColumns ((a :: b :: tail).map (BitVec.ofNat 4))).map rowVector).map T).Perm
        ((parityColumns (dst.map (BitVec.ofNat 4))).map rowVector) := by
  simp only [checkParityOrbitShard, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  have hm : a :: b :: tail ∈ rows.map ParityOrbitRow.tail := by
    rw [h.1]
    exact List.mem_map.mpr ⟨tail, ht, rfl⟩
  obtain ⟨row, hrow, htail⟩ := List.mem_map.mp hm
  have hh := h.2 row hrow
  unfold checkParityOrbitRow at hh
  split at hh
  · contradiction
  · rename_i dst he
    obtain ⟨T, hT⟩ := checkColumnEquivalence_sound _ _ _ _ hh
    exact ⟨dst, List.mem_of_getElem? he, T, htail ▸ hT⟩

/-- Coverage of all shards suffices for arbitrary nonzero systematic tails. -/
theorem parityOrbit_covers (reps : List (List Nat))
    (h : ∀ a b, 1 ≤ a → a ≤ b → b < 16 → ∃ rows, checkParityOrbitShard reps a b rows = true)
    (tail : List (BitVec 4)) (hlen : tail.length = 5) (hn : ∀ x ∈ tail, x ≠ 0) :
    ∃ dst ∈ reps, ∃ T : (Fin 4 → F₂) ≃ₗ[F₂] (Fin 4 → F₂),
      (((parityColumns tail).map rowVector).map T).Perm
        ((parityColumns (dst.map (BitVec.ofNat 4))).map rowVector) := by
  let xs := (sortMasks tail).map BitVec.toNat
  have hx : xs ∈ sortedMask 5 16 1 := by
    apply mem_sortedMask.mpr
    refine ⟨by simpa [xs, (sortMasks_perm tail).length_eq] using hlen, ?_, ?_⟩
    · exact (sortMasks_sorted tail).imp_of_mem (by intro a b _ _ hle; exact hle) |>.map _
        (fun _ _ hle => hle)
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      have hw0 := hn w ((sortMasks_perm tail).mem_iff.mp hw)
      have hp : w.toNat ≠ 0 := fun h' => hw0 (BitVec.eq_of_toNat_eq h')
      exact ⟨by omega, w.isLt⟩
  have hex (l : List ℕ) (hl : l.length = 5) : ∃ a b rest, l = a :: b :: rest := by
    rcases l with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hl
    · simp at hl
    · exact ⟨a, b, rest, rfl⟩
  obtain ⟨a, b, rest, hs⟩ := hex xs (mem_sortedMask.mp hx).1
  have hx' := mem_sortedMask.mp (hs ▸ hx)
  have h₁ := (hx'.2.2 a (by simp)).1
  have hb := (hx'.2.2 b (by simp)).2
  have hab := (List.pairwise_cons.mp hx'.2.1).1 b (by simp)
  have hr : rest ∈ sortedMask 3 16 b := by
    apply mem_sortedMask.mpr
    refine ⟨by simpa using hx'.1, (List.pairwise_cons.mp (List.pairwise_cons.mp hx'.2.1).2).2, ?_⟩
    intro u hu
    exact ⟨(List.pairwise_cons.mp (List.pairwise_cons.mp hx'.2.1).2).1 u hu,
      (hx'.2.2 u (by simp [hu])).2⟩
  obtain ⟨rows, hrows⟩ := h a b h₁ hab hb
  obtain ⟨dst, hd, T, hT⟩ := checkParityOrbitShard_covers reps a b rows hrows rest hr
  have hsort : sortMasks tail = (a :: b :: rest).map (BitVec.ofNat 4) := by
    rw [← hs]
    simp [xs, List.map_map, Function.comp_def, BitVec.ofNat_toNat]
  rw [← hsort] at hT
  refine ⟨dst, hd, T, ?_⟩
  exact ((((sortMasks_perm tail).symm.append_left [1, 2, 4, 8]).map rowVector).map T).trans hT

end Lemmata.GF128Rank

end

/-! ParityOrbitBridge -/

@[expose] public section

namespace Lemmata.GF128Rank

open LinearMap Module Submodule

/-- Present the parity-check columns with an arbitrary order on positions. -/
def ParityPresentation {ι : Type*} [DecidableEq ι] (C : Submodule F₂ (ι → F₂))
    (columns : List (BitVec 4)) : Prop :=
  ∃ (H : (ι → F₂) →ₗ[F₂] (Fin 4 → F₂)) (order : Fin columns.length ≃ ι),
    ker H = C ∧ ∀ j, H (Pi.single (order j) (1 : F₂)) = rowVector (columns.get j)

/-- Permuting columns and changing the parity-check basis preserves the
underlying code. Repeated columns keep their full position multiplicity. -/
theorem ParityPresentation.transport {ι : Type*} [DecidableEq ι] {C : Submodule F₂ (ι → F₂)}
    {xs ys : List (BitVec 4)} (h : ParityPresentation C xs) (T : (Fin 4 → F₂) ≃ₗ[F₂] (Fin 4 → F₂))
    (hp : ((xs.map rowVector).map T).Perm (ys.map rowVector)) : ParityPresentation C ys := by
  obtain ⟨H, order, hker, hcols⟩ := h
  obtain ⟨p, hp⟩ := listPerm_reindex hp
  let e₁ := finCongr (show ((xs.map rowVector).map T).length = xs.length by simp)
  let e₂ := finCongr (show ys.length = (ys.map rowVector).length by simp)
  let q := e₂.trans (p.symm.trans (e₁.trans order))
  refine ⟨T.toLinearMap.comp H, q, ?_, ?_⟩
  · ext v
    simp only [mem_ker, comp_apply, LinearEquiv.coe_coe, ← hker]
    exact ⟨fun h => T.injective (h.trans T.map_zero.symm), fun h => h.symm ▸ T.map_zero⟩
  · intro j
    have hh := hp (p.symm (e₂ j))
    rw [Equiv.apply_symm_apply] at hh
    change T (H (Pi.single (order (e₁ (p.symm (e₂ j)))) (1 : F₂))) = _
    rw [hcols]
    simpa only [List.get_eq_getElem, List.getElem_map, e₁, e₂, finCongr_apply, Fin.val_cast] using hh

private def parityOrder (t : Fin 5 → BitVec 4) :
    Fin 4 ⊕ Fin 5 ≃ Fin (parityColumns (List.ofFn t)).length :=
  finSumFinEquiv.trans (finCongr (by simp [parityColumns]))

private theorem parityColumn_pivot (t : Fin 5 → BitVec 4) (i : Fin 4) :
    rowVector ((parityColumns (List.ofFn t)).get (parityOrder t (Sum.inl i))) = Pi.single i (1 : F₂) := by
  rw [← rowVector_unitMask]
  congr 1
  fin_cases i <;> rfl

private theorem parityColumn_tail (t : Fin 5 → BitVec 4) (i : Fin 5) :
    (parityColumns (List.ofFn t)).get (parityOrder t (Sum.inr i)) = t i := by
  fin_cases i <;> rfl

/-- The list formulation and the unit-column formulation describe the
same parity-check presentation. -/
theorem systematicParity_iff_presentation {ι : Type*} [DecidableEq ι] (C : Submodule F₂ (ι → F₂))
    (t : Fin 5 → BitVec 4) : SystematicParity C t ↔ ParityPresentation C (parityColumns (List.ofFn t)) := by
  constructor
  · rintro ⟨H, order, hker, hL, hR⟩
    refine ⟨H, (parityOrder t).symm.trans order, hker, ?_⟩
    intro j
    obtain ⟨i | i, rfl⟩ := (parityOrder t).surjective j
    · simpa only [Equiv.trans_apply, Equiv.symm_apply_apply, parityColumn_pivot] using hL i
    · simpa only [Equiv.trans_apply, Equiv.symm_apply_apply, parityColumn_tail] using hR i
  · rintro ⟨H, order, hker, h⟩
    refine ⟨H, (parityOrder t).trans order, hker, ?_, ?_⟩
    · intro i
      simpa only [Equiv.trans_apply, parityColumn_pivot] using h (parityOrder t (Sum.inl i))
    · intro i
      simpa only [Equiv.trans_apply, parityColumn_tail] using h (parityOrder t (Sum.inr i))

/-- An orbit cover of systematic parity checks covers actual length-nine
codes by their systematic generator lists. -/
theorem nine_residual_generators_cover_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (reps : List (List Nat))
    (hLength : ∀ l ∈ reps, l.length = 5)
    (hOrbits : ∀ t : List (BitVec 4), t.length = 5 → (∀ x ∈ t, x ≠ 0) →
      ∃ dst ∈ reps, ∃ T : (Fin 4 → F₂) ≃ₗ[F₂] (Fin 4 → F₂),
        (((parityColumns t).map rowVector).map T).Perm
          ((parityColumns (dst.map (BitVec.ofNat 4))).map rowVector))
    (C : Submodule F₂ (ι → F₂)) (hcard : Fintype.card ι = 9)
    (hC : finrank F₂ C = 5) (hmin : MinWeight C 2) :
    ∃ (l : List Nat) (hl : l ∈ reps), ColumnPresentation C
      (systematicGenerator fun j => BitVec.ofNat 4 (l.get ⟨j.val, (hLength l hl).symm ▸ j.isLt⟩)) := by
  obtain ⟨t, hnt, ht⟩ := systematic_parity_exists_card C hcard hC hmin
  obtain ⟨l, hl, T, hp⟩ := hOrbits (List.ofFn t) (by simp)
    (fun x hx => let ⟨j, hxj⟩ := List.mem_ofFn.mp hx; hxj ▸ hnt j)
  let u (j : Fin 5) := BitVec.ofNat 4 (l.get ⟨j.val, (hLength l hl).symm ▸ j.isLt⟩)
  have hu : List.ofFn u = l.map (BitVec.ofNat 4) := by
    apply List.ext_getElem
    · simp [hLength l hl]
    · intro i h₁ h₂
      simp only [List.getElem_ofFn, List.getElem_map, u, List.get_eq_getElem]
  refine ⟨l, hl, systematic_generator_presents C u ((systematicParity_iff_presentation C u).mpr ?_)⟩
  rw [hu]
  exact ((systematicParity_iff_presentation C t).mp ht).transport T hp

theorem nine_residual_generators_cover (reps : List (List Nat))
    (hLength : ∀ l ∈ reps, l.length = 5)
    (hOrbits : ∀ t : List (BitVec 4), t.length = 5 → (∀ x ∈ t, x ≠ 0) →
      ∃ dst ∈ reps, ∃ T : (Fin 4 → F₂) ≃ₗ[F₂] (Fin 4 → F₂),
        (((parityColumns t).map rowVector).map T).Perm
          ((parityColumns (dst.map (BitVec.ofNat 4))).map rowVector))
    (C : Submodule F₂ (Fin 9 → F₂)) (hC : finrank F₂ C = 5) (hmin : MinWeight C 2) :
    ∃ (l : List Nat) (hl : l ∈ reps), ColumnPresentation C
      (systematicGenerator fun j => BitVec.ofNat 4 (l.get ⟨j.val, (hLength l hl).symm ▸ j.isLt⟩)) :=
  nine_residual_generators_cover_card reps hLength hOrbits C (Fintype.card_fin _) hC hmin

end Lemmata.GF128Rank

end

/-! TwoCutTransfer -/

@[expose] public section

namespace Lemmata.GF128Rank

open Finset LinearMap

set_option maxHeartbeats 0

def residualTail (l : List Nat) (i : Fin 5) : BitVec 4 :=
  BitVec.ofNat 4 (l[i.val]?.getD 0)

/-- Every retained length-thirteen lift is equivalent to a supplied representative. -/
def Residual13Coverage (nine : List (List Nat)) (thirteen : List (List (BitVec 6))) : Prop :=
  ∀ l ∈ nine, ∀ a b c, (b,c) ∈ retainedResidual13 (residualTail l) a →
    ∃ r ∈ thirteen, ∃ T : (Fin 6 → F₂) ≃ₗ[F₂] (Fin 6 → F₂),
      (((normalizeResidual13 (residualTail l) a b c).map rowVector).map T).Perm (r.map rowVector)

/-- A witness exists for every sorted lift satisfying the residual weight
inequalities and the anchored avoidance tests. -/
def FinalLiftCoverage (thirteen : List (List (BitVec 6))) : Prop :=
  ∀ residual ∈ thirteen, ∀ labels : Fin 6 → BitVec 6,
    (∀ w : BitVec 6, w ≠ 0 →
      7 - codeWordWeight residual w ≤ codeWordWeight (List.ofFn labels) w ∧
        codeWordWeight (List.ofFn labels) w ≤ codeWordWeight residual w) →
    (∀ i : Fin 5, (labels i.castSucc).toNat ≤ (labels i.succ).toNat) →
    (∀ line ∈ residualLines residual, checkAnchoredPattern line (0 :: List.ofFn labels) = true) →
    ∃ cut, checkCutWitness (liftColumns residual (List.ofFn labels)) cut = true

private theorem lift_cut_of_small_line (a b : Fin 20 → GF128 →ₗ[F₂] F₂) (c : Fin 20 → GF128)
    (hmul : ∀ x y, x * y = ∑ i, (a i x * b i y) • c i)
    {out inside : List (BitVec 6)} (hp : ColumnPresentation (axisCode a) (liftColumns out inside))
    (hinside : inside.length = 6) (x y : BitVec 6) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
    (hs : codeWordWeight out x + codeWordWeight out y + codeWordWeight out (x ^^^ y) ≤ 12) :
    HasTwoTypeCut a := by
  let cut : CutWitness := ⟨1, liftMask false x, liftMask false y⟩
  obtain ⟨e, he, hp'⟩ := packedCutCounts_spec a b c hmul _ hp cut (anchoredCut_independent x y hx hy hxy)
  have hcard : (restrictionSupport a e).card =
      (packedCutCounts (liftColumns out inside) 1 (liftMask false x) (liftMask false y)).sum := by
    change (supportOfForms (fun i => (a i).comp e)).card = _
    rw [← axisProfileThree_sum (fun i => (a i).comp e), hp']
  rw [packedCutCounts_anchored_support _ _ _ _ hinside] at hcard
  have hlo := thirteen_le_restrictionSupport a b c hmul e he
  exact ⟨e, he, Or.inl (by omega)⟩

private theorem lift_cut_anchored_or_cut (a b : Fin 20 → GF128 →ₗ[F₂] F₂) (c : Fin 20 → GF128)
    (hmul : ∀ x y, x * y = ∑ i, (a i x * b i y) • c i)
    {out inside : List (BitVec 6)} (hp : ColumnPresentation (axisCode a) (liftColumns out inside))
    (hinside : inside.length = 6) (hmin : ∀ w : BitVec 6, w ≠ 0 → 4 ≤ codeWordWeight out w)
    (line : ResidualLine) (hl : line ∈ residualLines out) :
    HasTwoTypeCut a ∨ checkAnchoredPattern line (0 :: inside) = true := by
  obtain ⟨hx, hxy, _, hweights, hflag⟩ := (mem_residualLines_iff out line).mp hl
  have hy : line.y ≠ 0 := by
    intro h
    rw [h] at hxy
    exact Nat.not_lt_zero _ hxy
  have hne : line.x ≠ line.y := fun h => Nat.lt_irrefl _ (h ▸ hxy)
  have hz : line.x ^^^ line.y ≠ 0 := fun h => hne (BitVec.xor_eq_zero_iff.mp h)
  let cut : CutWitness := ⟨1, liftMask false line.x, liftMask false line.y⟩
  obtain ⟨e, he, hprof⟩ := packedCutCounts_spec a b c hmul _ hp cut
    (anchoredCut_independent line.x line.y hx hy hne)
  let u := (0 :: inside).map (residualPairMask line.x line.y)
  let v := out.map (residualPairMask line.x line.y)
  let inc := [u.count 0, u.count 1, u.count 2, u.count 3]
  let exc := [v.count 1, v.count 2, v.count 3]
  have hinc : inc.sum = 7 := by
    have hlen : u.length = 7 := by simp [u, hinside]
    have hr : ∀ x ∈ u, x < 4 := by
      intro x hx
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
      exact residualPairMask_lt _ _ _
    change u.count 0 + (u.count 1 + (u.count 2 + (u.count 3 + 0))) = 7
    clear_value u
    rw [← hlen]
    clear hlen inc
    induction u with
    | nil => rfl
    | cons x u ih =>
      have hx := hr x List.mem_cons_self
      have hc := ih (fun y hy => hr y (List.mem_cons_of_mem _ hy))
      have he : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
      rcases he with rfl | rfl | rfl | rfl <;> simp <;> omega
  have hexc : exc.sum = 7 := by
    have hs := codeWordWeight_sum_pairCounts (by decide) out line.x line.y
    change _ = 2 * (v.count 1 + v.count 2 + v.count 3) at hs
    change v.count 1 + (v.count 2 + (v.count 3 + 0)) = 7
    omega
  have hp' : axisProfileThree (fun i => (a i).comp e) = liftedProfile exc inc := by
    rw [hprof]
    exact packedCutCounts_anchored out inside line.x line.y
  have hcard : (restrictionSupport a e).card = 14 := by
    change (supportOfForms (fun i => (a i).comp e)).card = 14
    rw [← axisProfileThree_sum (fun i => (a i).comp e), hprof]
    change (packedCutCounts (liftColumns out inside) 1 (liftMask false line.x) (liftMask false line.y)).sum = 14
    rw [packedCutCounts_anchored_support _ _ _ _ hinside, hweights]
  have hweight : minWeightSeven (liftedProfile exc inc) = true := by
    rw [← hp']
    apply (axisProfileThree_minWeightSeven _).mpr
    intro x h
    exact seven_le_active _ b c (fun hz => h (he (hz.trans e.map_zero.symm))) (hmul (e x))
  obtain ⟨hu₁, hu₂, hu₃⟩ := codeWordWeight_pairCounts (by decide) out line.x line.y
  have hw : outsideLineWeights exc =
      [codeWordWeight out line.x, codeWordWeight out line.y, codeWordWeight out (line.x ^^^ line.y)] := by
    rw [hu₁, hu₂, hu₃]
    rfl
  have hmw : ∀ w ∈ outsideLineWeights exc, 4 ≤ w := by
    rw [hw]
    intro w h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact hmin _ hx
    · exact hmin _ hy
    · exact hmin _ hz
  rcases anchoredProfile_type_or_allowed exc inc (by rfl) (by rfl) hexc hinc hmw hweight
      with h₃ | h₅ | h
  · exact Or.inl ⟨e, he, Or.inr ⟨hcard, Or.inl (hp' ▸ h₃)⟩⟩
  · exact Or.inl ⟨e, he, Or.inr ⟨hcard, Or.inr (hp'.trans h₅)⟩⟩
  · have hf : outsideLineTwoTight exc = line.hasTwoTight := by
      rw [outsideLineTwoTight, hw, hflag]
    rw [hf] at h
    exact Or.inr h

private theorem find_final_lift (a b : Fin 20 → GF128 →ₗ[F₂] F₂) (c : Fin 20 → GF128)
    (hmul : ∀ x y, x * y = ∑ i, (a i x * b i y) • c i)
    {out : List (BitVec 6)} (thirteen : List (List (BitVec 6))) (hf : FinalLiftCoverage thirteen)
    (hr : out ∈ thirteen) {w : Fin 20 → F₂} (hw : w ∈ axisCode a) (hwt : wordWeight w = 7)
    (hp : ColumnPresentation (residualCode (axisCode a) w) out)
    (hmin : MinWeight (residualCode (axisCode a) w) 4) : HasTwoTypeCut a := by
  by_contra hn
  have hm := (axisCode_specs a b c hmul).2
  obtain ⟨inside, hi, ho, hp'⟩ := ColumnPresentation.lift (axisCode a)
    hw hm (k := 6) hwt (by omega) hp
  let labels (i : Fin 6) := inside.get ⟨i.val, hi.symm ▸ i.isLt⟩
  have hl : List.ofFn labels = inside := by
    apply List.ext_getElem
    · simpa using hi.symm
    · intro i h₁ h₂
      simp only [List.getElem_ofFn, labels, List.get_eq_getElem]
  have hs (i : Fin 5) : (labels i.castSucc).toNat ≤ (labels i.succ).toNat :=
    (List.pairwise_iff_get.mp ho) _ _ (by change i.val < i.val + 1; omega)
  have hw' (x : BitVec 6) (hx : x ≠ 0) :
      7 - codeWordWeight out x ≤ codeWordWeight (List.ofFn labels) x ∧
        codeWordWeight (List.ofFn labels) x ≤ codeWordWeight out x := by
    rw [hl]
    exact hp'.lift_minWeight (by decide) (by omega) hm x hx
  have ha (line : ResidualLine) (hline : line ∈ residualLines out) :
      checkAnchoredPattern line (0 :: List.ofFn labels) = true := by
    rw [hl]
    exact (lift_cut_anchored_or_cut a b c hmul hp' hi
      (fun x hx => hp.minWeight_masks (by decide) hmin hx) line hline).resolve_left hn
  obtain ⟨cut, hc⟩ := hf out hr labels hw' hs ha
  rw [hl] at hc
  exact hn (checkCutWitness_sound a b c hmul _ hp' cut hc)

/-- The length-nine, length-thirteen and final-lift certificates cover
every first-axis code of a twenty-term decomposition. -/
theorem twoTypeCutCoverage_of_catalogues (nine : List (List Nat)) (thirteen : List (List (BitVec 6)))
    (hlen : ∀ l ∈ nine, l.length = 5)
    (horbit : ∀ t : List (BitVec 4), t.length = 5 → (∀ x ∈ t, x ≠ 0) →
      ∃ dst ∈ nine, ∃ T : (Fin 4 → F₂) ≃ₗ[F₂] (Fin 4 → F₂),
        (((parityColumns t).map rowVector).map T).Perm
          ((parityColumns (dst.map (BitVec.ofNat 4))).map rowVector))
    (h13 : Residual13Coverage nine thirteen) (h20 : FinalLiftCoverage thirteen) :
    TwoTypeCutCoverage := by
  intro a b c hmul
  by_cases hn : ∀ x : GF128, (active a x).card ≠ 7
  · exact twoTypeCut_of_no_weight_seven a b c hmul hn
  · push Not at hn
    obtain ⟨x, hx⟩ := hn
    let C := axisCode a
    let w := axisMap a x
    have hw : w ∈ C := ⟨x, rfl⟩
    have hwt : wordWeight w = 7 := hx
    have hspec := axisCode_specs a b c hmul
    obtain ⟨_, _, hmin, v, hv, hvt, hcard, hD, hmin₂⟩ :=
      twenty_code_residual_descent C hspec.1 hspec.2 hw hwt
    obtain ⟨l, hl, hpres⟩ := nine_residual_generators_cover_card nine hlen horbit _ hcard hD hmin₂
    have ht (i : Fin 5) : residualTail l i =
        BitVec.ofNat 4 (l.get ⟨i.val, (hlen l hl).symm ▸ i.isLt⟩) := by
      rw [residualTail, List.getElem?_eq_getElem (by rw [hlen l hl]; exact i.isLt), Option.getD_some]
      rfl
    rw [← funext ht] at hpres
    obtain ⟨inside, hi, hsort, hp⟩ := ColumnPresentation.lift _ hv hmin (k := 3) hvt (by omega) hpres
    rcases inside with _ | ⟨u, inside⟩
    · contradiction
    rcases inside with _ | ⟨v, inside⟩
    · simp at hi
    rcases inside with _ | ⟨z, inside⟩
    · simp at hi
    obtain rfl : inside = [] := by simpa using hi
    have hus : u.toNat ≤ v.toNat := (List.pairwise_cons.mp hsort).1 _ (by simp)
    have hvs : v.toNat ≤ z.toNat :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).1 _ (by simp)
    let l13 := normalizeResidual13 (residualTail l) u v z
    change ColumnPresentation (residualCode C w) l13 at hp
    let tight := tightLiftWords (residualNineWeights (residualTail l)) u v z
    cases hline : containsTightLine tight
    · have hremaining := normalizedResidual13_labels (residualTail l) u v z hvs hp hmin
      have hret := (mem_retainedResidual13_iff _ _ _ _).mpr ⟨hus, hremaining, hline⟩
      obtain ⟨out, hout, T, hT⟩ := h13 l hl u v z hret
      exact find_final_lift a b c hmul thirteen h20 hout hw hwt (hp.transport T hT) hmin
    · obtain ⟨q, hq, r, hr, hqr, hqrx⟩ := (containsTightLine_iff tight).mp hline
      have hw₁ := (mem_tightLiftWords_iff _ _ _ _ _).mp hq
      have hw₂ := (mem_tightLiftWords_iff _ _ _ _ _).mp hr
      have hw₃ := (mem_tightLiftWords_iff _ _ _ _ _).mp hqrx
      change codeWordWeight l13 q = 4 at hw₁
      change codeWordWeight l13 r = 4 at hw₂
      change codeWordWeight l13 (q ^^^ r) = 4 at hw₃
      have hq₀ : q ≠ 0 := by intro h; rw [h, codeWordWeight_zero] at hw₁; contradiction
      have hr₀ : r ≠ 0 := by intro h; rw [h, codeWordWeight_zero] at hw₂; contradiction
      have hn : q ≠ r := fun h => Nat.lt_irrefl _ (h ▸ hqr)
      obtain ⟨labels, hl, _, hf⟩ := ColumnPresentation.lift C hw hspec.2 (k := 6) hwt (by omega) hp
      exact lift_cut_of_small_line a b c hmul hf hl q r hq₀ hr₀ hn (by omega)

end Lemmata.GF128Rank

end
