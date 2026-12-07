module

public import Lemmata.GF128Rank.FinalCutCompute
public import Lemmata.GF128Rank.Residual13
public import Lemmata.GF128Rank.TwoCutTransfer

/-! EvalCounts -/

@[expose] public section

namespace Lemmata.GF128Rank

/-- Read the three binary digits of one counter. -/
def EvalCounts.atCount (c : EvalCounts) (x : BitVec 6) : ℕ :=
  (if c.one.getLsbD x.toNat then 1 else 0) +
  (if c.two.getLsbD x.toNat then 2 else 0) +
  (if c.four.getLsbD x.toNat then 4 else 0)

/-- The bit-sliced update adds the selected evaluation when the counter
has room for the result. -/
theorem EvalCounts.increase_spec (c : EvalCounts) (mask : BitVec 64) (x : BitVec 6)
    (hc : c.atCount x < 7) :
    (c.increase mask).atCount x = c.atCount x + (if mask.getLsbD x.toNat then 1 else 0) := by
  simp only [EvalCounts.atCount, EvalCounts.increase, BitVec.getLsbD_xor, BitVec.getLsbD_and] at hc ⊢
  cases h₁ : c.one.getLsbD x.toNat <;> cases h₂ : c.two.getLsbD x.toNat <;>
    cases h₄ : c.four.getLsbD x.toNat <;> cases hm : mask.getLsbD x.toNat <;> simp_all

private theorem atCount_pos (c : EvalCounts) (x : BitVec 6) :
    (c.one ||| c.two ||| c.four).getLsbD x.toNat = true ↔ 1 ≤ c.atCount x := by
  simp only [EvalCounts.atCount, BitVec.getLsbD_or]
  cases c.one.getLsbD x.toNat <;> cases c.two.getLsbD x.toNat <;>
    cases c.four.getLsbD x.toNat <;> decide

private theorem atCount_two (c : EvalCounts) (x : BitVec 6) :
    (c.two ||| c.four).getLsbD x.toNat = true ↔ 2 ≤ c.atCount x := by
  simp only [EvalCounts.atCount, BitVec.getLsbD_or]
  cases c.one.getLsbD x.toNat <;> cases c.two.getLsbD x.toNat <;>
    cases c.four.getLsbD x.toNat <;> decide

private theorem atCount_three (c : EvalCounts) (x : BitVec 6) :
    (c.four ||| (c.one &&& c.two)).getLsbD x.toNat = true ↔ 3 ≤ c.atCount x := by
  simp only [EvalCounts.atCount, BitVec.getLsbD_or, BitVec.getLsbD_and]
  cases c.one.getLsbD x.toNat <;> cases c.two.getLsbD x.toNat <;>
    cases c.four.getLsbD x.toNat <;> decide

private theorem bit_zero_at (x : ℕ) : (0 : BitVec 64).getLsbD x = false := by
  change (0 : ℕ).testBit x = false
  simp

private theorem and_not_eq_zero_iff (a b : BitVec 64) : a &&& ~~~b = 0 ↔
    ∀ x : BitVec 6, a.getLsbD x.toNat = true → b.getLsbD x.toNat = true := by
  have hbit (x : BitVec 6) : (a &&& ~~~b).getLsbD x.toNat =
      (a.getLsbD x.toNat && !b.getLsbD x.toNat) := by
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, show x.toNat < 64 from x.isLt,
      decide_true, Bool.true_and]
  constructor
  · intro h x hx
    have he := congrArg (fun w : BitVec 64 => w.getLsbD x.toNat) h
    rw [hbit, hx, Bool.true_and, bit_zero_at, Bool.not_eq_false'] at he
    exact he
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro n hn
    let x := BitVec.ofNat 6 n
    have hx : x.toNat = n := Nat.mod_eq_of_lt hn
    rw [← hx, hbit, bit_zero_at]
    cases ha : a.getLsbD x.toNat
    · rfl
    · rw [h x ha]
      rfl

/-- The prefix test is exact for every counter when its remaining capacity
is the number of unassigned labels. -/
theorem EvalCounts.enough_iff (c : EvalCounts) (needOne needTwo needThree : BitVec 64) (left : ℕ) :
    c.enough needOne needTwo needThree left = true ↔
      (∀ x : BitVec 6, needOne.getLsbD x.toNat = true → 1 ≤ c.atCount x + left) ∧
      (∀ x : BitVec 6, needTwo.getLsbD x.toNat = true → 2 ≤ c.atCount x + left) ∧
      (∀ x : BitVec 6, needThree.getLsbD x.toNat = true → 3 ≤ c.atCount x + left) := by
  have h (x : BitVec 6) (k l : ℕ) : k ≤ l → k ≤ c.atCount x + l := by omega
  rcases left with _ | _ | _ | left
  · have he : c.enough needOne needTwo needThree 0 =
        ((((needOne &&& ~~~(c.one ||| c.two ||| c.four)) == 0) &&
          ((needTwo &&& ~~~(c.two ||| c.four)) == 0)) &&
          ((needThree &&& ~~~(c.four ||| (c.one &&& c.two))) == 0)) := rfl
    rw [he]
    simp only [Bool.and_eq_true, beq_iff_eq, and_not_eq_zero_iff, atCount_pos, atCount_two,
      atCount_three, Nat.add_zero, and_assoc]
  · have he : c.enough needOne needTwo needThree 1 =
        ((((needTwo &&& ~~~(c.one ||| c.two ||| c.four)) == 0) &&
          ((needThree &&& ~~~(c.two ||| c.four)) == 0)) && true) := rfl
    rw [he]
    simp only [Bool.and_true, Bool.and_eq_true, beq_iff_eq, and_not_eq_zero_iff, atCount_pos, atCount_two]
    constructor
    · rintro ⟨h₂, h₃⟩
      exact ⟨fun x _ => h x 1 1 le_rfl, fun x hx => by have := h₂ x hx; omega,
        fun x hx => by have := h₃ x hx; omega⟩
    · rintro ⟨_, h₂, h₃⟩
      exact ⟨fun x hx => by have := h₂ x hx; omega, fun x hx => by have := h₃ x hx; omega⟩
  · have he : c.enough needOne needTwo needThree 2 =
        ((((needThree &&& ~~~(c.one ||| c.two ||| c.four)) == 0) && true) && true) := rfl
    rw [he]
    simp only [Bool.and_true, beq_iff_eq, and_not_eq_zero_iff, atCount_pos]
    constructor
    · intro h₃
      exact ⟨fun x _ => h x 1 2 (by decide), fun x _ => h x 2 2 le_rfl,
        fun x hx => by have := h₃ x hx; omega⟩
    · rintro ⟨_, _, h₃⟩ x hx
      have := h₃ x hx
      omega
  · have h₃ : 3 ≤ left + 3 := by omega
    have h₂ : 2 ≤ left + 3 := by omega
    have h₁ : 1 ≤ left + 3 := by omega
    simp [EvalCounts.enough, h₃, h₂, h₁, h]

end Lemmata.GF128Rank

end

/-! FinalCutSearch -/

@[expose] public section

namespace Lemmata.GF128Rank

set_option maxHeartbeats 0

private def votes (b : Bool) (x : BitVec 6) (xs : List (BitVec 6)) : Nat :=
  xs.countP fun y => codeDot x y == b

private theorem votes_append (b : Bool) (x : BitVec 6) (xs ys : List (BitVec 6)) :
    votes b x (xs ++ ys) = votes b x xs + votes b x ys := by
  simp [votes, List.countP_append]

private theorem labelEvaluations_bit (a x : BitVec 6) :
    (labelEvaluations a).getLsbD x.toNat = codeDot x a := by
  have hx : (x.setWidth 7).toNat = x.toNat := by
    have h : x.toNat < 128 := by have := x.isLt; omega
    simp [BitVec.toNat_setWidth, h]
  unfold labelEvaluations codeDot
  rw [BitVec.getLsbD_setWidth, show decide (x.toNat < 64) = true from decide_eq_true x.isLt,
    Bool.true_and, ← hx, evaluatingForms_spec, ← BitVec.setWidth_and, BitVec.and_comm]

private theorem checkCapacity (residual xs ys : List (BitVec 6)) (counts : EvalCounts)
    (b : Bool)
    (hc : ∀ x, counts.atCount x = votes b x xs)
    (hw : ∀ x : BitVec 6, x ≠ 0 → 7 ≤ codeWordWeight residual x + votes b x (xs ++ ys)) :
    let need := makeResidualNeeds residual
    counts.enough need.1 need.2.1 need.2.2 ys.length = true := by
  have h (k : ℕ) (x : BitVec 6)
      (hx : (packBits fun j : Fin 64 =>
        j.val != 0 && (((maskWords 6).map (codeWordWeight residual))[j.val]?.getD 0 + k ≤ 7)
        : BitVec 64).getLsbD x.toNat = true) :
      k ≤ counts.atCount x + ys.length := by
    rw [← show x.toFin.val = x.toNat from rfl, getLsbD_packBits] at hx
    change (x.toNat != 0 && (((maskWords 6).map (codeWordWeight residual))[x.toNat]?.getD 0 + k ≤ 7)) = true at hx
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, maskWords_weight_lookup] at hx
    have hn : x ≠ 0 := fun h => hx.1 (by simp [h])
    have hh := hw x hn
    rw [votes_append, ← hc x] at hh
    have hb : votes b x ys ≤ ys.length := List.countP_le_length
    omega
  apply (counts.enough_iff _ _ _ _).mpr
  exact ⟨h 1, h 2, h 3⟩

private theorem votes_push (b : Bool) (x a : BitVec 6) (xs : List (BitVec 6)) :
    votes b x (xs ++ [a]) = votes b x xs + (if codeDot x a == b then 1 else 0) := by
  simp [votes, List.countP_cons]

private theorem search_sound (residual : List (BitVec 6)) (cuts : List CutWitness)
    (left : ℕ) (least : ℕ) (ones zeros : EvalCounts) (assigned rest : List (BitVec 6))
    (hlen : rest.length = left) (hsize : assigned.length + left ≤ 6)
    (horder : rest.Pairwise (fun a b => a.toNat ≤ b.toNat))
    (hleast : ∀ a ∈ rest, least ≤ a.toNat)
    (hone : ∀ x, ones.atCount x = votes true x (0#6 :: assigned.reverse))
    (hzero : ∀ x, zeros.atCount x = votes false x (0#6 :: assigned.reverse))
    (hw : ∀ x : BitVec 6, x ≠ 0 → ∀ b : Bool,
      7 ≤ codeWordWeight residual x + votes b x (0#6 :: (assigned.reverse ++ rest)))
    (ha : ∀ line ∈ residualLines residual,
      checkAnchoredPattern line (0#6 :: (assigned.reverse ++ rest)) = true)
    (hcheck : checkFinalLiftSearch residual (residualLines residual)
      (makeResidualNeeds residual) cuts left least ones zeros assigned = true) :
    ∃ cut, checkCutWitness (liftColumns residual (assigned.reverse ++ rest)) cut = true := by
  subst left
  have hc1 := checkCapacity residual (0#6 :: assigned.reverse) rest ones true hone
    (fun x hx => hw x hx true)
  have hc0 := checkCapacity residual (0#6 :: assigned.reverse) rest zeros false hzero
    (fun x hx => hw x hx false)
  cases rest with
  | nil =>
    simp only [List.length_nil] at hcheck hc1 hc0
    rw [checkFinalLiftSearch.eq_def] at hcheck
    dsimp only at hcheck
    rw [hc1, hc0] at hcheck
    simp only [Bool.and_self, ite_true, checkFinalLiftLeaf] at hcheck
    have hh := List.all_eq_true.mpr (fun x hx => ha x hx)
    simp only [List.append_nil] at hh ⊢
    change ((residualLines residual).all fun x => checkAnchoredPattern x (0 :: assigned.reverse)) = true at hh
    rw [hh] at hcheck
    simp only [Bool.not_true, Bool.false_or] at hcheck
    obtain ⟨cut,_,hc⟩ := List.any_eq_true.mp hcheck
    exact ⟨cut,hc⟩
  | cons a rest =>
    simp only [List.length_cons] at hcheck hc1 hc0
    rw [checkFinalLiftSearch.eq_def] at hcheck
    dsimp only at hcheck
    rw [hc1, hc0] at hcheck
    simp only [Bool.and_self, ite_true, List.all_eq_true] at hcheck
    have hm : a.toNat ∈ List.range' least (64 - least) := by
      have := hleast a (by simp)
      have := a.isLt
      rw [List.mem_range'_1]
      omega
    specialize hcheck a.toNat hm
    rw [BitVec.ofNat_toNat] at hcheck
    rw [List.pairwise_cons] at horder
    have hs : (a :: assigned).reverse ++ rest = assigned.reverse ++ a :: rest := by simp
    rw [← hs] at hw ha ⊢
    refine search_sound residual cuts rest.length a.toNat
      (ones.increase (labelEvaluations a)) (zeros.increase (~~~(labelEvaluations a)))
      (a :: assigned) rest rfl (by simp only [List.length_cons] at hsize ⊢; omega) horder.2 horder.1 ?_ ?_ hw ha hcheck
    · intro x
      have hb : ones.atCount x < 7 := by
        rw [hone]
        have hv : votes true x (0#6 :: assigned.reverse) ≤ (0#6 :: assigned.reverse).length :=
          List.countP_le_length
        simp at hv hsize
        omega
      rw [EvalCounts.increase_spec _ _ _ hb, hone, labelEvaluations_bit]
      rw [List.reverse_cons, ← List.cons_append, votes_push]
      cases codeDot x a <;> rfl
    · intro x
      have hb : zeros.atCount x < 7 := by
        rw [hzero]
        have hv : votes false x (0#6 :: assigned.reverse) ≤ (0#6 :: assigned.reverse).length :=
          List.countP_le_length
        simp at hv hsize
        omega
      rw [EvalCounts.increase_spec _ _ _ hb, hzero, BitVec.getLsbD_not, show decide (x.toNat < 64) = true from decide_eq_true x.isLt,
        Bool.true_and, labelEvaluations_bit]
      rw [List.reverse_cons, ← List.cons_append, votes_push]
      cases codeDot x a <;> rfl
termination_by rest.length

/-- The witness list need only contain a valid cut. Coverage is proved by
traversing every sorted lift whose prefix can still meet the weight bounds. -/
theorem finalLiftCoverage_of_search (residual : List (BitVec 6)) (cuts : List CutWitness)
    (hcheck : checkFinalLiftSearch residual (residualLines residual)
      (makeResidualNeeds residual) cuts 6 0 ⟨0, 0, 0⟩ ⟨~~~0, 0, 0⟩ [] = true) :
    FinalLiftCoverage [residual] := by
  intro r hr labels hw hs ha
  have hr' : r = residual := List.mem_singleton.mp hr
  subst r
  let xs := List.ofFn labels
  have hlen : xs.length = 6 := List.length_ofFn
  have hmono : Monotone (fun i => (labels i).toNat) :=
    Fin.monotone_iff_le_succ.mpr hs
  have hsort : xs.Pairwise (fun a b => a.toNat ≤ b.toNat) := by
    apply List.pairwise_iff_get.mpr
    intro i j hij
    simp only [xs, List.get_eq_getElem, List.getElem_ofFn]
    exact hmono (Fin.le_iff_val_le_val.mpr hij.le)
  have hz (x : BitVec 6) : codeDot x 0#6 = false := by simp [codeDot, paritySeven]
  have hones (x : BitVec 6) : votes true x (0#6 :: xs) = codeWordWeight xs x := by
    simp [votes, codeWordWeight, hz x, List.countP_eq_length_filter]
  have hzeros (x : BitVec 6) : votes false x (0#6 :: xs) + codeWordWeight xs x = 7 := by
    have hh := List.length_eq_countP_add_countP (codeDot x ·) (l := 0 :: xs)
    have hnot (y : BitVec 6) : (codeDot x y == false) = decide (¬ codeDot x y = true) := by
      cases codeDot x y <;> rfl
    have he : (fun y => decide (¬ codeDot x y = true)) = (fun y => codeDot x y == false) :=
      funext fun y => (hnot y).symm
    rw [List.length_cons, hlen, he] at hh
    have hsum : 7 = votes true x (0#6 :: xs) + votes false x (0#6 :: xs) := by
      simpa [votes] using hh
    rw [hones] at hsum
    omega
  apply search_sound residual cuts 6 0 ⟨0, 0, 0⟩ ⟨~~~0, 0, 0⟩ [] xs hlen (by simp) hsort (by simp)
  · intro x
    simp [EvalCounts.atCount, votes, hz x]
  · intro x
    have hb : (~~~(0 : BitVec 64)).getLsbD x.toNat = true := by
      rw [BitVec.getLsbD_not]
      simp [show x.toNat < 64 from x.isLt]
    simpa [EvalCounts.atCount, votes, hz x] using hb
  · intro x hx b
    have hb := hw x hx
    change 7 - codeWordWeight residual x ≤ codeWordWeight xs x ∧
      codeWordWeight xs x ≤ codeWordWeight residual x at hb
    change 7 ≤ codeWordWeight residual x + votes b x (0#6 :: xs)
    cases b
    · have := hzeros x
      omega
    · rw [hones]
      omega
  · exact ha
  · exact hcheck

theorem finalLiftCoverage_of_tasks {tasks : List FinalLiftTask}
    (h : tasks.all FinalLiftTask.check = true) :
    FinalLiftCoverage (tasks.map FinalLiftTask.residual) := by
  intro r hr
  obtain ⟨task, ht, rfl⟩ := List.mem_map.mp hr
  exact finalLiftCoverage_of_search task.residual task.cuts (List.all_eq_true.mp h task ht)
    _ (List.mem_singleton_self _)

end Lemmata.GF128Rank

end
