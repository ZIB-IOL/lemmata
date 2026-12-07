module

public import Lemmata.GF128Rank.RankThreeFactorsCompute
public import Lemmata.GF128Rank.RankTwoFactors
public import Lemmata.GF128Rank.OperatorWords
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule

set_option maxHeartbeats 0

theorem inSpanTwo_iff_values {d : ℕ} (a b x : BitVec d) :
    inSpanTwo a b x = true ↔ x = 0 ∨ x = a ∨ x = b ∨ x = a ^^^ b := by
  simp [inSpanTwo, Bool.or_eq_true, or_assoc]

theorem inSpanTwo_iff_span {d : ℕ} {a b x : BitVec d} :
    inSpanTwo a b x = true ↔ rowVector x ∈ span F₂ {rowVector a, rowVector b} := by
  rw [Submodule.mem_span_pair]
  constructor
  · intro h
    rcases (inSpanTwo_iff_values _ _ _).mp h with rfl | rfl | rfl | rfl
    · exact ⟨0, 0, by simp only [zero_smul, add_zero]; exact rowVector_zero.symm⟩
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
    · exact ⟨1, 1, by simp [rowVector_xor]⟩
  · rintro ⟨u, v, h⟩
    apply (inSpanTwo_iff_values _ _ _).mpr
    rcases eq_zero_or_one u with rfl | rfl <;> rcases eq_zero_or_one v with rfl | rfl <;>
      simp only [zero_smul, one_smul, zero_add, add_zero, ← rowVector_xor] at h
    · exact Or.inl (rowVector_injective (h.symm.trans rowVector_zero.symm))
    · exact Or.inr (Or.inr (Or.inl (rowVector_injective h.symm)))
    · exact Or.inr (Or.inl (rowVector_injective h.symm))
    · exact Or.inr (Or.inr (Or.inr (rowVector_injective h.symm)))

private theorem inSpanTwo_decode {a b x : BitVec 7} :
    inSpanTwo a b x = true ↔ decodeField x ∈ span F₂ {decodeField a, decodeField b} := by
  rw [inSpanTwo_iff_values, Submodule.mem_span_pair]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, 0, by rw [zero_smul, zero_smul, add_zero, decodeField_zero]⟩
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
    · exact ⟨1, 1, by simp [decodeField_xor]⟩
  · rintro ⟨u, v, h⟩
    rcases eq_zero_or_one u with rfl | rfl <;> rcases eq_zero_or_one v with rfl | rfl <;>
      simp only [zero_smul, one_smul, zero_add, add_zero, ← decodeField_xor] at h
    · exact Or.inl (decodeField_injective (h.symm.trans decodeField_zero.symm))
    · exact Or.inr (Or.inr (Or.inl (decodeField_injective h.symm)))
    · exact Or.inr (Or.inl (decodeField_injective h.symm))
    · exact Or.inr (Or.inr (Or.inr (decodeField_injective h.symm)))

private theorem inSpanTwo_translate (a b c k : BitVec 7)
    (hk : rowVector k ∈ span F₂ {rowVector b, rowVector c}) :
    inSpanTwo b c (a ^^^ k) = inSpanTwo b c a := by
  apply Bool.eq_iff_iff.mpr
  rw [inSpanTwo_iff_span, inSpanTwo_iff_span, rowVector_xor]
  constructor
  · intro h
    have hs := (span F₂ {rowVector b, rowVector c}).sub_mem h hk
    rwa [add_sub_cancel_right] at hs
  · exact fun h => (span F₂ {rowVector b, rowVector c}).add_mem h hk

private theorem firstFormThree_recovers (a b c f g h : BitVec 7)
    (ha : inSpanTwo b c a = false) :
    packedFirstFormThree (packedAtom a f ^^^ packedAtom b g ^^^ packedAtom c h) a b c = f := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let j : Fin 7 := ⟨i, hi⟩
  have he (v w : BitVec 7) : packedColumn (packedAtom v w) j =
      if w.getLsbD i then v else 0 := packedColumn_atom v w j
  change (packBits fun j : Fin 7 => inSpanTwo b c
    (packedColumn (packedAtom a f ^^^ packedAtom b g ^^^ packedAtom c h) j ^^^ a)).getLsbD j.val =
      f.getLsbD i
  rw [getLsbD_packBits]
  rw [packedColumn_xor, packedColumn_xor, he, he, he]
  let q := (if g.getLsbD i then b else 0) ^^^ (if h.getLsbD i then c else 0)
  have hq : rowVector q ∈ span F₂ {rowVector b, rowVector c} := by
    change rowVector ((if g.getLsbD i then b else 0) ^^^ (if h.getLsbD i then c else 0)) ∈ _
    rw [rowVector_xor]
    apply add_mem
    · split; exact subset_span (by simp)
      exact rowVector_zero.symm ▸ zero_mem _
    · split; exact subset_span (by simp)
      exact rowVector_zero.symm ▸ zero_mem _
  have hx : inSpanTwo b c q = true := (inSpanTwo_iff_span).mpr hq
  rw [BitVec.xor_assoc (if f.getLsbD i then a else 0) (if g.getLsbD i then b else 0)
    (if h.getLsbD i then c else 0)]
  change inSpanTwo b c (((if f.getLsbD i then a else 0) ^^^ q) ^^^ a) = f.getLsbD i
  cases hz : f.getLsbD i
  · simp only [Bool.false_eq_true, ite_false]
    have hq0 : (0 : BitVec 7) ^^^ q = q := BitVec.zero_xor
    rw [hq0, BitVec.xor_comm q a, inSpanTwo_translate a b c q hq, ha]
  · simp only [ite_true]
    rw [BitVec.xor_comm (a ^^^ q) a, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor, hx]

/-- Every ordered minimal three-atom factorization occurs in the enumeration. -/
theorem mem_packedRankThreeFactors_complete (w : BitVec 49)
    (hr : finrank F₂ (LinearMap.range (packedOperator w)) = 3)
    (a b c f g h : BitVec 7) (hs : packedAtom a f ^^^ packedAtom b g ^^^ packedAtom c h = w) :
    (packedAtom a f, packedAtom b g, packedAtom c h) ∈ packedRankThreeFactors w := by
  let v : Fin 3 → GF128 := ![decodeField a, decodeField b, decodeField c]
  let l : Fin 3 → GF128 →ₗ[F₂] F₂ := ![decodeForm f, decodeForm g, decodeForm h]
  have he : packedOperator w = ∑ i, (l i).smulRight (v i) := by
    rw [← hs, packedOperator_xor, packedOperator_xor, packedAtom_operator, packedAtom_operator,
      packedAtom_operator, Fin.sum_univ_three]
    rfl
  obtain ⟨hv, hi⟩ := minimal_split_image (packedOperator w) l v he hr
  have hdistinct (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) :
      v i ∉ span F₂ {v j, v k} := by
    have hsub : ({v j, v k} : Set GF128) ⊆ v '' {j | j ≠ i} := by
      intro u hu
      rcases hu with rfl | hu
      · exact ⟨j, hij.symm, rfl⟩
      · obtain rfl : u = v k := hu
        exact ⟨k, hik.symm, rfl⟩
    intro hm
    exact hi.notMem_span_image (show i ∉ {j | j ≠ i} from fun h => h rfl) (span_mono hsub hm)
  have hna : a ≠ 0 := fun h' => hi.ne_zero 0 (by rw [show v 0 = decodeField a from rfl, h', decodeField_zero])
  have hnb : b ≠ 0 := fun h' => hi.ne_zero 1 (by rw [show v 1 = decodeField b from rfl, h', decodeField_zero])
  have hab : a ≠ b := fun h' => (by decide : (0 : Fin 3) ≠ 1) (hi.injective (congrArg decodeField h'))
  have hfa : inSpanTwo b c a = false := Bool.eq_false_iff.mpr
    (fun h' => hdistinct 0 1 2 (by decide) (by decide) (inSpanTwo_decode.mp h'))
  have hfb : inSpanTwo c a b = false := Bool.eq_false_iff.mpr
    (fun h' => hdistinct 1 2 0 (by decide) (by decide) (inSpanTwo_decode.mp h'))
  have hfc : inSpanTwo a b c = false := Bool.eq_false_iff.mpr
    (fun h' => hdistinct 2 0 1 (by decide) (by decide) (inSpanTwo_decode.mp h'))
  have hva (i : Fin 3) : v i ∈ LinearMap.range (packedOperator w) := hv.symm ▸ subset_span ⟨i, rfl⟩
  have ha := (mem_packedImage_iff w a).mpr (hva 0)
  have hb := (mem_packedImage_iff w b).mpr (hva 1)
  have hc := (mem_packedImage_iff w c).mpr (hva 2)
  have hf' : packedFirstFormThree w a b c = f := hs ▸ firstFormThree_recovers a b c f g h hfa
  have hg' : packedFirstFormThree w b c a = g := by
    rw [← hs, BitVec.xor_comm (packedAtom a f) (packedAtom b g), BitVec.xor_assoc,
      BitVec.xor_comm (packedAtom a f), ← BitVec.xor_assoc]
    exact firstFormThree_recovers b c a g h f hfb
  have hh' : packedFirstFormThree w c a b = h := by
    rw [← hs, BitVec.xor_comm (packedAtom a f ^^^ packedAtom b g), ← BitVec.xor_assoc]
    exact firstFormThree_recovers c a b h f g hfc
  have hna' : a ≠ 0#7 := hna
  have hnb' : b ≠ 0#7 := hnb
  exact List.mem_flatMap.mpr ⟨a, ha, List.mem_flatMap.mpr ⟨b, hb, List.mem_filterMap.mpr ⟨c, hc, by
    simp [hna', hnb', hab, hfc, hf', hg', hh', hs]⟩⟩⟩

/-- The enumerator emits only rank-one triples summing to the input. -/
theorem mem_packedRankThreeFactors_sound (w x y z : BitVec 49)
    (h : (x, y, z) ∈ packedRankThreeFactors w) :
    IsRankOne (packedOperator x) ∧ IsRankOne (packedOperator y) ∧ IsRankOne (packedOperator z) ∧
      x ^^^ y ^^^ z = w := by
  unfold packedRankThreeFactors at h
  obtain ⟨a, _, hp⟩ := List.mem_flatMap.mp h
  obtain ⟨b, _, hq⟩ := List.mem_flatMap.mp hp
  obtain ⟨c, _, hr⟩ := List.mem_filterMap.mp hq
  split at hr
  · contradiction
  · dsimp only at hr
    split at hr
    · rename_i hsum
      injection hr with he
      cases he
      exact ⟨(rankOne_iff_packedAtom _).mpr ⟨_, _, rfl⟩, (rankOne_iff_packedAtom _).mpr ⟨_, _, rfl⟩,
        (rankOne_iff_packedAtom _).mpr ⟨_, _, rfl⟩, beq_iff_eq.mp hsum⟩
    · contradiction

end Lemmata.GF128Rank
