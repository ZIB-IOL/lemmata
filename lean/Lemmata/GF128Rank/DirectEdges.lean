module

public import Lemmata.GF128Rank.DirectEdgesCompute
public import Lemmata.GF128Rank.RankTwoFactors
public import Lemmata.GF128Rank.EdgeEnumeration

@[expose] public section

namespace Lemmata.GF128Rank

open Finset LinearMap Module Submodule

theorem checkRankTwoDirect_iff (P E : BitVec 49) :
    checkRankTwoDirect P E = true ↔ finrank F₂ (range (packedOperator E)) = 2 ∧
      DirectOperatorSummand (packedOperator P) (packedOperator E) := by
  simp only [checkRankTwoDirect, Bool.and_eq_true, beq_iff_eq,
    packedExactRank_spec, ← finrank_packedOperator, DirectOperatorSummand]
  have hr := congrArg (fun A : Operator => finrank F₂ (range A))
    (show packedOperator (P ^^^ E) = packedOperator P - packedOperator E by
      rw [packedOperator_xor]
      ext x
      exact (CharTwo.sub_eq_add (packedOperator P x) (packedOperator E x)).symm)
  rw [hr]
  exact and_congr_right (fun h => by rw [h])

/-- A rank-two operator has one pair of image coordinates and forms that
satisfies the direct-summand constraints at every endpoint where it is direct. -/
theorem rankTwoDirectWitness_basis (E : BitVec 49)
    (β : Basis (Fin 2) F₂ (range (packedOperator E))) :
    let a := encodeField (β 0).val
    let b := encodeField (β 1).val
    ∃ f g : BitVec 7, a ≠ b ∧ packedAtom a f ^^^ packedAtom b g = E ∧
      ∀ P : BitVec 49, DirectOperatorSummand (packedOperator P) (packedOperator E) →
        a ∈ (packedImage P).filter (· != 0) ∧ b ∈ (packedImage P).filter (· != 0) ∧
        f ∈ formsSolving (directEdgeEquations (operatorActionTable P) a b) ∧
        g ∈ formsSolving (directEdgeEquations (operatorActionTable P) b a) := by
  let M := packedOperator E
  let u (i : Fin 2) : GF128 := β i
  let F (i : Fin 2) := (β.coord i).comp M.rangeRestrict
  let a (i : Fin 2) := encodeField (u i)
  have ha (i : Fin 2) : decodeField (a i) = u i := decodeField_encodeField _
  have hn (i : Fin 2) : a i ≠ 0 := fun h =>
    β.ne_zero i (Subtype.ext ((ha i).symm.trans (h ▸ decodeField_zero)))
  have hne (i j : Fin 2) (h : i ≠ j) : a i ≠ a j := fun he =>
    h (β.injective (Subtype.ext ((ha i).symm.trans ((congrArg decodeField he).trans (ha j)))))
  have himg (P : BitVec 49) (hd : DirectOperatorSummand (packedOperator P) M) (i : Fin 2) : a i ∈ (packedImage P).filter (· != 0) := by
    have hdrop := (rankDrop_iff (packedOperator P) M).mp hd
    apply List.mem_filter.mpr
    refine ⟨(mem_packedImage_iff _ _).mpr ?_, bne_iff_ne.mpr (hn i)⟩
    change decodeField (a i) ∈ _
    rw [ha]
    exact hdrop.1 (β i).property
  obtain ⟨f₀, hf₀⟩ := decodeForm_surjective (F 0)
  obtain ⟨f₁, hf₁⟩ := decodeForm_surjective (F 1)
  have hform (P : BitVec 49) (hd : DirectOperatorSummand (packedOperator P) M) (i j : Fin 2) (hij : i ≠ j) (f : BitVec 7) (hf : decodeForm f = F i) :
      f ∈ formsSolving (directEdgeEquations (operatorActionTable P) (a i) (a j)) := by
    have hdrop := (rankDrop_iff (packedOperator P) M).mp hd
    rw [mem_formsSolving]
    intro eq he
    obtain ⟨⟨x,y⟩, hm, he⟩ := List.mem_filterMap.mp he
    obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
    have hxy : y = applyWord P x := by
      have h₁ := congrArg Prod.fst hk
      have h₂ := congrArg Prod.snd hk
      exact h₂.symm.trans (congrArg (applyWord P) h₁)
    have hP : packedOperator P (decodeField x) = decodeField y :=
      (applyWord_spec P x).symm.trans (congrArg decodeField hxy.symm)
    dsimp only at he
    split at he
    · rename_i hor
      obtain rfl : (x, y == a i || y == a i ^^^ a j) = eq := Option.some.inj he
      dsimp only
      simp only [Bool.or_eq_true, beq_iff_eq] at hor
      have hxor : a i ^^^ a j ≠ 0 := fun he => hne i j hij (BitVec.xor_eq_zero_iff.mp he)
      have hnot : a j ≠ a i ^^^ a j := by
        intro he
        have hh := congrArg (· ^^^ a j) he
        exact hn i (by simpa [BitVec.xor_assoc] using hh.symm)
      have hE (v : range M) (hv : decodeField y = v) :
          M.rangeRestrict (decodeField x) = v :=
        Subtype.ext ((hdrop.2 _ (by rw [hP, hv]; exact v.property)).trans (hP.trans hv))
      rw [hf]
      change β.coord i (M.rangeRestrict (decodeField x)) = _
      rcases hor with (((hz | hi) | hj) | hsum)
      · rw [hE 0 (by rw [hz]; exact decodeField_zero)]
        have hn' : 0#7 ≠ a i := (hn i).symm
        have hx' : 0#7 ≠ a i ^^^ a j := hxor.symm
        simp [hz, hn', hx']
      · rw [hE (β i) (by rw [hi, ha])]
        simp [hi, Basis.coord_apply]
      · rw [hE (β j) (by rw [hj, ha])]
        simp [hj, (hne i j hij).symm, hnot, Basis.coord_apply, hij.symm]
      · rw [hE (β i + β j) (by rw [hsum, decodeField_xor, ha, ha]; rfl)]
        simp [hsum, Basis.coord_apply, hij.symm]
    · contradiction
  have hsplit : packedAtom (a 0) f₀ ^^^ packedAtom (a 1) f₁ = E := by
    apply packedOperator_injective
    rw [packedOperator_xor, packedAtom_operator, packedAtom_operator]
    change (decodeForm f₀).smulRight (decodeField (a 0)) +
      (decodeForm f₁).smulRight (decodeField (a 1)) = M
    rw [hf₀, hf₁, ha, ha]
    exact ((split_of_image_basis M β).trans (Fin.sum_univ_two _)).symm

  exact ⟨f₀,f₁,hne 0 1 (by decide),hsplit,fun P hd =>
    ⟨himg P hd 0,himg P hd 1,hform P hd 0 1 (by decide) f₀ hf₀,
      hform P hd 1 0 (by decide) f₁ hf₁⟩⟩

theorem rankTwoDirectWitness (E : BitVec 49) (hr : finrank F₂ (range (packedOperator E)) = 2) :
    ∃ a b f g : BitVec 7, a ≠ b ∧ packedAtom a f ^^^ packedAtom b g = E ∧
      ∀ P : BitVec 49, DirectOperatorSummand (packedOperator P) (packedOperator E) →
        a ∈ (packedImage P).filter (· != 0) ∧ b ∈ (packedImage P).filter (· != 0) ∧
        f ∈ formsSolving (directEdgeEquations (operatorActionTable P) a b) ∧
        g ∈ formsSolving (directEdgeEquations (operatorActionTable P) b a) := by
  let β := Module.finBasisOfFinrankEq F₂ (range (packedOperator E)) hr
  obtain ⟨f,g,h⟩ := rankTwoDirectWitness_basis E β
  exact ⟨_,_,f,g,h⟩

/-- The arbitrary-residual edge enumeration is exact. Every output is
itself checked for rank two and the rank-drop equality. -/
theorem mem_rankTwoDirectEdges_iff (P E : BitVec 49) :
    E ∈ rankTwoDirectEdges P ↔ finrank F₂ (range (packedOperator E)) = 2 ∧
      DirectOperatorSummand (packedOperator P) (packedOperator E) := by
  constructor
  · intro hm
    obtain ⟨a, _, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨b, _, hm⟩ := List.mem_flatMap.mp hm
    dsimp only at hm
    by_cases hab : a = b
    · simp only [beq_iff_eq, hab, ite_true, List.not_mem_nil] at hm
    simp only [beq_iff_eq, hab, ite_false] at hm
    obtain ⟨f, _, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨g, _, hm⟩ := List.mem_filterMap.mp hm
    split at hm
    · rename_i h
      obtain rfl : packedAtom a f ^^^ packedAtom b g = E := Option.some.inj hm
      exact (checkRankTwoDirect_iff _ _).mp h
    · contradiction
  · rintro ⟨hr, hd⟩
    obtain ⟨a,b,f,g,hab,hsplit,h⟩ := rankTwoDirectWitness E hr
    obtain ⟨ha,hb,hf,hg⟩ := h P hd
    have htest := (checkRankTwoDirect_iff P E).mpr ⟨hr,hd⟩
    refine List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩
    simp only [beq_iff_eq,hab,ite_false]
    exact List.mem_flatMap.mpr ⟨f,hf,List.mem_filterMap.mpr ⟨g,hg,by rw [hsplit,htest]; rfl⟩⟩

end Lemmata.GF128Rank
