module

public import Lemmata.GF128Rank.EdgeConstraints
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace Lemmata.GF128Rank

open LinearMap Module Submodule

/-- The slice residual after removing the normalized common term. -/
noncomputable def normalizedResidual (x common : BitVec 7) : Operator :=
  slice (decodeField x) - (decodeForm common).smulRight (1 : GF128)

/-- The rank equality characterizing a direct summand. -/
def DirectOperatorSummand (P E : Operator) : Prop :=
  finrank F₂ (range P) = finrank F₂ (range E) + finrank F₂ (range (P - E))

theorem mem_edgeForms_iff (x y a b f : BitVec 7) :
    f ∈ formsSolving (edgeFormEquations x y a b) ↔
      decodeForm f (decodeField x)⁻¹ = 0 ∧ decodeForm f (decodeField y)⁻¹ = 0 ∧
      decodeForm f ((decodeField x)⁻¹ * decodeField a) = 1 ∧
      decodeForm f ((decodeField y)⁻¹ * decodeField a) = 1 ∧
      decodeForm f ((decodeField x)⁻¹ * decodeField b) = 0 ∧
      decodeForm f ((decodeField y)⁻¹ * decodeField b) = 0 := by
  simp only [mem_formsSolving, edgeFormEquations, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true, invWord_spec, mulWord_spec, Bool.false_eq_true,
    ite_false, ite_true]

theorem mem_commonRankTwoEdges_iff_factors (x y common : BitVec 7) (w : BitVec 49) :
    w ∈ commonRankTwoEdges x y common ↔
      ∃ (a b f g : BitVec 7),
        a ∈ edgeColumns x y common ∧ b ∈ edgeColumns x y common ∧ a ≠ b ∧
        f ∈ formsSolving (edgeFormEquations x y a b) ∧
        g ∈ formsSolving (edgeFormEquations x y b a) ∧
        packedAtom a f ^^^ packedAtom b g = w := by
  simp only [commonRankTwoEdges, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, b, hb, hw⟩
    split at hw
    · simp at hw
    · rename_i hne
      obtain ⟨f, hf, hh⟩ := List.mem_flatMap.mp hw
      obtain ⟨g, hg, he⟩ := List.mem_map.mp hh
      exact ⟨a, b, f, g, ha, hb, fun h => hne (beq_iff_eq.mpr h), hf, hg, he⟩
  · rintro ⟨a, b, f, g, ha, hb, hne, hf, hg, he⟩
    refine ⟨a, ha, b, hb, ?_⟩
    simp only [beq_iff_eq, hne, ite_false, List.mem_flatMap, List.mem_map]
    exact ⟨f, hf, g, hg, he⟩

private theorem decodeField_ne_zero {x : BitVec 7} (hx : x ≠ 0) : decodeField x ≠ 0 :=
  fun h => hx (decodeField_injective (h.trans decodeField_zero.symm))

/-- The packed edge search contains every rank-two operator that splits
off from both normalized endpoint residuals. -/
theorem mem_commonRankTwoEdges_complete {x y common : BitVec 7} (hx : x ≠ 0) (hy : y ≠ 0)
    (hu : decodeForm common (decodeField x)⁻¹ = 1) (hv : decodeForm common (decodeField y)⁻¹ = 1)
    (w : BitVec 49) (hr : finrank F₂ (range (packedOperator w)) = 2)
    (hX : DirectOperatorSummand (normalizedResidual x common) (packedOperator w))
    (hY : DirectOperatorSummand (normalizedResidual y common) (packedOperator w)) :
    w ∈ commonRankTwoEdges x y common := by
  let E := packedOperator w
  let B := Module.finBasisOfFinrankEq F₂ (range E) hr
  let v (i : Fin 2) : GF128 := (B i : GF128)
  let c (i : Fin 2) : GF128 →ₗ[F₂] F₂ := (B.coord i).comp E.rangeRestrict
  let a := encodeField (v 0)
  let b := encodeField (v 1)
  have heA : decodeField a = v 0 := decodeField_encodeField _
  have heB : decodeField b = v 1 := decodeField_encodeField _
  have hn (i : Fin 2) : encodeField (v i) ≠ 0 := by
    intro hz
    have hh := congrArg decodeField hz
    rw [decodeField_encodeField, decodeField_zero] at hh
    exact B.ne_zero i (Subtype.ext hh)
  have hab : a ≠ b := by
    intro h
    have hh := B.injective (Subtype.ext (heA.symm.trans ((congrArg decodeField h).trans heB)))
    exact (by decide : (0 : Fin 2) ≠ 1) hh
  have hdirect (u : BitVec 7) (hn' : u ≠ 0) (he : decodeForm common (decodeField u)⁻¹ = 1)
      (hd : DirectOperatorSummand (normalizedResidual u common) E) :
      (∀ j, v j ∈ range (normalizedResidual u common)) ∧
      (∀ i, c i (decodeField u)⁻¹ = 0) ∧
      (∀ i j, c i ((decodeField u)⁻¹ * v j) = if i = j then 1 else 0) := by
    have hh := (normalized_residual_summand_iff _ (decodeField_ne_zero hn') _ he E).mp hd
    refine ⟨fun j => (normalized_residual_image _ (decodeField_ne_zero hn') _ he _).mpr
      (hh.1 _ (B j).property), ?_, ?_⟩
    · intro i
      change B.coord i (E.rangeRestrict (decodeField u)⁻¹) = 0
      have hh' : E.rangeRestrict (decodeField u)⁻¹ = 0 := Subtype.ext hh.2.1
      rw [hh', map_zero]
    · intro i j
      change B.coord i (E.rangeRestrict ((decodeField u)⁻¹ * v j)) = _
      have hh' : E.rangeRestrict ((decodeField u)⁻¹ * v j) = B j :=
        Subtype.ext (hh.2.2 _ (B j).property)
      rw [hh']
      simp [Basis.coord_apply, Finsupp.single_apply, eq_comm]
  obtain ⟨hXc, hXz, hXb⟩ := hdirect x hx hu hX
  obtain ⟨hYc, hYz, hYb⟩ := hdirect y hy hv hY
  obtain ⟨f, hf⟩ := decodeForm_surjective (c 0)
  obtain ⟨g, hg⟩ := decodeForm_surjective (c 1)
  apply (mem_commonRankTwoEdges_iff_factors _ _ _ _).mpr
  refine ⟨a, b, f, g, ?_, ?_, hab, ?_, ?_, ?_⟩
  · exact (mem_edgeColumns hx hy hu hv).mpr ⟨hn 0, heA ▸ hXc 0, heA ▸ hYc 0⟩
  · exact (mem_edgeColumns hx hy hu hv).mpr ⟨hn 1, heB ▸ hXc 1, heB ▸ hYc 1⟩
  · apply (mem_edgeForms_iff _ _ _ _ _).mpr
    rw [hf, heA, heB]
    exact ⟨hXz 0, hYz 0, by simpa using hXb 0 0, by simpa using hYb 0 0,
      by simpa using hXb 0 1, by simpa using hYb 0 1⟩
  · apply (mem_edgeForms_iff _ _ _ _ _).mpr
    rw [hg, heA, heB]
    exact ⟨hXz 1, hYz 1, by simpa using hXb 1 1, by simpa using hYb 1 1,
      by simpa using hXb 1 0, by simpa using hYb 1 0⟩
  · apply packedOperator_injective
    rw [packedOperator_xor, packedAtom_operator, packedAtom_operator]
    change (decodeForm f).smulRight (decodeField a) + (decodeForm g).smulRight (decodeField b) = E
    rw [hf, hg, heA, heB]
    have hh := split_of_image_basis E B
    rw [Fin.sum_univ_two] at hh
    exact hh.symm

private theorem encoded_edge_rank_and_direct {x common a b f g : BitVec 7} (hx : x ≠ 0)
    (hu : decodeForm common (decodeField x)⁻¹ = 1) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (haP : decodeField a ∈ range (normalizedResidual x common))
    (hbP : decodeField b ∈ range (normalizedResidual x common))
    (hf₀ : decodeForm f (decodeField x)⁻¹ = 0)
    (hg₀ : decodeForm g (decodeField x)⁻¹ = 0)
    (hfa : decodeForm f ((decodeField x)⁻¹ * decodeField a) = 1)
    (hga : decodeForm g ((decodeField x)⁻¹ * decodeField a) = 0)
    (hfb : decodeForm f ((decodeField x)⁻¹ * decodeField b) = 0)
    (hgb : decodeForm g ((decodeField x)⁻¹ * decodeField b) = 1) :
    let E := packedOperator (packedAtom a f ^^^ packedAtom b g)
    finrank F₂ (range E) = 2 ∧ DirectOperatorSummand (normalizedResidual x common) E := by
  let E := packedOperator (packedAtom a f ^^^ packedAtom b g)
  let a' := decodeField a
  let b' := decodeField b
  let X := span F₂ {a', b'}
  have happ (y : GF128) : E y = decodeForm f y • a' + decodeForm g y • b' := by
    change packedOperator (packedAtom a f ^^^ packedAtom b g) y = _
    rw [packedOperator_xor, packedAtom_operator, packedAtom_operator, LinearMap.add_apply]
    rfl
  have haE : E ((decodeField x)⁻¹ * a') = a' := by rw [happ, hfa, hga, one_smul, zero_smul, add_zero]
  have hbE : E ((decodeField x)⁻¹ * b') = b' := by rw [happ, hfb, hgb, zero_smul, one_smul, zero_add]
  have hspan : range E = X := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      rw [happ]
      exact X.add_mem (smul_mem _ _ (subset_span (by simp))) (smul_mem _ _ (subset_span (by simp)))
    · apply span_le.mpr
      intro y hy
      rcases hy with rfl | hy
      · exact ⟨_, haE⟩
      · obtain rfl : y = b' := hy
        exact ⟨_, hbE⟩
  have hXP : X ≤ range (normalizedResidual x common) := by
    apply span_le.mpr
    intro z hz
    rcases hz with rfl | hz
    · exact haP
    · exact (show z = b' from hz) ▸ hbP
  change finrank F₂ (range E) = 2 ∧ DirectOperatorSummand (normalizedResidual x common) E
  constructor
  · rw [hspan]
    exact dim_span_pair (decodeField_ne_zero ha) (decodeField_ne_zero hb) (decodeField_injective.ne hab)
  · apply (normalized_residual_summand_iff _ (decodeField_ne_zero hx) _ hu E).mpr
    refine ⟨fun z hz => (normalized_residual_image _ (decodeField_ne_zero hx) _ hu z).mp
      (hXP (hspan ▸ hz)), by rw [happ, hf₀, hg₀, zero_smul, zero_smul, add_zero], ?_⟩
    rintro z ⟨y, rfl⟩
    calc
      E ((decodeField x)⁻¹ * E y) =
          decodeForm f y • E ((decodeField x)⁻¹ * a') +
            decodeForm g y • E ((decodeField x)⁻¹ * b') := by
        conv_lhs => rw [happ y, mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm, map_add,
          map_smul, map_smul]
      _ = E y := by rw [haE, hbE, happ y]

/-- Every enumerated edge has rank two and splits off from both endpoint
residuals. -/
theorem mem_commonRankTwoEdges_sound {x y common : BitVec 7} (hx : x ≠ 0) (hy : y ≠ 0)
    (hu : decodeForm common (decodeField x)⁻¹ = 1) (hv : decodeForm common (decodeField y)⁻¹ = 1)
    {w : BitVec 49} (hw : w ∈ commonRankTwoEdges x y common) :
    finrank F₂ (range (packedOperator w)) = 2 ∧
      DirectOperatorSummand (normalizedResidual x common) (packedOperator w) ∧
      DirectOperatorSummand (normalizedResidual y common) (packedOperator w) := by
  obtain ⟨a, b, f, g, ha, hb, hab, hf, hg, rfl⟩ :=
    (mem_commonRankTwoEdges_iff_factors _ _ _ _).mp hw
  obtain ⟨ha₀, hax, hay⟩ := (mem_edgeColumns hx hy hu hv).mp ha
  obtain ⟨hb₀, hbx, hby⟩ := (mem_edgeColumns hx hy hu hv).mp hb
  obtain ⟨hfx, hfy, hfxa, hfya, hfxb, hfyb⟩ := (mem_edgeForms_iff _ _ _ _ _).mp hf
  obtain ⟨hgx, hgy, hgxb, hgyb, hgxa, hgya⟩ := (mem_edgeForms_iff _ _ _ _ _).mp hg
  obtain ⟨hr, hdx⟩ := encoded_edge_rank_and_direct hx hu ha₀ hb₀ hab hax hbx
    hfx hgx hfxa hgxa hfxb hgxb
  have hdy := (encoded_edge_rank_and_direct hy hv ha₀ hb₀ hab hay hby
    hfy hgy hfya hgya hfyb hgyb).2
  exact ⟨hr, hdx, hdy⟩

end Lemmata.GF128Rank
