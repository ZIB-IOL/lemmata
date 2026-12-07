module

public import Lemmata.GF128Rank.AnchorAgendaCompute
public import Lemmata.GF128Rank.Rank13Normalize
public import Lemmata.GF128Rank.PackedCodes

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule

/-- The scope of a checked agenda, independent of the order of its entries. -/
def Rank13AnchorCoverage (agenda : List Rank13Anchor) : Prop :=
  ∀ p q, (p, q) ∈ planeRepresentatives → ∀ common : BitVec 7,
    (∀ x ∈ wordPlane p q, decodeForm common (decodeField x)⁻¹ = 1) →
    ∃ a ∈ agenda, a.common = common ∧ a.vertexWords.Perm (wordPlane p q)

theorem checkAnchorCommon_iff (plane : List (BitVec 7)) (common : BitVec 7) :
    checkAnchorCommon plane common = true ↔
    ∀ x ∈ plane, decodeForm common (decodeField x)⁻¹ = 1 := by
  simp only [checkAnchorCommon, List.all_eq_true, ← invWord_spec, decodeForm_apply]
  refine forall_congr' (fun x => forall_congr' (fun _ => ?_))
  cases paritySeven (common &&& invWord x) <;> decide

theorem checkedAnchorAgenda_covers (p q : BitVec 7) (agenda : List Rank13Anchor)
    (h : checkAnchorAgenda p q agenda = true) (common : BitVec 7)
    (hc : ∀ x ∈ wordPlane p q, decodeForm common (decodeField x)⁻¹ = 1) :
    ∃ a ∈ agenda, a.common = common ∧ a.vertexWords.Perm (wordPlane p q) := by
  have hh := List.all_eq_true.mp h common (mem_allFieldWords common)
  change (!checkAnchorCommon (wordPlane p q) common || _) = true at hh
  rw [(checkAnchorCommon_iff _ _).mpr hc, Bool.not_true, Bool.false_or] at hh
  obtain ⟨a, ha, he⟩ := List.any_eq_true.mp hh
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  have hp := (sortMasks_perm a.vertexWords).symm
  rw [he.2] at hp
  exact ⟨a, ha, he.1, hp.trans (sortMasks_perm _)⟩

theorem representative_plane_nodup (p q : BitVec 7) (h : (p, q) ∈ planeRepresentatives) :
    (wordPlane p q).Nodup := by
  have hc : planeRepresentatives.all (fun a => decide ((wordPlane a.1 a.2).Nodup)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hc _ h)

private theorem Rank13Anchor.vertex_list (a : Rank13Anchor) : List.ofFn a.vertex = a.vertexWords := by
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  rfl

/-- Transport a geometric rank-13 star into the checked agenda, with an
explicit linear operator isometry and permutation of its four vertices. -/
theorem rank13_star_normalize (agenda : List Rank13Anchor) (hagenda : Rank13AnchorCoverage agenda)
    (x : Fin 4 → GF128) (R : Operator) (E : Fin 4 → Fin 4 → Operator) (h : Rank13Star x R E) :
    ∃ a ∈ agenda, ∃ (G : Operator ≃ₗ[F₂] Operator) (p : Equiv.Perm (Fin 4)),
      (∀ A : Operator, finrank F₂ (LinearMap.range (G A)) = finrank F₂ (LinearMap.range A)) ∧
      sliceSpace.map G.toLinearMap = sliceSpace ∧ G R = (decodeForm a.common).smulRight (1 : GF128) ∧
      Rank13Star (decodeField ∘ a.vertex) ((decodeForm a.common).smulRight (1 : GF128))
        (fun i j => G (E (p i) (p j))) := by
  obtain ⟨b, c, s, n, hbc, hs, _, hcov⟩ := planeRepresentatives_cover_affine x
    h.vertexInjective h.vertexNonzero h.vertexSum
  let f := (frobeniusPower n).toLinearEquiv.trans (scale s hs)
  let H := planeOperatorSymmetry s hs n
  have hf (u : GF128) : f u = s * (frobenius^[n]) u := by
    change s * frobeniusPower n u = _
    rw [frobeniusPower_apply]
  have hH (u : GF128) : H (slice u) = slice (f u) := by rw [hf, planeOperatorSymmetry_slice]
  have hrH (A : Operator) : finrank F₂ (LinearMap.range (H A)) = finrank F₂ (LinearMap.range A) :=
    rank_arrowCongr _ _ A
  have hrH' (A : Operator) : finrank F₂ (LinearMap.range (H.symm A)) = finrank F₂ (LinearMap.range A) := by
    have hh := hrH (H.symm A)
    rw [LinearEquiv.apply_symm_apply] at hh
    exact hh.symm
  have hsH (u : GF128) : H.symm (slice u) = slice (f.symm u) := by
    apply H.injective
    rw [H.apply_symm_apply, hH, f.apply_symm_apply]
  have h1 := h.transport H.symm f.symm hrH' hsH
  have hR : IsRankOne (H.symm R) := (rankOne_iff_finrank_range_le_one _).mpr (by rw [h1.commonRank])
  obtain ⟨ℓ, d, hR⟩ := hR
  have hd : d ≠ 0 := by
    intro hd
    have hh := h1.commonRank
    rw [hR, hd, show ℓ.smulRight (0 : GF128) = 0 by ext y; simp, LinearMap.range_zero, finrank_bot] at hh
    omega
  let K := scale d⁻¹ (inv_ne_zero hd)
  let Z : Operator ≃ₗ[F₂] Operator := K.arrowCongr K
  have hz (u : GF128) : Z (slice u) = slice ((LinearEquiv.refl F₂ GF128) u) := scale_conj_slice _ _ _
  let G := H.symm.trans Z
  have h2 := h1.transport Z (LinearEquiv.refl F₂ GF128) (rank_arrowCongr K K) hz
  let y := f.symm ∘ x
  have hGG : G R = (ℓ.comp K.symm.toLinearMap).smulRight (1 : GF128) := by
    change Z (H.symm R) = _
    rw [hR]
    exact scale_conj_rankOne_normalize ℓ d hd
  obtain ⟨common, hcommon⟩ := decodeForm_surjective (ℓ.comp K.symm.toLinearMap)
  have hGR : G R = (decodeForm common).smulRight (1 : GF128) := by
    rw [hcommon]
    exact hGG
  have h3 : Rank13Star y ((decodeForm common).smulRight (1 : GF128)) (fun i j => G (E i j)) := by
    rw [← hGR]
    exact h2
  have hforms : decodeForm common ≠ 0 := by
    intro hzero
    have hh := h3.commonRank
    rw [hzero, show (0 : GF128 →ₗ[F₂] F₂).smulRight (1 : GF128) = 0 by ext z; simp,
      LinearMap.range_zero, finrank_bot] at hh
    omega
  have hpick (w : BitVec 7) (hw : w ∈ wordPlane b c) : ∃ i, y i = decodeField w := by
    obtain ⟨i, hi⟩ := (hcov (f (decodeField w))).mpr ⟨w, hw, (hf _).symm⟩
    exact ⟨i, f.injective (by simpa only [y, Function.comp_apply, f.apply_symm_apply] using hi)⟩
  have hneeded (w : BitVec 7) (hw : w ∈ wordPlane b c) : decodeForm common (decodeField w)⁻¹ = 1 := by
    obtain ⟨i, hi⟩ := hpick w hw
    rw [← hi]
    exact normalized_common_eval_inv _ (h3.vertexNonzero i) _ hforms (h3.commonDirect i)
  obtain ⟨a, ha, hac, hap⟩ := hagenda b c hbc common hneeded
  have hchoice (i : Fin 4) : ∃ j, y j = decodeField (a.vertex i) := by
    apply hpick
    apply hap.mem_iff.mp
    rw [← Rank13Anchor.vertex_list]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  choose q hq using hchoice
  have hainj : Function.Injective a.vertex := by
    apply List.nodup_ofFn.mp
    rw [Rank13Anchor.vertex_list]
    exact hap.nodup_iff.mpr (representative_plane_nodup b c hbc)
  have hqi : Function.Injective q := by
    intro i j hh
    apply hainj
    apply decodeField_injective
    rw [← hq, ← hq, hh]
  let p := Equiv.ofBijective q ⟨hqi, Finite.surjective_of_injective hqi⟩
  have hxp : y ∘ p = decodeField ∘ a.vertex := funext hq
  refine ⟨a, ha, G, p, ?_, ?_, hac.symm ▸ hGR, ?_⟩
  · intro A
    exact (rank_arrowCongr K K (H.symm A)).trans (hrH' A)
  · have hg (u : GF128) : G (slice u) = slice (f.symm u) := by
      change Z (H.symm (slice u)) = _
      rw [hsH, hz]
      rfl
    apply le_antisymm
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨_, (hg u).symm⟩
    · rintro _ ⟨u, rfl⟩
      refine ⟨slice (f u), ⟨f u, rfl⟩, ?_⟩
      change G (slice (f u)) = slice u
      rw [hg, f.symm_apply_apply]
  · rw [hac, ← hxp]
    exact h3.reindex p

end Lemmata.GF128Rank
