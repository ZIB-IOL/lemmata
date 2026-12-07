module

public import Lemmata.GF128Rank.TypeFiveCommon
public import Lemmata.GF128Rank.AnchorAgenda
public import Lemmata.GF128Rank.OrbitTransport

@[expose] public section

namespace Lemmata.GF128Rank

open LinearMap Module

/-- Normalize the vertex plane and the image of the common group together.
Conjugating to normalize the image keeps each multiplication slice fixed. -/
theorem typeFive_normalize {B : Fin 14 → Operator} {x : Fin 4 → GF128} {R : Fin 7 → Operator}
    (h : TypeFiveStar B x R) :
    ∃ (b c r f g : BitVec 7) (G : Operator ≃ₗ[F₂] Operator) (words : Fin 4 → BitVec 7),
      (b,c) ∈ planeRepresentatives ∧ (List.ofFn words).Perm (wordPlane b c) ∧
      r ∈ imagePlaneRepresentatives ∧
      (∀ A : Operator, finrank F₂ (range (G A)) = finrank F₂ (range A)) ∧
      sliceSpace.map G.toLinearMap = sliceSpace ∧
      G (R 6) = (decodeForm f).smulRight (1 : GF128) + (decodeForm g).smulRight (decodeField r) ∧
      g ∈ typeFiveSecondForms (List.ofFn words) r f ∧
      Nonempty (TypeFiveStar (G ∘ B) (decodeField ∘ words) (G ∘ R)) := by
  obtain ⟨b,c,s,n,hbc,hs,_,hcover⟩ :=
    planeRepresentatives_cover_affine x h.vertexInjective h.vertexNonzero h.vertexSum
  let V := (frobeniusPower n).toLinearEquiv.trans (scale s hs)
  let H := planeOperatorSymmetry s hs n
  have hV (u : GF128) : V u = s * (frobenius^[n]) u := by
    change s * frobeniusPower n u = _
    rw [frobeniusPower_apply]
  have hH (u : GF128) : H (slice u) = slice (V u) := by
    rw [hV, planeOperatorSymmetry_slice]
  have hrank (A : Operator) : finrank F₂ (range (H.symm A)) = finrank F₂ (range A) := by
    have hh := rank_arrowCongr (frobeniusPower n).toLinearEquiv V (H.symm A)
    change finrank F₂ (range (H (H.symm A))) = _ at hh
    rw [show H (H.symm A) = A from H.apply_symm_apply A] at hh
    exact hh.symm
  have hslice (u : GF128) : H.symm (slice u) = slice (V.symm u) := by
    apply H.injective
    rw [H.apply_symm_apply, hH, V.apply_symm_apply]
  have hS : sliceSpace.map H.symm.toLinearMap = sliceSpace := by
    apply le_antisymm
    · rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
      exact ⟨V.symm u,(hslice u).symm⟩
    · rintro _ ⟨u,rfl⟩
      exact ⟨slice (V u),⟨V u,rfl⟩,(hslice (V u)).trans (congrArg slice (V.symm_apply_apply u))⟩
  let normalized := h.transport H.symm V.symm hrank hslice
  obtain ⟨r,f,g,K,words,hr,hw,hK,hKS,hcommon,hforms,⟨star⟩⟩ :=
    typeFiveCommon_normalize normalized
  let G := H.symm.trans K
  have he : decodeField ∘ words = V.symm ∘ x := funext hw
  refine ⟨b,c,r,f,g,G,words,hbc,?_,hr,fun A => (hK _).trans (hrank A),?_,hcommon,hforms,?_⟩
  · have hinj : Function.Injective words := by
      intro i j hij
      exact normalized.vertexInjective ((hw i).symm.trans ((congrArg decodeField hij).trans (hw j)))
    apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr hinj)
      (representative_plane_nodup b c hbc)).mpr
    intro w
    have halign (i : Fin 4) : V (decodeField (words i)) = x i := by
      rw [hw]
      exact V.apply_symm_apply _
    constructor
    · intro hm
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
      obtain ⟨v,hv,hv'⟩ := (hcover (x i)).mp ⟨i,rfl⟩
      have hh : words i = v :=
        decodeField_injective (V.injective ((halign i).trans (hv'.symm.trans (hV (decodeField v)).symm)))
      rwa [hh]
    · intro hm
      obtain ⟨i,hi⟩ := (hcover (V (decodeField w))).mpr ⟨w,hm,(hV _).symm⟩
      exact List.mem_ofFn.mpr ⟨i,decodeField_injective (V.injective ((halign i).trans hi))⟩
  · rw [show G.toLinearMap = K.toLinearMap.comp H.symm.toLinearMap from rfl,
      Submodule.map_comp, hS, hKS]
  · exact ⟨he.symm ▸ star⟩

end Lemmata.GF128Rank
