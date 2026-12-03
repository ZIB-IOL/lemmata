module

public import Lemmata.CommonInfoUDISJ.Statement
public import Lemmata.CommonInfoUDISJ.Proof.CutPaste
public import Lemmata.CommonInfoUDISJ.Proof.Rank
public import Lemmata.CommonInfoUDISJ.Proof.Cube
public import Lemmata.CommonInfoUDISJ.Proof.Submatrix
public import Lemmata.CommonInfoUDISJ.Proof.Mass

public section

namespace Lemmata.CommonInfoUDISJ

open Lemmata.ExtendedFormulations

-- DOCS_BEGIN_MAIN
theorem lin_inequality : LinInequality := fun _ h0 h1 => binEntropy_le_sqrt h0 h1

theorem entropy_hellinger : EntropyHellinger := fun P S Y hP => Proof.entropy_hellinger P S Y hP

theorem mutualInfo_hellinger : MutualInfoHellinger := fun P S Y hP hS =>
  Proof.mutualInfo_hellinger P S Y hP hS

theorem cut_and_paste : CutAndPaste := fun _ _ _ h a₁ a₂ b₁ b₂ =>
  ⟨(Proof.cut_and_paste h a₁ a₂ b₁ b₂).1, (Proof.cut_and_paste h a₁ a₂ b₁ b₂).2,
    Proof.cut_and_paste_hellinger h a₁ a₂ b₁ b₂⟩

theorem commonInfoGiven_udisj : CommonInfoGivenUDISJ := fun M ε hM0 h0 h1 =>
  Proof.commonInfo_udisj M ε hM0 h0 h1

theorem nonnegRank_shifted_udisj : NonnegRankShiftedUDISJ := fun M ρ hρ hM0 h0 h1 =>
  natCast_lt_of_forall_le fun r hr => Proof.nonnegRank_shifted_udisj M ρ hρ hM0 h0 h1 r hr

theorem xc_cor_dilate : XcCorDilate := fun ρ hρ k hk =>
  natCast_lt_of_forall_le (fun r hr => sub_le_iff_le_add.mpr (Proof.xcPair_cor_dilate ρ hρ r hr)) k
    (lt_sub_iff_add_lt.mpr hk)

theorem udisjMass_spec : UdisjMassSpec := ⟨fun 𝒜 ℬ => sum_udisjCondition_mem 𝒜 ℬ, udisjMass_univ⟩

theorem commonInfo_submatrix_udisj : CommonInfoSubmatrixUDISJ := fun 𝒜 ℬ M ε hε hM0 h0 h1 hp =>
  commonInfo_submatrix 𝒜 ℬ M ε hε hM0 h0 h1 hp

theorem nonnegRank_submatrix_udisj : NonnegRankSubmatrixUDISJ := fun 𝒜 ℬ M ρ hρ hM0 h0 h1 =>
  natCast_lt_of_forall_le fun r hr => Proof.nonnegRank_submatrix 𝒜 ℬ M ρ hρ hM0 h0 h1 r hr

theorem entropy_sqrt : EntropySqrt := fun p hp => entropy_le_sum_sqrt p hp

theorem mutualInfo_uniform : MutualInfoUniform := fun P Z Y hP hZ =>
  Proof.mutualInfo_uniform P Z Y hP hZ

theorem foolingSet_info : FoolingSetInfo := fun M a b hpos r hr =>
  Proof.foolingSet_info M a b hpos r hr

theorem foolingSet_shift : FoolingSetShift :=
  fun M a b δm δp x α hcard hδm hδ hdiag hcross hfool hx0 hα0 hα hx =>
    natCast_lt_of_forall_le fun r hr =>
      Proof.foolingSet_shift M a b δm δp x α hcard hδm hδ hdiag hcross hfool hx0 hα0 hα hx r hr

theorem foolingSet_rowShift : FoolingSetRowShift :=
  fun M a b δm δp x α y hcard hδm hδ hdiag hcross hfool hy0 hyx hα0 hα hx =>
    natCast_lt_of_forall_le fun r hr =>
      Proof.foolingSet_rowShift M a b δm δp x α y hcard hδm hδ hdiag hcross hfool hy0 hyx hα0
        hα hx r hr

theorem xc_unitCube_dilate : XcUnitCubeDilate := fun _ ρ hn hρ1 hρ =>
  natCast_lt_of_forall_le fun r hr => Proof.xcPair_unitCube hn ρ hρ1 hρ r hr

theorem xc_cube_dilate : XcCubeDilate := fun _ ρ hn hρ1 hρ =>
  natCast_lt_of_forall_le fun r hr => Proof.xcPair_cube hn ρ hρ1 hρ r hr
-- DOCS_END_MAIN

end Lemmata.CommonInfoUDISJ
