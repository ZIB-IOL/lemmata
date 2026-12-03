module

public import Lemmata.CommonInfoUDISJ.Statement
public import Lemmata.CommonInfoUDISJ.Proof.CutPaste
public import Lemmata.CommonInfoUDISJ.Proof.Rank
public import Lemmata.CommonInfoUDISJ.Proof.Cube
public import Lemmata.CommonInfoUDISJ.Proof.Submatrix
public import Lemmata.CommonInfoUDISJ.Proof.Mass
public import Lemmata.CommonInfoUDISJ.Proof.Removal
public import Lemmata.CommonInfoUDISJ.Proof.UniformSubmatrix
public import Lemmata.CommonInfoUDISJ.Proof.Families
public import Lemmata.CommonInfoUDISJ.Proof.NearQuarter
public import Lemmata.CommonInfoUDISJ.Proof.General
public import Lemmata.CommonInfoUDISJ.Proof.Counterexample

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

theorem mass_homogeneous : MassHomogeneous := fun 𝒜 ℬ δr δc hr hc =>
  udisjMass_ge_of_homogeneous 𝒜 ℬ δr δc hr hc

theorem removal_homogeneous : RemovalHomogeneous := fun 𝒜 ℬ M ρ δr δc hρ hM0 h0 h1 hr hc =>
  natCast_lt_of_forall_le fun r hrank =>
    Proof.removal_homogeneous 𝒜 ℬ M ρ δr δc hρ hM0 h0 h1 hr hc r hrank

theorem removal_homogeneous_printed : RemovalHomogeneousPrinted :=
  fun 𝒜 ℬ M ρ δr δc hρ hr0 hr1 hc0 hc1 hM0 h0 h1 hr hc =>
    natCast_lt_of_forall_le fun r hrank =>
      Proof.removal_homogeneous_printed 𝒜 ℬ M ρ δr δc hρ hr0 hr1 hc0 hc1 hM0 h0 h1 hr hc r
        hrank

theorem mass_fixedSize : MassFixedSize := fun k =>
  ⟨udisjMass_powersetCard k, fun 𝒜 ℬ δr δc h𝒜 hℬ hr hc =>
    udisjMass_ge_of_fixedSize k 𝒜 ℬ h𝒜 hℬ δr δc hr hc, one_le_mul_udisjMass_quarter k⟩

theorem commonInfo_forget : CommonInfoForget := fun _ ω hM0 hω =>
  le_commonInfoGiven hM0 fun _ T U h =>
    (commonInfoGiven_le hω h).trans (seedInfo_le_sum_condition ω hω T U h.1 h.2.1)

theorem commonInfo_fixedSize : CommonInfoFixedSize := fun k M ε hk hε hM0 h0 h1 =>
  Proof.commonInfo_fixedSize k hk M ε hε hM0 h0 h1

theorem commonInfo_quarter : CommonInfoQuarter := fun k M ε hn hε hM0 h0 h1 =>
  Proof.commonInfo_quarter k hn M ε hε hM0 h0 h1

theorem removal_fixedSize : RemovalFixedSize :=
  fun k 𝒜 ℬ M ρ δr δc h𝒜 hℬ hρ hM0 h0 h1 hr hc =>
    natCast_lt_of_forall_le fun r hrank =>
      Proof.removal_fixedSize k 𝒜 ℬ h𝒜 hℬ M ρ δr δc hρ hM0 h0 h1 hr hc r hrank

theorem random_submatrices : RandomSubmatrices := fun 𝒜 ℬ M ρ γ r hρ hM0 h0 h1 hγ hr =>
  Proof.random_submatrices 𝒜 ℬ M ρ γ r hρ hM0 h0 h1 hγ hr

theorem random_submatrices_uniform : RandomSubmatricesUniform :=
  fun M ρ R C r hρ hM0 h0 h1 hr => Proof.random_submatrices_uniform M ρ R C r hρ hM0 h0 h1 hr

theorem no_disjoint_pairs : NoDisjointPairs := fun 𝒜 ℬ h => Proof.no_disjoint_pairs 𝒜 ℬ h

theorem corOn_univ : CorOnUniv := corOn_univ_aux

theorem xc_cor_families : XcCorFamilies := fun 𝒜 ℬ ρ hρ k hk =>
  Proof.xc_cor_families 𝒜 ℬ ρ hρ k hk

theorem xc_cor_removal : XcCorRemoval := fun 𝒜 ℬ ρ δr δc hρ hr hc k hk =>
  Proof.xc_cor_families_of_le 𝒜 ℬ ρ hρ (udisjMass_ge_of_homogeneous 𝒜 ℬ δr δc hr hc) k hk

theorem xc_cor_fixedSize : XcCorFixedSize := fun j ρ hρ k hk =>
  Proof.xc_cor_families_of_le _ _ ρ hρ (udisjMass_powersetCard j).ge k hk

theorem xc_cor_removal_fixedSize : XcCorRemovalFixedSize :=
  fun j 𝒜 ℬ ρ δr δc h𝒜 hℬ hρ hr hc k hk =>
    Proof.xc_cor_families_of_le 𝒜 ℬ ρ hρ
      (udisjMass_ge_of_fixedSize j 𝒜 ℬ h𝒜 hℬ δr δc hr hc) k hk

theorem binomial_lower_bound : BinomialLowerBound := fun _ _ hm => two_pow_mul_exp_le_choose hm

theorem mass_nearQuarter : MassNearQuarter := fun k hk => exp_le_mul_udisjMass k hk

theorem commonInfo_nearQuarter : CommonInfoNearQuarter := fun k M ε hk hε hM0 h0 h1 =>
  Proof.commonInfo_nearQuarter k hk M ε hε hM0 h0 h1

theorem removal_nearQuarter : RemovalNearQuarter :=
  fun k 𝒜 ℬ M ρ δr δc hk h𝒜 hℬ hρ hM0 h0 h1 hr hc =>
    natCast_lt_of_forall_le fun r hrank =>
      Proof.removal_nearQuarter k hk 𝒜 ℬ h𝒜 hℬ M ρ δr δc hρ hM0 h0 h1 hr hc r hrank

theorem xc_cor_nearQuarter : XcCorNearQuarter := fun j ρ hj hρ k hk =>
  Proof.xc_cor_nearQuarter j hj ρ hρ k hk

theorem xc_cor_removal_nearQuarter : XcCorRemovalNearQuarter :=
  fun j 𝒜 ℬ ρ δr δc hj h𝒜 hℬ hρ hr hc k hk =>
    Proof.xc_cor_removal_nearQuarter j hj 𝒜 ℬ h𝒜 hℬ ρ δr δc hρ hr hc k hk

theorem removal_general : RemovalGeneral := fun M ω R C hM0 hω =>
  Proof.removal_general M ω R C hM0 hω

theorem removal_printed_fails : RemovalPrintedFails :=
  ⟨Matrix.diagonal heavyDiagonal, {none}, {none}, Proof.diagonal_nonneg heavyDiagonal_nonneg,
    (sum_diagonal heavyDiagonal).trans sum_heavyDiagonal, Proof.removal_printed_fails⟩

theorem random_general : RandomGeneral := fun M ω R C c hc hM0 hω hcov =>
  Proof.random_general M ω R C c hc hM0 hω hcov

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
