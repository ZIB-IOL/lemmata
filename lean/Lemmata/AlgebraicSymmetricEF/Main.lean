module

public import Lemmata.AlgebraicSymmetricEF.Statement
public import Lemmata.AlgebraicSymmetricEF.Proof.Cardinality
public import Lemmata.AlgebraicSymmetricEF.Proof.Birkhoff
public import Lemmata.AlgebraicSymmetricEF.Proof.SpanningTree
public import Lemmata.AlgebraicSymmetricEF.Proof.PolytopeA
public import Lemmata.AlgebraicSymmetricEF.Proof.SDPCertificate
public import Lemmata.AlgebraicSymmetricEF.Proof.MatchingBound
public import Lemmata.AlgebraicSymmetricEF.Proof.Matroid
public import Lemmata.AlgebraicSymmetricEF.Proof.WeaklySymmetric

public section

namespace Lemmata.AlgebraicSymmetricEF

open Lemmata.ExtendedFormulations

-- DOCS_BEGIN_MAIN
theorem facet_orbits : FacetOrbits := fun hn hκ k =>
  ⟨Proof.stabilizer_eq_top_or_point hn hκ k, Proof.ncard_orbit hn hκ k⟩

theorem quadratic_lower_bound : QuadraticLowerBound :=
  fun _ _ _ _ _ _ J H ζ B v hn hsym hJ hH hζ hBconv hBext hBinv hv hvζ =>
    Proof.quadratic_lower_bound hn hsym J hJ H ζ B v hH hζ hBconv hBext hBinv hv hvζ

theorem quadratic_lower_bound_faces : QuadraticLowerBoundFaces :=
  fun _ _ _ _ _ _ J H ζ f v hn hsym hJ hH hζ hf hfinv hvP hv hvζ =>
    Proof.quadratic_lower_bound_faces hn hsym J hJ H ζ f v hH hζ hf hfinv hvP hv hvζ

theorem segment_choices : SegmentChoices := fun _ j hn =>
  ⟨Proof.hasSegmentOrbits_segmentGroup hn j, fun hj1 hjn => Proof.exists_isExchange hn hj1 hjn⟩

theorem permutahedron_bound : PermutahedronBound := fun _ _ _ _ hn hsym =>
  Proof.permutahedron_bound hn hsym

theorem cardPolytope_bound : CardPolytopeBound := fun _ _ _ _ hn hsym =>
  Proof.cardPolytope_bound hn hsym

theorem treePolytope_bound : TreePolytopeBound := fun _ _ _ _ hn hsym =>
  Proof.treePolytope_bound hn hsym

theorem birkhoff_bound : BirkhoffBound := fun _ _ _ _ hn hsym => Proof.birkhoff_bound hn hsym

theorem matroid_bound : MatroidBound :=
  fun _ _ _ _ _ J H ζ A S hn hsym hJ hH hζ hA hS hfull hless =>
    Proof.matroid_bound hn hsym J hJ H ζ A S hH hζ hA hS hfull hless

theorem log_bound : LogBound := fun M C r hC hr => logarithmic_bound M C r hC hr

theorem vertex_count : VertexCount := fun K h v C r hv hh hC hr =>
  vertex_count_bound K h v C r hv hh hC hr

theorem polytopeA_symmetric : PolytopeASymmetric := fun n G _ _ =>
  ⟨_, _, _, _, Proof.polytopeA_symmetric n G⟩

theorem polytopeA_bounds : PolytopeABounds := fun n =>
  ⟨Proof.xc_polytopeA_le n, Proof.polytopeA_lower n⟩

theorem matching_even_permutation : MatchingEvenPermutation := fun _ _ _ _ h₁ h₂ hW hagree =>
  Proof.matching_even_permutation h₁ h₂ hW hagree

theorem prescribed_partners : PrescribedPartners := fun A B W φ hAB =>
  Proof.prescribed_partners A B W φ hAB

theorem matching_bound : MatchingBound := fun _ _ _ _ _ hn hℓ hℓn hsym =>
  Proof.matching_bound hn hℓ hℓn hsym

theorem weakly_symmetric : WeaklySymmetric := fun α _ _ _ _ _ _ h =>
  Proof.weakly_symmetric α h.1 h.2

theorem sdp_certificate : SDPCertificate := fun P L G π sec c blocks hext hsec hc hblocks =>
  Proof.sdp_certificate P L G π hext sec hsec c hc blocks hblocks
-- DOCS_END_MAIN

end Lemmata.AlgebraicSymmetricEF
