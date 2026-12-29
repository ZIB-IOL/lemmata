module

public import Lemmata.PolyhedralPPAD.Applications.WeakNash.Blocks

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Explicit edge and vertex order for the disjoint union. -/

open Finset
open scoped Classical
noncomputable section
namespace Lemmata.PolyhedralPPAD.WeakNash
open Compiler

namespace Numbering
variable {V E : Type} [Fintype V] [Fintype E]
variable (H : HG V E) (iV : V ≃ Fin (Fintype.card V)) (iE : E ≃ Fin (Fintype.card E))

abbrev numbered : Hypergraph3 :=
  H.toH3.perm (H.eE.symm.trans iE) (H.eV.symm.trans iV)

abbrev inst [DecidableEq V] (M : Matching (Fin (Fintype.card E))) (p : E → Bool)
    (ht : H.Tripartite) (hl : H.Linear) (hd : H.DegreeProfile) (hp : H.IsPM p) :
    MatchingInstance where
  H := numbered H iV iE
  M := M
  pm := fun e => p (iE.symm e)
  tripartite := Hypergraph3.perm_tripartite (HG.toH3_tripartite ht)
  linear := Hypergraph3.perm_linear (HG.toH3_linear hl)
  degrees := Hypergraph3.perm_degreeProfile (HG.toH3_degreeProfile hd)
  pm_ok := by
    have h := Hypergraph3.perm_pm (πE := H.eE.symm.trans iE) (πV := H.eV.symm.trans iV)
      (HG.toH3_pm hp)
    change (numbered H iV iE).IsPerfectMatching (fun e => p (H.eE.symm (H.eE (iE.symm e)))) at h
    simpa using h

lemma part (v : V) : (numbered H iV iE).part (iV v) = H.part v := by
  change H.part (H.eV.symm (H.eV (iV.symm (iV v)))) = _
  simp

lemma edge (v : V) (e : E) :
    iV v ∈ (numbered H iV iE).edge (iE e) ↔ v ∈ H.edge e := by
  unfold numbered
  erw [Hypergraph3.perm_mem,HG.toH3_mem]
  change H.eV.symm (H.eV (iV.symm (iV v))) ∈ H.edge (H.eE.symm (H.eE (iE.symm (iE e)))) ↔ _
  simp

lemma feasible [DecidableEq V] (x : Fin (Fintype.card E) → ℝ) :
    x ∈ (numbered H iV iE).matchingPolytope ↔ (fun e => x (iE e)) ∈ H.poly := by
  unfold numbered
  erw [Hypergraph3.perm_mem_poly,HG.toH3_poly]
  change (fun e => x (iE (H.eE.symm (H.eE e)))) ∈ H.poly ↔ _
  simp

end Numbering

end Lemmata.PolyhedralPPAD.WeakNash
