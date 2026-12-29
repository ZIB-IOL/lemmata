module

public import Lemmata.PolyhedralPPAD.Applications.WeakNash.Component
public import Lemmata.PolyhedralPPAD.Applications.WeakNash.Numbering

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! The matching branch of prop:weakmatching. Each player's component is regular. Only the dummy contributes degree-two vertices. -/

open Finset
open scoped Classical
noncomputable section
namespace Lemmata.PolyhedralPPAD.WeakNash
open Compiler

namespace Graph

open Component

abbrev E (Q : ℕ) := (player Q).EH
abbrev V (Q : ℕ) := (player Q).VH
abbrev D := dummy.EH
abbrev W := dummy.VH
abbrev dim (m Q : ℕ) := Fintype.card (Blocks m (E Q) D)

variable {m : ℕ} (G : Game m) (Q : ℕ)

abbrev build : MatchingInstance :=
  Numbering.inst (Blocks.unionG (player Q).H dummy.H m)
    (Blocks.index m (V Q) W) (Blocks.index m (E Q) D)
    (wired G act (Blocks.block m (E Q) D) (site Q))
    (Blocks.join (fun _ => pm 3 (count Q)) (pm 2 0))
    (Blocks.trip _ _ (player Q).tripartite dummy.tripartite)
    (Blocks.lin _ _ (player Q).linear dummy.linear)
    (Blocks.degrees _ _ regular defects) (Blocks.pm _ _ pm_ok pm_ok)

def read (v : Fin (dim m Q) → ℝ) (i : Fin m) :=
  v (Blocks.block m (E Q) D (i,(player Q).port 0))

def localPt (v : Fin (dim m Q) → ℝ) (i : Fin m) (e : E Q) :=
  v (Blocks.block m (E Q) D (i,e))

lemma local_ok {v : Fin (dim m Q) → ℝ} (hv : v ∈ (build G Q).H.matchingPolytope) (i) :
    localPt Q v i ∈ (player Q).H.poly :=
  Blocks.restrict _ _ ((Numbering.feasible _ _ _ _).mp hv) i

lemma read_box {v : Fin (dim m Q) → ℝ} (hv : v ∈ (build G Q).H.matchingPolytope) :
    read Q v ∈ cube (Fin m) := fun i => hv.1 (Blocks.block m (E Q) D (i,(player Q).port 0))

lemma exists_lift {z : Fin m → ℝ} (hz : z ∈ cube _) :
    ∃ z' ∈ (build G Q).H.matchingPolytope, ∃ u, Mass act z u ∧
      ∀ w, z' (wireMap (Blocks.block m (E Q) D) (site Q) w) = value u w := by
  let f := Blocks.join (fun i => (player Q).ext (Component.split (z i))) (dummy.ext (vertex 2))
  let ix := Blocks.index m (E Q) D
  refine ⟨fun e => f (ix.symm e),?_,_,mass z,?_⟩
  · apply (Numbering.feasible _ _ _ _).mpr
    change (fun e => f (ix.symm (ix e))) ∈ _
    simp only [Equiv.symm_apply_apply]
    exact Blocks.lift _ _ (fun i => (player Q).ext_mem (split_ok (hz i))) (dummy.ext_mem vert_sol)
  · rintro ⟨⟨⟨i,j⟩,t⟩,b⟩
    change f (ix.symm (ix (.inl (i,site Q ((j,t),b))))) = _
    rw [Equiv.symm_apply_apply]
    rfl

lemma dim_eq : dim m Q = m * Fintype.card (E Q) + Fintype.card D := by
  simp only [dim,Blocks,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]

lemma pos : 0 < dim m Q := by
  rw [dim_eq]
  exact Nat.add_pos_right _ (Fintype.card_pos_iff.mpr ⟨dummy.port 0⟩)

theorem bound {v : Fin (dim m Q) → ℝ} (hv : v ∈ (build G Q).H.matchingPolytope) {ρ : ℝ}
    (hg : GapLE (build G Q).H.matchingPolytope (build G Q).M v ρ) :
    ∀ z ∈ cube (Fin m), score G Q (read Q v) z ≤ ρ*dim m Q := by
  let p := fun i => (player Q).rep (localPt Q v i)
  have hp : Mass act (read Q v) p :=
    weights p fun i => (sol _ |>.mp ((player Q).rep_sol (local_ok G Q hv i))).2
  have he : ∀ w, v (wireMap (Blocks.block m (E Q) D) (site Q) w) = value p w := by
    rintro ⟨⟨⟨i,j⟩,t⟩,b⟩
    exact (player Q).occ_eq_rep (local_ok G Q hv i)
      ⟨if b then t.1 else t.2.1,(Fintype.equivFin _ ((j,t),b)).succ⟩ 0
  have h := score_bound (G := G) (block := Blocks.block m (E Q) D) (slot := site Q)
    (pos Q) hv.1 hv.1 (build G Q).H.matchingPolytope_subset_cube le_rfl
    (fun i => by simp) hg hp he (fun _ hz => exists_lift G Q hz)
  simpa only [mul_zero,add_zero] using h

end Graph

end Lemmata.PolyhedralPPAD.WeakNash
