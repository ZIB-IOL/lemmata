module

public import Lemmata.SparseEquilibria.PayCode

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Rectangular tables from uniform entry programs

The row and column codes need not have the same type or dimension.
The entries may have either sign.
-/

open Finset Matrix
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD Lemmata.PolyhedralPPAD.Exact
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax
open Asm Size
open Superstring.BitCode Superstring.BitCode.Poly Ranked Enum NumE
open Complexity PaperMembership
open OutF
open PDDec AllowE

set_option synthInstance.maxSize 4000

def denseCode (r c : List (List ℕ)) (u : List ℕ → List ℕ → FractionCode) :=
  SparseVI.bytes2 r.length c.length fun i j =>
    packFrac (u (r[i]?.getD []) ((c)[j]?.getD []))

theorem poly_denseCode {r c : List Bool → List (List ℕ)} {u : PayInput → FractionCode}
    (hr : Poly r) (hc : Poly c) (hu : Poly u) :
    Poly (fun l => denseCode (r l) (c l) (fun i j => u (l,i,j))) := by
  unfold denseCode
  apply SparseVI.poly_bytes2 (Poly.length.comp hr) (Poly.length.comp hc)
  have hl : Poly (fun p : (List Bool × ℕ) × ℕ => p.1.1) := fst.comp fst
  exact poly_packFrac (hu.comp (hl.pair ((getDFn [] (hr.comp hl) (snd.comp fst)).pair
    (getDFn [] (hc.comp hl) snd))))

theorem denseCode_ok {X Y : Type} [Fintype X] [Fintype Y] {r c : List (List ℕ)}
    {a : X → List ℕ} {b : Y → List ℕ} (hr : Number.Spec a [] r) (hc : Number.Spec b [] c)
    {u : List ℕ → List ℕ → FractionCode} {z : X → Y → ℝ}
    (hu : ∀ i j, Represents (u (a i) (b j)) (z i j)) :
    ∃ M : Matrix (Fin (Fintype.card X)) (Fin (Fintype.card Y)) ℚ,
      QTable (denseCode r c u) M ∧ ∀ x : Fin (Fintype.card Y) → ℝ,
      (M.map Rat.cast *ᵥ x) ∘ listingIndex _ _ hr =
        fun i => z i ⬝ᵥ (x ∘ listingIndex _ _ hc) := by
  let e := listingIndex _ _ hr
  let f := listingIndex _ _ hc
  let M := Matrix.of fun i j => qval (packFrac (u (a (e.symm i)) (b (f.symm j))))
  refine ⟨M, ?_, ?_⟩
  · rw [denseCode, ← hr.card, ← hc.card]
    apply SparseVI.table_of_bytes
    intro i j
    rw [listingIndex_lookup _ _ hr i, listingIndex_lookup _ _ hc j]
    exact ⟨(hu _ _).signed.1, rfl⟩
  · intro x
    funext i
    change (∑ j, (M (e i) j : ℝ) * x j) = ∑ j, z i j * x (f j)
    rw [← Equiv.sum_comp f]
    exact sum_congr rfl fun j _ => by
      simp only [M, Matrix.of_apply, Equiv.symm_apply_apply, (hu _ _).signed.2]

variable {X Y : FullInput → Type}

def gridCode (a : ∀ E, X E → List ℕ) (b : ∀ E, Y E → List ℕ) :
    (Σ E, X E × Y E) → PayInput :=
  fun p => (p.1.encode, a p.1 p.2.1, b p.1 p.2.2)

theorem denseProgram [∀ E, Fintype (X E)] [∀ E, Fintype (Y E)]
    {r c : List Bool → List (List ℕ)} {a : ∀ E, X E → List ℕ} {b : ∀ E, Y E → List ℕ}
    (pr : Poly r) (pc : Poly c) (hr : ∀ E, Number.Spec (a E) [] (r E.encode))
    (hc : ∀ E, Number.Spec (b E) [] (c E.encode)) {z : ∀ E, X E → Y E → ℝ}
    (hz : RealOn (gridCode a b) (fun p => z p.1 p.2.1 p.2.2)) :
    ∃ table : List Bool → List QEnt, Poly table ∧ ∀ E : FullInput,
      ∃ M : Matrix (Fin (Fintype.card (X E))) (Fin (Fintype.card (Y E))) ℚ,
        QTable (table E.encode) M ∧ ∀ x : Fin (Fintype.card (Y E)) → ℝ,
        (M.map Rat.cast *ᵥ x) ∘ listingIndex _ _ (hr E) =
          fun i => z E i ⬝ᵥ (x ∘ listingIndex _ _ (hc E)) := by
  obtain ⟨u, hu, eu⟩ := hz
  exact ⟨_, poly_denseCode pr pc hu, fun E => denseCode_ok (hr E) (hc E)
    (u := fun i j => u (E.encode,i,j)) (fun i j => eu ⟨E,i,j⟩)⟩

end Lemmata.SparseEquilibria.Exchange
