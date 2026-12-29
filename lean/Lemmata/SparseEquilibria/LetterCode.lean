module

public import Lemmata.SparseEquilibria.SliceCode

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Letter projection from two dense rational tables

The row table may repeat equations or contain zero rows. The only required
semantics are its kernel and the action of the homogeneous letter map.
Clearing denominators acts by a positive scalar on each matrix separately.
-/

open Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD Lemmata.PolyhedralPPAD.Exact
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax
open Asm Size
open Matrix PDDec PaperMembership Complexity Superstring.BitCode Superstring.BitCode.Poly

variable {r m n : ℕ} {α : Type} [Coded α]

def clearMat (m n : ℕ) (xs : List QEnt) : Mat :=
  table m n fun i j => clearW xs (i*n+j)

lemma rep_clearMat (m n : ℕ) (xs : List QEnt) :
    PDDec.Rep (clearMat m n xs) (liftZ m n xs) := by
  intro i j
  rw [clearMat, entry_table _ i.isLt j.isLt]
  rfl

@[fun_prop] theorem poly_clearMat {s t : α → ℕ} {z : α → List QEnt}
    (hs : Poly s) (ht : Poly t) (hz : Poly z) :
    Poly (fun q => clearMat (s q) (t q) (z q)) :=
  poly_table (f := fun q i j => clearW (z q) (i * t q + j)) hs ht (by fun_prop)

/-- The integer matrix acts by the common denominator times the rational one. -/
lemma clearMat_mulVec {xs : List QEnt} {M : Matrix (Fin r) (Fin m) ℚ}
    (hx : QTable xs M) (x : Fin m → ℝ) :
    castMat (liftZ r m xs) *ᵥ x = (den xs : ℝ) • (M.map Rat.cast *ᵥ x) := by
  rw [← smul_mulVec]
  congr 1
  ext i j
  exact liftZ_scale hx i j

def letterProject (r m n : ℕ) (xs ys : List QEnt) :=
  imageDual r m n (clearMat r m xs) (clearMat n m ys)

@[fun_prop] theorem poly_letterProject {a b c : α → ℕ} {x y : α → List QEnt}
    (ha : Poly a) (hb : Poly b) (hc : Poly c) (hx : Poly x) (hy : Poly y) :
    Poly (fun p => letterProject (a p) (b p) (c p) (x p) (y p)) :=
  poly_imageDual ha hb hc (poly_clearMat ha hb hx) (poly_clearMat hc hb hy)

lemma projEntry_reindex {Λ : Type} [Fintype Λ] (e : Λ ≃ Fin n)
    (K : Submodule ℝ (Fin n → ℝ)) (U : Submodule ℝ (Λ → ℝ))
    (h : ∀ x : Fin n → ℝ, x ∈ K ↔ x ∘ e ∈ U) (i j : Λ) :
    projEntry K (e i) (e j) = projEntry U i j := by
  have hp (x : Fin n → ℝ) : projP U (x ∘ e) = projP K x ∘ e := by
    refine projP_eq_of ((h _).mp (projP_mem K x)) ?_
    intro z hz
    have hk : z ∘ e.symm ∈ K := (h _).mpr (by simpa [Function.comp_def] using hz)
    have he := projP_orth x hk
    unfold dotProduct at he ⊢
    rw [← e.sum_comp] at he
    simpa [Function.comp_def] using he
  rw [projEntry_single, projEntry_single]
  have hs : (Pi.single (M := fun _ => ℝ) (e j) 1) ∘ e = Pi.single j 1 := by
    funext a
    by_cases h : a = j <;> simp [h]
  rw [← hs, hp]
  rfl

section Slice
variable {V Λ : Type} [Fintype V] [Fintype Λ] {rs : List (SRow V)}
    (P : LetterMap rs Λ) (v : Option V ≃ Fin m) (e : Λ ≃ Fin n)
    {xs ys : List QEnt} {L : Matrix (Fin r) (Fin m) ℚ} {B : Matrix (Fin n) (Fin m) ℚ}

/-- Semantics of the two matrices in the chosen coordinate orders. -/
def LetterTables (L : Matrix (Fin r) (Fin m) ℚ) (B : Matrix (Fin n) (Fin m) ℚ) : Prop :=
  (∀ x : Fin m → ℝ, L.map Rat.cast *ᵥ x = 0 ↔ x ∘ v ∈ dotKer (homRows rs)) ∧
  ∀ x : Fin m → ℝ, (B.map Rat.cast *ᵥ x) ∘ e = homP P (x ∘ v)

lemma imageKer_slice (hx : QTable xs L) (hy : QTable ys B) (ht : LetterTables P v e L B)
    {z : V → ℝ} (hz : z ∈ eqSet rs) (x : Fin n → ℝ) :
    x ∈ imageKer (liftZ r m xs) (liftZ n m ys) ↔ x ∘ e ∈ P.sliceE := by
  have dx : (den xs : ℝ) ≠ 0 := by exact_mod_cast (den_pos hx.2.1).ne'
  have dy : (den ys : ℝ) ≠ 0 := by exact_mod_cast (den_pos hy.2.1).ne'
  let K := dotKer (homRows rs)
  have he (y : Fin m → ℝ) :
      y ∈ LinearMap.ker (castMat (liftZ r m xs)).mulVecLin ↔ y ∘ v ∈ K := by
    rw [LinearMap.mem_ker, mulVecLin_apply, clearMat_mulVec hx, smul_eq_zero, or_iff_right dx]
    exact ht.1 y
  have hb (y : Fin m → ℝ) :
      (castMat (liftZ n m ys)).mulVecLin y ∘ e = (den ys : ℝ) • homP P (y ∘ v) := by
    rw [mulVecLin_apply, clearMat_mulVec hy, ← ht.2]
    rfl
  rw [sliceE_eq_map P hz]
  constructor
  · rintro ⟨y, h, rfl⟩
    exact ⟨_, Submodule.smul_mem K (den ys : ℝ) ((he y).mp h), by rw [map_smul, hb]⟩
  · rintro ⟨y, h, hxy⟩
    let u : Fin m → ℝ := ((den ys : ℝ)⁻¹ • y) ∘ v.symm
    have hu : u ∘ v = (den ys : ℝ)⁻¹ • y := by funext a; simp [u]
    refine ⟨u, (he u).mpr (by rw [hu]; exact Submodule.smul_mem K _ h), ?_⟩
    apply e.surjective.injective_comp_right
    dsimp only
    rw [hb, hu, map_smul, smul_inv_smul₀ dy, hxy]

/-- Every entry of the actual one-letter projector with one positive denominator. -/
theorem letterProject_ok (hx : QTable xs L) (hy : QTable ys B) (ht : LetterTables P v e L B)
    {z : V → ℝ} (hz : z ∈ eqSet rs) :
    let p := letterProject r m n xs ys
    0 < val p.2 ∧ ∀ i j : Λ, (val (imageEntry p (e i).val (e j).val) : ℝ) =
      (val p.2 : ℝ) * projEntry P.sliceE i j := by
  obtain ⟨hd, hp⟩ := imageDual_ok (rep_clearMat r m xs) (rep_clearMat n m ys)
  exact ⟨hd, fun i j => (hp (e i) (e j)).trans (congrArg _ (projEntry_reindex e _ _
    (imageKer_slice P v e hx hy ht hz) i j))⟩

end Slice

end Lemmata.SparseEquilibria.Exchange
