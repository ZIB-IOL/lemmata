module

public import Lemmata.PolyhedralPPAD.Complexity.Exact.KernelCode
public import Lemmata.SparseEquilibria.FinBits

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Computing orthogonal projection onto a linear image of a kernel

Use two integer kernel projectors. If the rows of L give the homogeneous
constraints and B is the homogeneous letter map, the columns of B times the
first numerator span the desired slice. Its orthogonal complement is the
kernel of their transpose. The code returns a numerator and common denominator.
-/

open Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD Lemmata.PolyhedralPPAD.Exact
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax
open Asm Size
open Matrix PDDec Superstring.BitCode Superstring.BitCode.Poly

variable {r m n : ℕ}

lemma projP_range_complement (M : Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ) :
    projP (LinearMap.ker Mᵀ.mulVecLin) x = x - projP (LinearMap.range M.mulVecLin) x := by
  let K := LinearMap.range M.mulVecLin
  apply projP_eq_of
  · rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_transpose]
    funext j
    have h : M.col j ∈ K := ⟨Pi.single j 1, mulVec_single_one M j⟩
    exact projP_orth x h
  · intro y hy
    rw [sub_sub_cancel]
    obtain ⟨z, hz⟩ := projP_mem K x
    change projP K x ⬝ᵥ y = 0
    rw [← hz, mulVecLin_apply, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose]
    change Mᵀ *ᵥ y = 0 at hy
    rw [hy, zero_dotProduct]

def imageKer (L : Matrix (Fin r) (Fin m) ℤ) (B : Matrix (Fin n) (Fin m) ℤ) :=
  Submodule.map (castMat B).mulVecLin (LinearMap.ker (castMat L).mulVecLin)

theorem range_kerNum (L : Matrix (Fin r) (Fin m) ℤ) (B : Matrix (Fin n) (Fin m) ℤ) :
    LinearMap.range (castMat (B * kerNum L)).mulVecLin = imageKer L B := by
  let K := LinearMap.ker (castMat L).mulVecLin
  let d : ℝ := kerDen L
  have hd : d ≠ 0 := by unfold d; exact_mod_cast (kerNum_spec L).1.ne'
  have he (x : Fin m → ℝ) : (castMat (B * kerNum L)).mulVecLin x =
      (castMat B).mulVecLin (d • projP K x) := by
    have hm : castMat (B * kerNum L) = castMat B * castMat (kerNum L) := Matrix.map_mul
    rw [hm, mulVecLin_apply, ← mulVec_mulVec, (kerNum_spec L).2]
    rfl
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, Submodule.smul_mem K d (projP_mem K x), (he x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨d⁻¹ • x, ?_⟩
    rw [he, map_smul (projP K), (projP_eq_self_iff K x).mpr hx, smul_inv_smul₀ hd x]

/-- Entry of the image projector from the second kernel numerator. -/
theorem imageKer_entry (L : Matrix (Fin r) (Fin m) ℤ) (B : Matrix (Fin n) (Fin m) ℤ)
    (i j : Fin n) :
    let T := (B * kerNum L)ᵀ
    ((if i = j then (kerDen T : ℝ) else 0) - kerNum T i j) =
      (kerDen T : ℝ) * projEntry (imageKer L B) i j := by
  intro T
  have h : castMat T = (castMat (B * kerNum L))ᵀ := rfl
  rw [kerNum_entry, h, projEntry_single, projP_range_complement, range_kerNum,
    Pi.sub_apply, projEntry_single, Pi.single_apply]
  split <;> ring

def imageCols (r m n : ℕ) (A B : Mat) : Mat :=
  flipMat n m (prodM n m m B (kernelMat r m A).1)

def imageDual (r m n : ℕ) (A B : Mat) : Mat × Word :=
  kernelMat m n (imageCols r m n A B)

def imageEntry (p : Mat × Word) (i j : ℕ) : Word :=
  wadd (if decide (i = j) then p.2 else zw) (wneg (PDDec.entry p.1 i j))

lemma rep_imageCols {A B : Mat} {L : Matrix (Fin r) (Fin m) ℤ} {U : Matrix (Fin n) (Fin m) ℤ}
    (hA : PDDec.Rep A L) (hB : PDDec.Rep B U) :
    PDDec.Rep (imageCols r m n A B) (U * kerNum L)ᵀ :=
  rep_flipMat (rep_prod hB (rep_kernelMat hA).1)

theorem imageDual_ok {A B : Mat} {L : Matrix (Fin r) (Fin m) ℤ} {U : Matrix (Fin n) (Fin m) ℤ}
    (hA : PDDec.Rep A L) (hB : PDDec.Rep B U) :
    let p := imageDual r m n A B
    0 < val p.2 ∧ ∀ i j : Fin n, (val (imageEntry p i.val j.val) : ℝ) =
      (val p.2 : ℝ) * projEntry (imageKer L U) i j := by
  intro p
  let T := (U * kerNum L)ᵀ
  have hd : val p.2 = kerDen T := (rep_kernelMat (rep_imageCols hA hB)).2
  have hn : PDDec.Rep p.1 (kerNum T) := (rep_kernelMat (rep_imageCols hA hB)).1
  refine ⟨hd.symm ▸ (kerNum_spec T).1, fun i j => ?_⟩
  rw [imageEntry, val_add, val_neg, hn i j, hd, Int.cast_add, Int.cast_neg, ← sub_eq_add_neg]
  have h : (val (if decide (i.val = j.val) then p.2 else zw) : ℝ) =
      if i = j then (kerDen T : ℝ) else 0 := by
    by_cases hij : i = j
    · simp [hij, hd]
    · simp [Fin.val_inj, hij, zw, PDDec.val]
  rw [h]
  exact imageKer_entry L U i j

section Cost
variable {α : Type} [Coded α] {x y z : α → ℕ} {a b : α → Mat}

@[fun_prop] theorem poly_imageCols (hx : Poly x) (hy : Poly y) (hz : Poly z)
    (ha : Poly a) (hb : Poly b) :
    Poly (fun q => imageCols (x q) (y q) (z q) (a q) (b q)) :=
  poly_flipMat hz hy (poly_prodM hz hy hy hb (fst.comp (poly_kernelMat hx hy ha)))

@[fun_prop] theorem poly_imageDual (hx : Poly x) (hy : Poly y) (hz : Poly z)
    (ha : Poly a) (hb : Poly b) :
    Poly (fun q => imageDual (x q) (y q) (z q) (a q) (b q)) :=
  poly_kernelMat hy hz (poly_imageCols hx hy hz ha hb)

@[fun_prop] theorem poly_imageEntry {p : α → Mat × Word} (hp : Poly p) (hx : Poly x) (hy : Poly y) :
    Poly (fun q => imageEntry (p q) (x q) (y q)) := by
  unfold imageEntry
  fun_prop

end Cost

end Lemmata.SparseEquilibria.Exchange
