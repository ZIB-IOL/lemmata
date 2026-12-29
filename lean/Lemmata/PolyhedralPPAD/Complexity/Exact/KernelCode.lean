module

public import Lemmata.PolyhedralPPAD.Complexity.Exact.Projection
public import Lemmata.PolyhedralPPAD.Complexity.PDDecMat

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Exact kernel projection on the bit-stack machine

At the last nonzero characteristic coefficient, the integer recurrence from the
membership decoder gives a positive multiple of the orthogonal kernel projector.
We retain that factor as a common denominator. This works also for singular
systems and requires no choice of independent rows.
-/

open Finset
open scoped Classical
noncomputable section
namespace Lemmata.PolyhedralPPAD.Exact
open Matrix Recurrence PDDec Superstring.BitCode Superstring.BitCode.Poly

variable {m n : ℕ}

/-- The residual of the recurrence lies in the row span, for every step. -/
lemma recurrence_orth (L : Matrix (Fin m) (Fin n) ℝ) (s : ℕ) (x y : Fin n → ℝ)
    (hy : L *ᵥ y = 0) :
    (a (Lᴴ * L) s • x - P (Lᴴ * L) s *ᵥ x) ⬝ᵥ y = 0 := by
  cases s with
  | zero => simp [a, P]
  | succ k =>
    have e := congrArg (fun M => M *ᵥ x) (P_step (Lᴴ * L) k)
    simp only [sub_mulVec, smul_mulVec, one_mulVec] at e
    rw [e, P_comm, ← mulVec_mulVec, ← mulVec_mulVec, smul_dotProduct, dotProduct_comm,
      dotProduct_mulVec, conjTranspose_eq_transpose_of_trivial, vecMul_transpose, hy,
      zero_dotProduct, smul_zero]

def lastGram (M : Matrix (Fin n) (Fin n) ℤ) := Nat.findGreatest (fun k => aZ M k ≠ 0) n

def kerNum (L : Matrix (Fin m) (Fin n) ℤ) := PZ (Lᵀ * L) (lastGram (Lᵀ * L))

def kerDen (L : Matrix (Fin m) (Fin n) ℤ) := aZ (Lᵀ * L) (lastGram (Lᵀ * L))

def castMat (L : Matrix (Fin m) (Fin n) ℤ) := L.map (Int.castRingHom ℝ)

/-- The normalized terminal matrix acts as the true orthogonal projector. -/
theorem kerNum_spec (L : Matrix (Fin m) (Fin n) ℤ) :
    0 < kerDen L ∧ ∀ x : Fin n → ℝ, castMat (kerNum L) *ᵥ x =
      (kerDen L : ℝ) • projP (LinearMap.ker (castMat L).mulVecLin) x := by
  let G := Lᵀ * L
  let s := lastGram G
  let R := castMat L
  have hc : ∀ k, (aZ G k : ℝ) = a (Rᴴ * R) k := fun k => by rw [cast_aZ, cast_gram]; rfl
  have hn : aZ G s ≠ 0 :=
    Nat.findGreatest_spec (P := fun k => aZ G k ≠ 0) (Nat.zero_le _) (by simp [aZ])
  have hm : ∀ k, s < k → k ≤ Fintype.card (Fin n) → a (Rᴴ * R) k = 0 := by
    intro k h1 h2
    rw [Fintype.card_fin] at h2
    rw [← hc]
    exact_mod_cast not_not.mp (Nat.findGreatest_is_greatest (P := fun k => aZ G k ≠ 0) h1 h2)
  have hn' : a (Rᴴ * R) s ≠ 0 := by rw [← hc]; exact_mod_cast hn
  obtain ⟨hp, hk⟩ := last_kernel R hn' hm
  constructor
  · rw [← hc] at hp
    exact_mod_cast hp
  intro x
  have hv : castMat (kerNum L) = P (Rᴴ * R) s := by
    unfold castMat kerNum
    rw [cast_PZ, cast_gram]
    rfl
  rw [hv, ← map_smul]
  change _ = projP (LinearMap.ker R.mulVecLin) ((aZ G s : ℝ) • x)
  rw [hc]
  symm
  apply projP_eq_of
  · rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, hk, zero_mulVec]
  · exact fun y hy => recurrence_orth R s x y hy

lemma projEntry_single {ι : Type} [Fintype ι] [DecidableEq ι] (K : Submodule ℝ (ι → ℝ)) (i j : ι) :
    projEntry K i j = projP K (Pi.single j 1) i := by
  apply congrArg (fun x => projP K x i)
  funext k
  by_cases h : k = j <;> simp [h]

lemma kerNum_entry (L : Matrix (Fin m) (Fin n) ℤ) (i j : Fin n) :
    ((kerNum L i j : ℤ) : ℝ) = (kerDen L : ℝ) *
      projEntry (LinearMap.ker (castMat L).mulVecLin) i j := by
  have h := (kerNum_spec L).2 (Pi.single j 1)
  rw [mulVec_single_one] at h
  rw [projEntry_single]
  exact congrFun h i

/-! ### Programs on integer matrices -/

def flipMat (m n : ℕ) (A : Mat) : Mat :=
  table n m fun j i => PDDec.entry A i j

def gramMat (m n : ℕ) (A : Mat) := prodM n m n (flipMat m n A) A

def lastCode (n : ℕ) (G : Mat) := PDDec.choose n fun i => wnz (coeff n G i)

def kernelMat (m n : ℕ) (A : Mat) : Mat × Word :=
  let G := gramMat m n A
  (terminal n G, coeff n G (lastCode n G))

lemma rep_flipMat {A : Mat} {L : Matrix (Fin m) (Fin n) ℤ} (h : PDDec.Rep A L) :
    PDDec.Rep (flipMat m n A) Lᵀ := by
  intro i j
  rw [flipMat, entry_table _ i.isLt j.isLt]
  exact h j i

lemma lastCode_eq {A : Mat} {G : Matrix (Fin n) (Fin n) ℤ} (h : PDDec.Rep A G) :
    lastCode n A = lastGram G :=
  choose_eq _ _ (by intro i _; rw [wnz_iff, val_coeff h])

theorem rep_kernelMat {A : Mat} {L : Matrix (Fin m) (Fin n) ℤ} (h : PDDec.Rep A L) :
    PDDec.Rep (kernelMat m n A).1 (kerNum L) ∧ val (kernelMat m n A).2 = kerDen L := by
  have hg : PDDec.Rep (gramMat m n A) (Lᵀ * L) := rep_prod (rep_flipMat h) h
  change PDDec.Rep (calcP n (gramMat m n A) (lastCode n (gramMat m n A))) _ ∧
    val (coeff n (gramMat m n A) (lastCode n (gramMat m n A))) = _
  rw [lastCode_eq hg]
  exact ⟨rep_calcP hg _, val_coeff hg _⟩

variable {α : Type} [Coded α] {r c : α → ℕ} {B : α → Mat}

@[fun_prop] theorem poly_flipMat (hr : Poly r) (hc : Poly c) (hb : Poly B) :
    Poly (fun p => flipMat (r p) (c p) (B p)) :=
  poly_table (f := fun p j i => PDDec.entry (B p) i j) hc hr (by fun_prop)

@[fun_prop] theorem poly_gramMat (hr : Poly r) (hc : Poly c) (hb : Poly B) :
    Poly (fun p => gramMat (r p) (c p) (B p)) :=
  poly_prodM hc hr hc (poly_flipMat hr hc hb) hb

@[fun_prop] theorem poly_lastCode (hc : Poly c) (hb : Poly B) :
    Poly (fun p => lastCode (c p) (B p)) :=
  poly_choose (f := fun p i => wnz (coeff (c p) (B p) i)) hc (by fun_prop)

@[fun_prop] theorem poly_kernelMat (hr : Poly r) (hc : Poly c) (hb : Poly B) :
    Poly (fun p => kernelMat (r p) (c p) (B p)) := by
  have hg := poly_gramMat hr hc hb
  exact (poly_terminal hc hg).pair (poly_coeff hc hg (poly_lastCode hc hg))

end Lemmata.PolyhedralPPAD.Exact
