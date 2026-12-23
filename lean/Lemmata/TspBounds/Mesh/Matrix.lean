module

public import Lemmata.TspBounds.Mesh.Disc

@[expose] public section

namespace Lemmata.TspBounds

/-! Composition and changes of coordinates for binary matrices. -/
noncomputable section
namespace Mesh
open Finset TspCount
open TspWeighted (Vec Mat applyM)

def times (M N : Mat) : Mat := fun i j => ∑ k, M i k * N k j
infixr:75 " ⊡ " => Mesh.times

def Bounded (M : Mat) (b : ℝ) : Prop :=
  ∀ x : Vec, TspWeighted.sq (applyM M x) ≤ b^2 * TspWeighted.sq x

lemma action (M N : Mat) (x : Vec) :
    applyM (M ⊡ N) x = applyM M (applyM N x) := by
  funext i; simp only [applyM,times,Fintype.sum_bool]; ring

lemma assoc (M N P : Mat) :
    (M ⊡ N) ⊡ P = M ⊡ N ⊡ P := by
  funext i j; simp only [times,Fintype.sum_bool]; ring

lemma Bounded.mul {M N : Mat} {a b : ℝ} (h : Bounded M a) (g : Bounded N b) :
    Bounded (M ⊡ N) (a*b) := by
  intro x
  rw [action,mul_pow,mul_assoc]
  exact (h _).trans (mul_le_mul_of_nonneg_left (g _) (sq_nonneg _))

def D (a : ℝ) : Mat := fun i j => if i = j then (1+a)/2 else (1-a)/2

lemma D_symm (a : ℝ) (i j) : D a i j = D a j i := by simp [D,eq_comm]

lemma D_mul (a b : ℝ) : D a ⊡ D b = D (a*b) := by
  funext i j; cases i <;> cases j <;> simp [times,D] <;> ring

lemma D_cancel (a b : ℝ) (h : a*b = 1) (M : Mat) :
    D a ⊡ D b ⊡ M = M := by
  rw [← assoc,D_mul,h]
  funext i j; cases i <;> norm_num [times,D]

lemma pairing (a b : ℝ) (h : a*b = 1) (i j : Bool) :
    (∑ k, D a i k * D b k j) = if i = j then 1 else 0 := by
  change (D a ⊡ D b) i j = _
  rw [D_mul,h]; split <;> simp_all [D]

def liftM (v q : ℝ) : Mat :=
  fun i j => if i = j then
    if i then center + slope*v - (offset + tilt*v)
    else center + slope*v + (offset + tilt*v)
  else U*q

lemma Disc.rev {l r : ℝ} (h : Disc l r) : Disc r l := by
  intro x hx
  obtain ⟨hl,hd⟩ := h x hx
  have hh : 0 < bottom l r x := by
    apply pos_of_mul_pos_right _ hl.le
    unfold det at hd
    nlinarith only [hd,sq_nonneg (cross l r x)]
  constructor
  · -- The top entry of the other Gram matrix is positive by the trace and determinant.
    have he : top l x + bottom l r x = top r x + bottom r l x := by
      unfold top bottom; ring
    have hu : det l r x = det r l x := by unfold det top bottom cross; ring
    rw [hu] at hd
    unfold det at hd
    by_contra! hle
    have hp : 0 < bottom r l x := by linarith
    nlinarith only [hd,sq_nonneg (cross r l x),mul_nonpos_of_nonpos_of_nonneg hle hp.le]
  · convert hd using 1
    unfold det top bottom cross; ring

set_option maxHeartbeats 1500000 in
lemma weighted {l r : ℝ} (hd : Disc l r) {q v : ℝ}
    (hq : 0 ≤ q) (hs : q^2+v^2=1) :
    Bounded (D l ⊡ liftM v q ⊡ D r) C := by
  intro x
  have h := disc_estimate hd hq hs (x false+x true) (x false-x true)
  simp [TspWeighted.sq,applyM,times,D,liftM]
  linear_combination h/2

end Mesh
