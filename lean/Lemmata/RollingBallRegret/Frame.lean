module

public import Lemmata.RollingBallRegret.HardNorms
public import Lemmata.RollingBallRegret.FlatHull
public import Mathlib.Tactic

/-! A finite independent frame with private coordinate blocks for every
signal and noise vector, and two distinguished public axes. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Minimax
open Finset
open scoped RealInnerProductSpace
variable {k Q : ℕ}

abbrev Labels (k Q : ℕ) := FrameIndex k → Fin Q
abbrev Coordinate (k Q : ℕ) := Unit ⊕ Unit ⊕ (FrameIndex k × Fin Q)
abbrev dimension (k Q : ℕ) := Fintype.card (Coordinate k Q)

noncomputable def axisVector (i : Coordinate k Q) : Space (dimension k Q) :=
  EuclideanSpace.single (Fintype.equivFin _ i) 1

theorem axisVector_orth (k Q : ℕ) : Orthonormal ℝ (@axisVector k Q) :=
  (EuclideanSpace.orthonormal_single (ι := Fin (dimension k Q)) (𝕜 := ℝ)).comp _
    (Fintype.equivFin (Coordinate k Q)).injective

noncomputable def anchorAxis (k Q : ℕ) := axisVector (k := k) (Q := Q) (.inl ())
noncomputable def verticalAxis (k Q : ℕ) := axisVector (k := k) (Q := Q) (.inr (.inl ()))

noncomputable def directionFrame (F : Labels k Q) (h : FrameIndex k) := axisVector (.inr (.inr (h,F h)))

theorem directionFrame_orth (F : Labels k Q) : Orthonormal ℝ (directionFrame F) :=
  (axisVector_orth k Q).comp (fun h => .inr (.inr (h,F h))) (by intro i j h; simpa using congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj h)))

noncomputable def coordBlock (k Q : ℕ) (h : FrameIndex k) : Fin Q ↪ Fin (dimension k Q) where
  toFun z := Fintype.equivFin _ (.inr (.inr (h,z)))
  inj' := by intro i j h; simpa using h

theorem norm_anchorAxis (k Q : ℕ) : ‖anchorAxis k Q‖=1 := (axisVector_orth k Q).norm_eq_one _
theorem norm_verticalAxis (k Q : ℕ) : ‖verticalAxis k Q‖=1 := (axisVector_orth k Q).norm_eq_one _
theorem perpendicular_axes (k Q : ℕ) : ⟪verticalAxis k Q,anchorAxis k Q⟫=0 :=
  (axisVector_orth k Q).inner_eq_zero (by simp : (Sum.inr (.inl ()) : Coordinate k Q) ≠ .inl ())
theorem perpendicular_frame (F : Labels k Q) (h : FrameIndex k) :
    ⟪verticalAxis k Q,directionFrame F h⟫=0 ∧ ⟪anchorAxis k Q,directionFrame F h⟫=0 :=
  ⟨(axisVector_orth k Q).inner_eq_zero (by simp : (Sum.inr (.inl ()) : Coordinate k Q) ≠ .inr (.inr (h,F h))),
    (axisVector_orth k Q).inner_eq_zero (by simp : (Sum.inl () : Coordinate k Q) ≠ .inr (.inr (h,F h)))⟩

theorem block_value (F : Labels k Q) (h : FrameIndex k) (q : Space (dimension k Q)) :
    ⟪q,directionFrame F h⟫ = q (coordBlock k Q h (F h)) := by
  simp [directionFrame,axisVector,coordBlock,EuclideanSpace.inner_single_right]

theorem atom_flat {n : ℕ} (U : FrameIndex k → Space n) (v : Space n)
    (perp : ∀ h, ⟪v,U h⟫=0) (w : ℝ) (j : Slot k) : ⟪v,atom U w j⟫=0 := by
  simp [atom,signalPart,inner_add_right,real_inner_smul_right,inner_sum,apply_ite,perp]

theorem loss_flat {n : ℕ} (U : FrameIndex k → Space n) (v : Space n)
    (perp : ∀ h, ⟪v,U h⟫=0) (j : Slot k) : ⟪v,baseLoss U j⟫=0 := by
  simp [baseLoss,reward,cancelled,unitDirection,inner_neg_right,real_inner_smul_right,
    inner_sub_right,inner_sum,apply_ite,perp]

def arrival : FrameIndex k → ℕ
  | .inl b => 2*(b.val*k)
  | .inr j => 2*stamp j+1

def Agree (F F' : Labels k Q) (cut : ℕ) : Prop := ∀ h, arrival h ≤ cut → F h = F' h

theorem Agree.mono {F F' : Labels k Q} {a b : ℕ} (h : Agree F F' b) (le : a ≤ b) : Agree F F' a :=
  fun i hi => h i (hi.trans le)

theorem agree_atom {F F' : Labels k Q} (j : Slot k) (h : Agree F F' (2*stamp j+1)) (w : ℝ) :
    atom (directionFrame F) w j = atom (directionFrame F') w j := by
  have eq (z : Fin k) (hz : z ≤ j.1) : directionFrame F (.inl z) = directionFrame F' (.inl z) := by
    have hh := Nat.mul_le_mul_right k (show z.val ≤ j.1.val from hz)
    unfold directionFrame; rw [h _ (by dsimp [arrival,stamp]; omega)]
  have vv : directionFrame F (.inr j) = directionFrame F' (.inr j) := by
    unfold directionFrame; rw [h _ le_rfl]
  simp only [atom,vv,signalPart]
  congr 2
  exact sum_congr rfl fun z _ => by split_ifs with hz; exact eq z hz; rfl

theorem agree_loss {F F' : Labels k Q} (j : Slot k) (h : Agree F F' (2*stamp j)) :
    baseLoss (directionFrame F) j = baseLoss (directionFrame F') j := by
  have sig : directionFrame F (.inl j.1) = directionFrame F' (.inl j.1) := by
    unfold directionFrame; rw [h _ (by dsimp [arrival,stamp]; omega)]
  have eq (z : Fin k) (hz : z < j.2) : directionFrame F (.inr (j.1,z)) = directionFrame F' (.inr (j.1,z)) := by
    unfold directionFrame; rw [h _ (by dsimp [arrival,stamp]; have : z.val < j.2.val := hz; omega)]
  have ce : cancelled (directionFrame F) j = cancelled (directionFrame F') j := by
    unfold cancelled; exact sum_congr rfl fun z _ => by split_ifs with hz; rw [eq z hz]; rfl
  simp only [baseLoss,reward,sig,ce]

end Lemmata.RollingBallRegret.Minimax
