module

public import Lemmata.RollingBallRegret.HiddenCoordinates
public import Mathlib.Tactic

/-! Block atoms in a hidden orthonormal frame. An unrevealed noise direction
protects each atom from a query. A single block signal rewards the terminal
atom while cancelling every preceding atom in that block. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Minimax
open Finset
open scoped RealInnerProductSpace
variable {n k : ℕ}

abbrev Slot (k : ℕ) := Fin k × Fin k
abbrev FrameIndex (k : ℕ) := Fin k ⊕ Slot k

def stamp (j : Slot k) : ℕ := j.1.val*k+j.2.val

noncomputable def decay (j : Slot k) : ℝ := 1-(stamp j:ℝ)/(16*(k:ℝ)^2)

theorem stamp_lt (j : Slot k) : stamp j < k^2 := by
  have hh := Nat.mul_le_mul_right k j.1.isLt
  simp only [Nat.succ_mul] at hh
  dsimp only [stamp]; rw [pow_two]; omega

theorem decay_bounds (j : Slot k) : 15/16 ≤ decay j ∧ decay j ≤ 1 := by
  have hk : 0 < k := Nat.zero_lt_of_lt j.1.isLt
  have ht : (stamp j:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast (stamp_lt j).le
  have den : 0 < 16*(k:ℝ)^2 := by positivity
  have hi : (stamp j:ℝ)/(16*(k:ℝ)^2) ≤ 1/16 := (div_le_iff₀ den).mpr (by linarith)
  unfold decay
  exact ⟨by linarith,sub_le_self _ (by positivity)⟩

theorem decay_gap {i j : Slot k} (h : stamp i < stamp j) :
    (1:ℝ)/(16*(k:ℝ)^2) ≤ decay i-decay j := by
  have hk := Nat.zero_lt_of_lt i.1.isLt
  have h' : (stamp i:ℝ)+1 ≤ stamp j := by exact_mod_cast h
  unfold decay
  field_simp
  linarith

noncomputable def signalPart (U : FrameIndex k → Space n) (b : Fin k) :=
  ∑ z : Fin k, if z ≤ b then U (.inl z) else 0

noncomputable def atom (U : FrameIndex k → Space n) (w : ℝ) (j : Slot k) :=
  (decay j*(w/Real.sqrt k)) • signalPart U j.1 + w • U (.inr j)

noncomputable def cancelled (U : FrameIndex k → Space n) (j : Slot k) :=
  ∑ z : Fin k, if z < j.2 then (decay (j.1,z)) • U (.inr (j.1,z)) else 0

noncomputable def reward (U : FrameIndex k → Space n) (j : Slot k) :=
  U (.inl j.1) - (Real.sqrt k)⁻¹ • cancelled U j

variable (U : FrameIndex k → Space n) (orth : Orthonormal ℝ U)
include orth

theorem signal_coordinate (h : FrameIndex k) (b : Fin k) : ⟪U h,signalPart U b⟫ =
    match h with
    | .inl z => if z ≤ b then 1 else 0
    | .inr _ => 0 := by
  classical
  cases h with
  | inl z =>
    rw [signalPart,inner_sum, Fintype.sum_eq_single z]
    · split_ifs <;> simp_all [orth.norm_eq_one]
    · intro a ha; split_ifs <;> simp [orthonormal_iff_ite.mp orth,Ne.symm ha]
  | inr j => simp [signalPart,inner_sum,apply_ite,orthonormal_iff_ite.mp orth]

theorem cancel_coordinate (h : FrameIndex k) (j : Slot k) : ⟪U h,cancelled U j⟫ =
    match h with
    | .inl _ => 0
    | .inr l => if l.1=j.1 ∧ l.2 < j.2 then decay l else 0 := by
  classical
  cases h with
  | inl z => simp [cancelled,inner_sum,apply_ite,real_inner_smul_right,orthonormal_iff_ite.mp orth]
  | inr l =>
    rcases l with ⟨b,t⟩
    by_cases h : b=j.1
    · subst b
      rw [cancelled,inner_sum,Fintype.sum_eq_single t]
      · split_ifs <;> simp_all [real_inner_smul_right,orth.norm_eq_one]
      · intro a ha; split_ifs <;> simp [real_inner_smul_right,orthonormal_iff_ite.mp orth,Ne.symm ha]
    · simp [cancelled,inner_sum,apply_ite,real_inner_smul_right,orthonormal_iff_ite.mp orth,h]

theorem inner_atom (w : ℝ) (j : Slot k) (h : FrameIndex k) : ⟪U h,atom U w j⟫ =
    match h with
    | .inl b => if b ≤ j.1 then decay j*(w/Real.sqrt k) else 0
    | .inr l => if l=j then w else 0 := by
  cases h with
  | inl b =>
    simp [atom,inner_add_right,real_inner_smul_right,signal_coordinate U orth,orthonormal_iff_ite.mp orth,
      mul_ite]
  | inr l =>
    simp [atom,inner_add_right,real_inner_smul_right,signal_coordinate U orth,orthonormal_iff_ite.mp orth,
      mul_ite]

theorem reward_atom (w : ℝ) (i j : Slot k) : ⟪reward U i,atom U w j⟫ =
    if stamp j < stamp i then 0 else decay j*(w/Real.sqrt k) := by
  have he : ⟪cancelled U i,atom U w j⟫ =
      if j.1=i.1 ∧ j.2 < i.2 then decay j*w else 0 := by
    rcases j with ⟨b,t⟩
    by_cases hb : b=i.1
    · subst b
      rw [cancelled,sum_inner,Fintype.sum_eq_single t]
      · split_ifs <;> simp_all [real_inner_smul_left,inner_atom U orth]
      · intro a ha; split_ifs <;> simp [real_inner_smul_left,inner_atom U orth,ha]
    · rw [cancelled,sum_inner,ite_eq_right (by simp [hb])]
      apply sum_eq_zero; intro z _; split_ifs <;> simp [real_inner_smul_left,inner_atom U orth,Ne.symm hb]
  rw [reward,inner_sub_left,real_inner_smul_left,inner_atom U orth,he]
  by_cases hb : j.1=i.1
  · have eq : stamp j < stamp i ↔ j.2 < i.2 := by simp [stamp,hb]
    simp only [hb,le_refl,ite_true,true_and,eq]
    split_ifs <;> ring
  · by_cases less : j.1 < i.1
    · have h := Nat.mul_le_mul_right k (show j.1.val+1 ≤ i.1.val from less)
      rw [Nat.succ_mul] at h
      have ht : stamp j < stamp i := by dsimp only [stamp]; have := j.2.isLt; omega
      simp [ht,hb,not_le.mpr less]
    · have bigger : i.1 < j.1 := lt_of_le_of_ne (le_of_not_gt less) (Ne.symm hb)
      have h := Nat.mul_le_mul_right k (show i.1.val+1 ≤ j.1.val from bigger)
      rw [Nat.succ_mul] at h
      have ht : ¬stamp j < stamp i := by dsimp only [stamp]; have := i.2.isLt; omega
      simp [ht,hb,bigger.le]

end Lemmata.RollingBallRegret.Minimax
