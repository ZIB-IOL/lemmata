module

public import Lemmata.RollingBallRegret.HardAtoms
public import Lemmata.RollingBallRegret.Geometry
public import Mathlib.Tactic

/-! Euclidean size, normalization and support gaps of the block construction. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Minimax
open Finset
open scoped RealInnerProductSpace
variable {n k : ℕ} (U : FrameIndex k → Space n) (orth : Orthonormal ℝ U)
include orth

theorem signal_sq (b : Fin k) : ‖signalPart U b‖^2 ≤ k := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => lhs; rw [signalPart]
  rw [sum_inner]
  calc _ ≤ ∑ _ : Fin k, (1:ℝ) := by
         apply sum_le_sum; intro z _; split_ifs with h
         · simp [signal_coordinate U orth,h]
         · simp
       _ = _ := by simp

theorem cancel_sq (j : Slot k) : ‖cancelled U j‖^2 ≤ k := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => lhs; rw [cancelled]
  rw [sum_inner]
  calc _ ≤ ∑ _ : Fin k, (1:ℝ) := by
         apply sum_le_sum; intro z _; split_ifs with h
         · rw [real_inner_smul_left,cancel_coordinate U orth]
           simp only [true_and,ite_eq_left h]
           have hh := decay_bounds (j.1,z)
           nlinarith only [mul_le_mul hh.2 hh.2 (by linarith : 0 ≤ decay (j.1,z)) zero_le_one]
         · simp
       _ = _ := by simp

theorem atom_norm {w : ℝ} (hw : 0 ≤ w) (j : Slot k) : ‖atom U w j‖ ≤ 3*w/2 := by
  have hk := Nat.zero_lt_of_lt j.1.isLt
  have hroot : 0 < Real.sqrt k := by positivity
  have hs : Real.sqrt k ^ 2 = k := Real.sq_sqrt (by positivity)
  have cross := signal_coordinate U orth (.inr j) j.1
  change ⟪U (.inr j),signalPart U j.1⟫=0 at cross
  have cr : ⟪signalPart U j.1,U (.inr j)⟫=0 := (real_inner_comm ..).trans cross
  have hm := signal_sq U orth j.1
  have hd := decay_bounds j
  have d0 : 0 ≤ decay j := by linarith
  have da : (decay j*(w/Real.sqrt k))^2 ≤ (w/Real.sqrt k)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_of_le_one_left (by positivity) hd.2
  have part := mul_le_mul da hm (sq_nonneg _) (sq_nonneg _)
  have eq : (w/Real.sqrt k)^2*(k:ℝ) = w^2 := by rw [div_pow,hs]; field_simp
  rw [eq] at part
  have hn := norm_add_sq_real ((decay j*(w/Real.sqrt k)) • signalPart U j.1) (w • U (.inr j))
  simp only [real_inner_smul_left,real_inner_smul_right,cr,mul_zero,add_zero,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,orth.norm_eq_one,mul_one] at hn
  change ‖atom U w j‖^2 = _ at hn
  nlinarith only [hn,part,hw,sq_nonneg w,sq_nonneg (‖atom U w j‖-3*w/2)]

theorem reward_norm (j : Slot k) : 1 ≤ ‖reward U j‖ ∧ ‖reward U j‖ ≤ Real.sqrt 2 := by
  have hk := Nat.zero_lt_of_lt j.1.isLt
  have hs : Real.sqrt k ^ 2 = k := Real.sq_sqrt (by positivity)
  have hh := cancel_sq U orth j
  have cross := cancel_coordinate U orth (.inl j.1) j
  change ⟪U (.inl j.1),cancelled U j⟫=0 at cross
  have hn := norm_sub_sq_real (U (.inl j.1)) ((Real.sqrt k)⁻¹ • cancelled U j)
  simp only [real_inner_smul_right,cross,mul_zero,sub_zero,norm_smul,Real.norm_eq_abs,
    orth.norm_eq_one,one_pow,mul_pow,sq_abs,inv_pow,hs] at hn
  change ‖reward U j‖^2 = _ at hn
  have hsq : (k:ℝ)⁻¹*‖cancelled U j‖^2 ≤ 1 :=
    (inv_mul_le_iff₀ (by exact_mod_cast hk)).mpr (by simpa using hh)
  have hn0 := norm_nonneg (reward U j)
  constructor
  · nlinarith only [hn,hn0,mul_nonneg (by positivity : 0 ≤ (k:ℝ)⁻¹) (sq_nonneg ‖cancelled U j‖)]
  · exact (Real.le_sqrt hn0 (by norm_num)).mpr (by linarith)

noncomputable def baseLoss (U : FrameIndex k → Space n) (i : Slot k) :=
  -unitDirection (reward U i)

theorem baseLoss_norm (i : Slot k) : ‖baseLoss U i‖ = 1 := by
  rw [baseLoss,norm_neg,norm_unitDirection]
  exact norm_ne_zero_iff.mp (by linarith [(reward_norm U orth i).1])

theorem baseLoss_atom (w : ℝ) (i j : Slot k) :
    ⟪baseLoss U i,atom U w j⟫ =
      if stamp j < stamp i then 0 else -(decay j*(w/Real.sqrt k))/‖reward U i‖ := by
  rw [baseLoss,inner_neg_left,unitDirection,real_inner_smul_left,reward_atom U orth]
  split_ifs <;> ring

end Lemmata.RollingBallRegret.Minimax
