module

public import Lemmata.RollingBallRegret.Frame
public import Lemmata.RollingBallRegret.PrefixOracle
public import Mathlib.Tactic

/-! A query cannot select an atom past the next unrevealed noise direction
when its projections on the remaining hidden directions are small. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Minimax
open Finset
open scoped RealInnerProductSpace
variable {n k Q : ℕ}

noncomputable def decoyRadius (w : ℝ) (k : ℕ) := (w/Real.sqrt k)/100
noncomputable def tailTolerance (w : ℝ) (k : ℕ) := decoyRadius w k/(100*(k:ℝ)^2)
noncomputable def coordTolerance (w : ℝ) (k : ℕ) := tailTolerance w k/(1+(w/Real.sqrt k)*k+w)

def Clean (F : Labels k Q) (w : ℝ) (i : ℕ) (q : Space (dimension k Q)) : Prop :=
  ∀ h, 2*i < arrival h →
    |unitDirection (horizontal (verticalAxis k Q) q) (coordBlock k Q h (F h))| ≤ coordTolerance w k

private theorem scale_unit (x : Space n) : ‖x‖ • unitDirection x = x := by
  by_cases h : x=0
  · simp [h]
  · simp [unitDirection,smul_smul,h]

theorem Clean.coordinate {F : Labels k Q} {w : ℝ} {i : ℕ} {q : Space (dimension k Q)}
    (clean : Clean F w i q) (h : FrameIndex k) (later : 2*i < arrival h) :
    |⟪q,directionFrame F h⟫| ≤ coordTolerance w k*‖horizontal (verticalAxis k Q) q‖ := by
  let x := horizontal (verticalAxis k Q) q
  rw [← horizontal_inner _ q (perpendicular_frame F h).1]
  change |⟪x,directionFrame F h⟫| ≤ _*‖x‖
  conv_lhs => rw [← scale_unit x,real_inner_smul_left,abs_mul,abs_of_nonneg (norm_nonneg _),block_value]
  exact (mul_le_mul_of_nonneg_left (clean h later) (norm_nonneg x)).trans_eq (mul_comm ..)

private theorem ordered_groups {i j : Slot k} (h : stamp i ≤ stamp j) : i.1 ≤ j.1 := by
  by_contra! less
  have hh := Nat.mul_le_mul_right k (show j.1.val+1 ≤ i.1.val from less)
  rw [Nat.succ_mul] at hh
  dsimp only [stamp] at h; have := j.2.isLt; omega

private theorem signal_tail_bound {F : Labels k Q} {E : ℝ} {i j : Slot k} (hij : stamp i ≤ stamp j)
    {q : Space (dimension k Q)} (clean : ∀ h, 2 * stamp i < arrival h → |⟪q,directionFrame F h⟫| ≤ E) :
    |⟪q,signalPart (directionFrame F) j.1⟫-⟪q,signalPart (directionFrame F) i.1⟫| ≤
      k*(E) := by
  have group := ordered_groups hij
  let bound := E
  have nonneg : 0 ≤ bound := (abs_nonneg _).trans (clean (.inr i) (by simp [arrival]))
  simp only [signalPart,inner_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _ : Fin k, bound := by
         apply sum_le_sum; intro z _
         by_cases hi : z ≤ i.1
         · simp [hi,hi.trans group,nonneg]
         · by_cases hj : z ≤ j.1
           · have hh := Nat.mul_le_mul_right k (show i.1.val+1 ≤ z.val from not_le.mp hi)
             rw [Nat.succ_mul] at hh
             have hz : 2*stamp i < arrival (.inl z) := by dsimp [stamp,arrival]; have := i.2.isLt; omega
             simpa [hi,hj] using clean (.inl z) hz
           · simp [hi,hj,nonneg]
       _ = _ := by simp [bound]

theorem tail_approx_of_coords {F : Labels k Q} {w : ℝ} (hw : 0 < w) {i j : Slot k}
    (hij : stamp i ≤ stamp j) {q : Space (dimension k Q)} {E : ℝ}
    (clean : ∀ h, 2 * stamp i < arrival h → |⟪q,directionFrame F h⟫| ≤ E) :
    let a := w/Real.sqrt k
    |⟪q,atom (directionFrame F) w j⟫ -
      decay j*(a*⟪q,signalPart (directionFrame F) i.1⟫)| ≤
        (1 + a * k + w) * E := by
  let a := w/Real.sqrt k
  let U := directionFrame F
  have hk := Nat.zero_lt_of_lt i.1.isLt
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have E0 : 0 ≤ E := (abs_nonneg _).trans (clean (.inr i) (by simp [arrival]))
  have hs := signal_tail_bound hij clean
  have hv := clean (.inr j) (by dsimp only [arrival]; omega)
  have hd := decay_bounds j
  have d0 : 0 ≤ decay j := by linarith
  have d1 : decay j*a ≤ a := mul_le_of_le_one_left ha hd.2
  have eq : ⟪q,atom U w j⟫-decay j*(a*⟪q,signalPart U i.1⟫) =
      (decay j*a)*(⟪q,signalPart U j.1⟫-⟪q,signalPart U i.1⟫)+w*⟪q,U (.inr j)⟫ := by
    simp only [atom,inner_add_right,real_inner_smul_right,a]; ring
  change |⟪q,atom U w j⟫-decay j*(a*⟪q,signalPart U i.1⟫)| ≤ _
  rw [eq]
  apply (abs_add_le ..).trans
  simp only [abs_mul,abs_of_nonneg d0,abs_of_nonneg ha,abs_of_pos hw]
  have first := mul_le_mul d1 hs (abs_nonneg _) ha
  have second := mul_le_mul_of_nonneg_left hv hw.le
  refine (add_le_add first second).trans ?_
  change a*(k*E)+w*E ≤ _
  linarith

theorem tail_approx {F : Labels k Q} {w : ℝ} (hw : 0 < w) {i j : Slot k}
    (hij : stamp i ≤ stamp j) {q : Space (dimension k Q)} (clean : Clean F w (stamp i) q) :
    let a := w/Real.sqrt k
    |⟪q,atom (directionFrame F) w j⟫ -
      decay j*(a*⟪q,signalPart (directionFrame F) i.1⟫)| ≤
        tailTolerance w k*‖horizontal (verticalAxis k Q) q‖ := by
  apply (tail_approx_of_coords hw hij clean.coordinate).trans_eq
  have hk := Nat.zero_lt_of_lt i.1.isLt
  have he : (1 + w / Real.sqrt k * k + w) * coordTolerance w k = tailTolerance w k := by
    unfold coordTolerance
    field_simp
  rw [← mul_assoc, he]

private theorem prefer_front {R b θ gap A di dj vi vj : ℝ} (hR : 0 < R)
    (margin : 0 < b-θ) (tilt : 2*θ < gap*(b-θ)) (hgap : gap ≤ di-dj)
    (dj0 : 0 ≤ dj) (dj1 : dj ≤ 1) (nearI : |vi-di*A| ≤ θ*R)
    (nearJ : |vj-dj*A| ≤ θ*R) : min (-b*R) vi < vj := by
  by_contra! h
  have imp : dj*A ≤ -(b-θ)*R := by linarith [(abs_le.mp nearJ).1,h.trans (min_le_left ..)]
  have neg : A ≤ 0 := by
    by_contra! pos
    nlinarith only [imp,mul_pos margin hR,mul_nonneg dj0 pos.le]
  have low : A ≤ -(b-θ)*R := (mul_le_mul_of_nonpos_right dj1 neg).trans' (le_of_eq (one_mul A).symm) |>.trans imp
  have pos : 0 ≤ di-dj := by
    by_contra! small
    have := mul_nonpos_of_nonpos_of_nonneg (hgap.trans small.le) margin.le
    have θ0 : 0 ≤ θ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans nearJ) hR
    linarith
  have diff := mul_le_mul_of_nonneg_left low pos
  have cmp := mul_le_mul_of_nonneg_right hgap (mul_nonneg margin.le hR.le)
  nlinarith only [diff,cmp,mul_lt_mul_of_pos_right tilt hR,(abs_le.mp nearI).2,
    (abs_le.mp nearJ).1,h.trans (min_le_right ..)]

theorem future_worse {F : Labels k Q} {w : ℝ} (hw : 0 < w) {i j : Slot k}
    (hij : stamp i < stamp j) {q : Space (dimension k Q)} (clean : Clean F w (stamp i) q)
    (nonzero : 0 < ‖horizontal (verticalAxis k Q) q‖) :
    min (-(decoyRadius w k)*‖horizontal (verticalAxis k Q) q‖) ⟪q,atom (directionFrame F) w i⟫ <
      ⟪q,atom (directionFrame F) w j⟫ := by
  have hk := Nat.zero_lt_of_lt i.1.isLt
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  let b := decoyRadius w k
  let θ := tailTolerance w k
  have bpos : 0 < b := by dsimp [b,decoyRadius]; positivity
  have he : θ*(100*(k:ℝ)^2)=b := div_mul_cancel₀ _ (by positivity)
  have θpos : 0 < θ := by dsimp [θ,tailTolerance,decoyRadius]; positivity
  have hk2 : 1 ≤ (k:ℝ)^2 := by simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hk1 2
  have eq : 2*θ < (1/(16*(k:ℝ)^2))*(b-θ) := by
    rw [one_div,inv_mul_eq_div]
    apply (lt_div_iff₀ (by positivity)).mpr
    nlinarith only [he,mul_le_mul_of_nonneg_left hk2 θpos.le,θpos]
  have pos : 0 < b-θ := by nlinarith only [he,mul_le_mul_of_nonneg_left hk2 θpos.le,θpos]
  exact prefer_front nonzero pos eq (decay_gap hij) (by linarith [(decay_bounds j).1])
    (decay_bounds j).2 (tail_approx hw (j := i) le_rfl clean) (tail_approx hw hij.le clean)

end Lemmata.RollingBallRegret.Minimax
