module

public import Lemmata.RollingBallRegret.Known.Simulation
public import Mathlib.Tactic

/-! The vertical tilt pays for the rolling ball. Shrinking both the
public generators and the spindle tolerance with the tilt keeps their total
cost below five percent of the unnormalized signal gain. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Known.Setup
open Minimax Real
open scoped Classical RealInnerProductSpace
variable {k Q T m : ℕ} {D r L : ℝ} {kind : PublicSet} (P : Setup k D r kind) (F : Labels k Q)

def direction (s : ℕ) :=
  P.ε • baseLoss (directionFrame F) (slotAt P.hk s) + verticalAxis k Q

theorem norm_direction (s : ℕ) : ‖P.direction F s‖ = √(1 + P.ε ^ 2) :=
  tilted_norm _ _ _ (baseLoss_norm _ (directionFrame_orth F) _) (norm_verticalAxis ..)
    ((real_inner_comm ..).trans (loss_flat _ _ (fun h => (perpendicular_frame F h).1) _))

theorem norm_le (s : ℕ) : ‖P.direction F s‖ ≤ 1 + P.ε ^ 2 / 2 ∧ ‖P.direction F s‖ ≤ 2 := by
  rw [P.norm_direction F]
  have hs := sq_sqrt (by positivity : 0 ≤ 1 + P.ε ^ 2)
  have he := pow_le_pow_left₀ P.pos.le P.small 2
  constructor <;> nlinarith [sq_nonneg (√(1 + P.ε ^ 2) - 1)]

def comparator := lastAtom F P.w P.hk - r • verticalAxis k Q

theorem mem_comparator : P.comparator F ∈ (P.body F (k*k)).carrier := by
  have hh : lastAtom F P.w P.hk ∈ P.points F (k*k) :=
    (P.mem_points F).mpr (.inr (.inr (.inr ⟨k*k-1, by have := Nat.mul_pos P.hk P.hk; omega, rfl⟩)))
  exact ⟨_,Spindle.subset hh,-(r • verticalAxis k Q),
    by simp [Metric.mem_closedBall,norm_smul,norm_verticalAxis,abs_of_nonneg P.hr],(sub_eq_add_neg ..).symm⟩

theorem gain {s : ℕ} (hs : s < k*k) :
    ⟪P.direction F s,P.comparator F⟫ ≤ -(3/5)*(P.ε*P.a) - r := by
  have h := comparator_gain F P.hk P.w_pos.le hs
  have hf : ⟪verticalAxis k Q,lastAtom F P.w P.hk⟫ = 0 :=
    atom_flat _ _ (fun h => (perpendicular_frame F h).1) _ _
  have hp := loss_flat _ _ (fun h => (perpendicular_frame F h).1) (slotAt P.hk s)
  rw [direction, comparator, inner_sub_right, inner_add_left, real_inner_smul_left, hf,
    real_inner_smul_right, inner_add_left, real_inner_smul_left,
    real_inner_comm (verticalAxis k Q) (baseLoss _ _), hp, real_inner_self_eq_norm_sq,
    norm_verticalAxis]
  unfold a
  linarith only [mul_le_mul_of_nonneg_left h P.pos.le]

theorem play_bound {s c : ℕ} (hs : s < k*k) {bad : ℝ}
    (cut : c = s ∧ bad = 0 ∨ bad = 1)
    {x : Space (dimension k Q)} (hx : x ∈ (P.body F c).carrier) :
    ⟪-P.direction F s,x⟫ ≤ 2*P.β + P.ε*(4*P.w*bad) + (P.δ+r)*‖P.direction F s‖ := by
  rw [← norm_neg (P.direction F s)]
  apply (P.data F c).reward_le P.width P.hr _ hx
  intro y hy
  have hb : 0 ≤ bad := by rcases cut with h|h <;> linarith
  have hpos := P.pos
  have hw := P.w_pos
  have hβ := P.beta_pos
  have hax : ⟪P.direction F s,anchorAxis k Q⟫ = 0 := by
    rw [direction, inner_add_left, real_inner_smul_left, perpendicular_axes,
      real_inner_comm (anchorAxis k Q) (baseLoss _ _),
      loss_flat _ _ (fun h => (perpendicular_frame F h).2)]
    ring
  rcases (P.mem_points F).mp hy with h | rfl | rfl | ⟨j,hj,rfl⟩
  · apply (real_inner_le_norm ..).trans
    rw [norm_neg]
    exact (mul_le_mul (P.norm_le F s).2 (kind.bound P.beta_pos.le h) (norm_nonneg _) (by norm_num)).trans
      (le_add_of_nonneg_right (by positivity))
  · rw [inner_neg_left,real_inner_smul_right,hax,mul_zero,neg_zero]; positivity
  · rw [inner_neg_left,inner_neg_right,real_inner_smul_right,hax]; simp; positivity
  rw [inner_neg_left, direction, inner_add_left, real_inner_smul_left,
    atom_flat _ _ (fun h => (perpendicular_frame F h).1), add_zero]
  rcases cut with ⟨rfl,rfl⟩ | rfl
  · rw [baseLoss_atom _ (directionFrame_orth F),stamp_slot P.hk hs,
      stamp_slot P.hk (hj.trans hs),ite_eq_left hj]
    linarith
  have hh := (abs_real_inner_le_norm (baseLoss (directionFrame F) (slotAt P.hk s))
    (atom (directionFrame F) P.w (slotAt P.hk j))).trans (by
      rw [baseLoss_norm _ (directionFrame_orth F),one_mul]
      exact atom_norm _ (directionFrame_orth F) hw.le _ : _ ≤ 3 * P.w / 2)
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hh).1 hpos.le, mul_pos hpos hw, hβ]

theorem round_payoff (A : Strategy (Space (dimension k Q)) m) (hL : 0 ≤ L)
    (t : ℕ) (ht : t < T) (fits : (T-1)*m < k*k)
    (feasible : ∀ c, (P.game F hL m T c).play A t ∈ (P.body F c).carrier) :
    let e := P.game F hL m T (k*k)
    let bad : ℝ := if ProbesSmall (P.normal L A) P.η T F then 0 else 1
    (L/√(1+P.ε^2))*(P.ε*((55/100)*P.a-4*P.w*bad)-r*P.ε^2/2) ≤
      ⟪e.gradient t,e.play A t-P.comparator F⟫ := by
  let e (c) := P.game F hL m T c
  let x := (e (k*k)).play A t
  let bad : ℝ := if ProbesSmall (P.normal L A) P.η T F then 0 else 1
  have tm := (Nat.mul_le_mul_right m (show t ≤ T-1 by omega)).trans_lt fits
  have hb : ⟪-P.direction F (t*m),x⟫ ≤ 2*P.β + P.ε*(4*P.w*bad) +
      (P.δ+r)*‖P.direction F (t*m)‖ := by
    by_cases ok : ProbesSmall (P.normal L A) P.η T F
    · have eq := (P.play F hL A ok t ht (k*k) tm.le le_rfl).trans
        (P.play F hL A ok t ht (t*m) le_rfl tm.le).symm
      have hx : x ∈ (P.body F (t*m)).carrier := by
        change (P.game F hL m T (k*k)).play A t ∈ _
        rw [eq]
        exact feasible (t*m)
      exact P.play_bound F tm (.inl ⟨rfl,ite_eq_left ok⟩) hx
    exact P.play_bound F tm (.inr (ite_eq_right ok)) (feasible (k*k))
  rw [inner_neg_left] at hb
  change _ ≤ ⟪(L/√(1+P.ε^2)) • P.direction F (t*m),x-P.comparator F⟫
  rw [real_inner_smul_left, inner_sub_right]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ht' := P.norm_le F (t*m)
  have he : P.β = P.ε * P.a / 100 := rfl
  change P.ε * (55/100*P.a - 4*P.w*bad) - _ ≤ _
  linarith only [hb, P.gain F tm, he, P.beta_pos, P.delta_le,
    mul_le_mul_of_nonneg_left ht'.2 P.delta_pos.le, mul_le_mul_of_nonneg_left ht'.1 P.hr]

end Lemmata.RollingBallRegret.Known.Setup
end
