module

public import Lemmata.RollingBallRegret.HardAverage
public import Lemmata.RollingBallRegret.HardParameters
public import Lemmata.RollingBallRegret.MinimaxBounds
public import Mathlib.Tactic

/-! A finite hidden-coordinate construction proves the oracle-dependent
lower bound and the dimension-uniform minimax comparison without a hardness
hypothesis. This construction needs no Haar distribution. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Minimax
open MeasureTheory Finset

theorem oracle_hardness : OracleHardness := by
  intro T m hT hm D L r hL hr hd
  let w := (D-2*r)/3
  have hw : 0 < w := by dsimp [w]; linarith
  obtain ⟨k,hk,fits,scale⟩ := block_choice T m hd.le
  let a := w/Real.sqrt k
  let s := hardnessScale D r T m
  have s0 : 0 ≤ s := by dsimp [s,hardnessScale]; positivity [sub_pos.mpr hd]
  let ε := min 1 (s/r)
  have ep : 0 ≤ ε := le_min (by norm_num) (div_nonneg s0 hr.le)
  have eta : 0 < coordTolerance w k := by dsimp [coordTolerance,tailTolerance,decoyRadius]; positivity
  obtain ⟨Q,hQ,large⟩ := dimension_choice T m k _ eta
  let : Nonempty (Fin Q) := ⟨⟨0,hQ⟩⟩
  let I := Labels k Q
  let N := Fintype.card I
  let pick := (Fintype.equivFin I).symm
  let family (F : I) := hardInstance F hk hd hr.le hL.le ε m T (k*k)
  have hn : 0 < dimension k Q := Fintype.card_pos
  have hN : 0 < N := Fintype.card_pos
  refine ⟨dimension k Q,N,hn,hN,family ∘ pick,?_,?_⟩
  · intro j
    let F := pick j
    let K := hardCore F hk hd (k*k)
    refine ⟨⟨K.diameter_exact hr.le (by linarith),K.radius_max hr.le⟩,?_⟩
    intro t _
    exact norm_tiltedGradient hL.le ε _ _ (baseLoss_norm _ (directionFrame_orth F) (slotAt hk (t*m)))
      (norm_verticalAxis ..) ((real_inner_comm ..).trans (loss_flat _ _ (fun h => (perpendicular_frame F h).1) _))
  · intro S ms μ prob A feasible
    have H := hard_average hk hQ hd hr.le hL.le ep fits large μ A feasible
    have opt := optimize_tilt s0 hr
    change min s (s^2/r)/(2*Real.sqrt 2) ≤ (ε*s-r*ε^2/2)/Real.sqrt (1+ε^2) at opt
    have simpl : hardnessBound D L r T m ≤ (L/Real.sqrt (1+ε^2))*T*(ε*(a/2)-r*ε^2/2) := by
      have h := div_le_div_of_nonneg_right
        (sub_le_sub_right (mul_le_mul_of_nonneg_left scale ep) (r*ε^2/2))
        (Real.sqrt_nonneg (1+ε^2))
      calc hardnessBound D L r T m = (L*T)*(min s (s^2/r)/(2*Real.sqrt 2)) := by
             dsimp [hardnessBound,s]; ring
           _ ≤ (L*T)*((ε*(a/2)-r*ε^2/2)/Real.sqrt (1+ε^2)) :=
             mul_le_mul_of_nonneg_left (opt.trans h) (by positivity)
           _ = _ := by ring
    have avg : (N:ℝ)*hardnessBound D L r T m ≤ ∑ j : Fin N, expected μ A ((family ∘ pick) j) := by
      have re := pick.sum_comp (fun F => expected μ A (family F))
      rw [show (∑ j : Fin N, expected μ A ((family ∘ pick) j)) = ∑ F : I, expected μ A (family F) from re]
      exact (mul_le_mul_of_nonneg_left simpl (Nat.cast_nonneg N)).trans H
    refine ⟨avg,?_⟩
    by_contra! h
    let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
    have below := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin N))) univ_nonempty
      (fun j _ => h j)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at below
    exact (not_lt_of_ge avg) below

theorem oracle_lower {T m : ℕ} {D L r b : ℝ} (hT : 0 < T) (hm : 0 < m)
    (hL : 0 < L) (hr : 0 < r) (hd : 2*r < D) (hb : Achievable T m D L r b) :
    hardnessBound D L r T m ≤ b := by
  obtain ⟨n,N,hn,_,E,_,hard⟩ := oracle_hardness T m hT hm D L r hL hr hd
  obtain ⟨S,ms,μ,prob,A,hf,bound⟩ := hb n hn
  obtain ⟨j,hj⟩ := (hard S ms μ A hf).2
  exact hj.trans (bound (E j))

theorem two_sided_minimax : TwoSidedMinimax := by
  let c := (23/100:ℝ)/Real.sqrt 5
  let k := (2*Real.sqrt 3)⁻¹
  have cp : 0 < c := by dsimp [c]; positivity
  have cl : c ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5),Real.sqrt_nonneg 5])
  have kp : 0 < k := by dsimp [k]; positivity
  refine ⟨min k (c^2/(2*Real.sqrt 2))/2,by positivity [lt_min kp (by positivity : 0 < c^2/(2*Real.sqrt 2))],?_⟩
  intro T m hT hm D L r hL hr hd
  obtain ⟨base,upper⟩ := baseline_and_upper hT hm hL hr hd
  refine ⟨?_,upper⟩
  apply (lower_comparison (W := value T m D L r) hT hm hL.le hr hd cp cl kp ?_ ?_).2
  · simpa only [k,div_eq_mul_inv,mul_comm (2*Real.sqrt 3)⁻¹] using base
  · change hardnessBound D L r T m ≤ value T m D L r
    by_cases h : 2*r < D
    · exact le_csInf ⟨_,achievable_upper T m hT hm D L r hL hr hd⟩ (fun _ hx => oracle_lower hT hm hL hr h hx)
    · have eq := le_antisymm hd (le_of_not_gt h)
      have hs : hardnessBound D L r T m = 0 := by simp [hardnessBound,hardnessScale,eq.symm]
      rw [hs]
      have hd0 : 0 ≤ D := by linarith
      exact (by positivity : 0 ≤ L*D*Real.sqrt T/(2*Real.sqrt 3)).trans base

end Lemmata.RollingBallRegret.Minimax
