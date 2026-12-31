module

public import Lemmata.RollingBallRegret.FrameProbability
public import Mathlib.Tactic

/-! A single terminal comparator per frame separates all certified
horizontal plays on clean prefixes. The vertical tilt transfers that
regret to a full-dimensional rounded body. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Minimax
open Finset
open scoped Classical RealInnerProductSpace
variable {k Q m T : ℕ} {D r L : ℝ}

noncomputable def lastAtom (F : Labels k Q) (w : ℝ) (hk : 0 < k) :=
  atom (directionFrame F) w (slotAt hk (k*k-1))

theorem last_mem (F : Labels k Q) (hk : 0 < k) (hd : 2*r < D) :
    lastAtom F ((D-2*r)/3) hk ∈ (hardCore F hk hd (k*k)).core := by
  apply hull_mem
  simp only [hullVertices,List.mem_cons]
  refine Or.inr (Or.inr (Or.inr (List.mem_map.mpr ⟨k*k-1,List.mem_range.mpr ?_,rfl⟩)))
  have := Nat.mul_pos hk hk; omega

theorem comparator_gain (F : Labels k Q) (hk : 0 < k) {w : ℝ} (hw : 0 ≤ w) {s : ℕ}
    (hs : s < k*k) :
    ⟪baseLoss (directionFrame F) (slotAt hk s),lastAtom F w hk⟫ ≤ -(3/5)*(w/Real.sqrt k) := by
  have kk := Nat.mul_pos hk hk
  let i := slotAt hk s
  let j := slotAt hk (k*k-1)
  have last : ¬stamp j < stamp i := by
    dsimp only [j,i]; rw [stamp_slot hk (by omega),stamp_slot hk hs]; omega
  rw [lastAtom,baseLoss_atom _ (directionFrame_orth F),ite_eq_right last]
  have hi := reward_norm _ (directionFrame_orth F) i
  have hh : Real.sqrt 2 ≤ 3/2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  have scale : 0 ≤ w/Real.sqrt k := by positivity
  change -(decay j*(w/Real.sqrt k))/‖reward (directionFrame F) i‖ ≤ _
  apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hi.1)).mpr
  have h := mul_le_mul_of_nonneg_right (decay_bounds j).1 scale
  have u := mul_le_mul_of_nonneg_right (hi.2.trans hh) scale
  linarith

theorem truncated_gain (F : Labels k Q) (hk : 0 < k) (hd : 2*r < D) {s : ℕ} (hs : s < k*k)
    {x : Space (dimension k Q)} (hx : x ∈ (hardCore F hk hd s).core) :
    let w := (D-2*r)/3
    (-decoyRadius w k) ≤ ⟪baseLoss (directionFrame F) (slotAt hk s),x⟫ := by
  let w := (D-2*r)/3
  let v := verticalAxis k Q
  let ax := anchorAxis k Q
  let g := baseLoss (directionFrame F) (slotAt hk s)
  have gn : ‖g‖=1 := baseLoss_norm _ (directionFrame_orth F) _
  have flat : ⟪g,ax⟫=0 := (real_inner_comm ..).trans (loss_flat _ _ (fun h => (perpendicular_frame F h).2) _)
  have hb : 0 ≤ decoyRadius w k := by dsimp [w,decoyRadius]; positivity [sub_pos.mpr hd]
  apply closedConvexHull_min (t := {x : Space (dimension k Q) | -decoyRadius w k ≤ ⟪g,x⟫}) ?_
    (convex_halfSpace_ge (f := fun x => ⟪g,x⟫) (.mk (inner_add_right g) (fun u x => real_inner_smul_right g x u)) _)
    (isClosed_le continuous_const (by fun_prop : Continuous (fun x : Space (dimension k Q) => ⟪g,x⟫))) hx
  intro z hz
  change -decoyRadius w k ≤ ⟪g,z⟫
  rcases hz with h | h
  · have a := (abs_real_inner_le_norm g z).trans (by rw [gn,one_mul]; exact h.1 : ‖g‖*‖z‖ ≤ decoyRadius w k)
    exact (abs_le.mp a).1
  · change z ∈ hullVertices D r ax (prefixAtoms F w hk s) at h
    rcases (by simpa only [hullVertices,List.mem_cons] using h :
       z=0 ∨ z=((D-2*r)/2) • ax ∨ z= -(((D-2*r)/2) • ax) ∨ z∈prefixAtoms F w hk s)
      with rfl | rfl | rfl | hz
    · simpa using neg_nonpos.mpr hb
    · simpa [real_inner_smul_right,flat] using neg_nonpos.mpr hb
    · simpa [real_inner_smul_right,flat] using neg_nonpos.mpr hb
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
      have jlt := List.mem_range.mp hj
      change _ ≤ ⟪baseLoss _ (slotAt hk s),atom _ w (slotAt hk j)⟫
      rw [baseLoss_atom _ (directionFrame_orth F),stamp_slot hk hs,stamp_slot hk (jlt.trans hs),ite_eq_left jlt]
      exact neg_nonpos.mpr hb

/-- Each prefix cut is a fixed instance, independent of the seed. Per-instance
feasibility on their finite intersection suffices. -/
theorem round_payoff (F : Labels k Q) (A : Strategy (Space (dimension k Q)) m)
    (hk : 0 < k) (hd : 2*r < D) (hr : 0 ≤ r) (hL : 0 ≤ L) {ε : ℝ} (hε : 0 ≤ ε)
    (t : ℕ) (ht : t < T) (fits : (T-1)*m < k*k)
    (feasible : ∀ c ∈ [k*k,t*m], let e := hardInstance F hk hd hr hL ε m T c
      e.play A t ∈ e.body.carrier) :
    let w := (D-2*r)/3
    let a := w/Real.sqrt k
    let e := hardInstance F hk hd hr hL ε m T (k*k)
    let u := lastAtom F w hk - r • verticalAxis k Q
    let bad : ℝ := if Good A F D r w L ε hk T then 0 else 1
    (L/Real.sqrt (1+ε^2))*(ε*((59/100)*a-4*w*bad)-r*ε^2/2) ≤
      ⟪e.gradient t,e.play A t-u⟫ := by
  classical
  let w := (D-2*r)/3
  let a := w/Real.sqrt k
  let v := verticalAxis k Q
  let u := lastAtom F w hk
  let g := baseLoss (directionFrame F) (slotAt hk (t*m))
  let e (c : ℕ) := hardInstance F hk hd hr hL ε m T c
  let x := (e (k*k)).play A t
  have hw : 0 < w := by dsimp [w]; linarith
  have tm := (Nat.mul_le_mul_right m (show t ≤ T-1 by omega)).trans_lt fits
  have a0 : 0 ≤ a := by dsimp [a]; positivity
  have aw : a ≤ w := div_le_self hw.le (by simpa using Real.sqrt_le_sqrt (by exact_mod_cast hk : (1:ℝ)≤k))
  have gn : ‖g‖=1 := baseLoss_norm _ (directionFrame_orth F) _
  have perp : ⟪g,v⟫=0 := (real_inner_comm ..).trans (loss_flat _ _ (fun h => (perpendicular_frame F h).1) _)
  have umax := last_mem F hk hd
  have uf : ⟪v,u⟫=0 := (hardCore F hk hd (k*k)).flat _ umax
  let good := Good A F D r w L ε hk T
  have result : ∃ p : Space (dimension k Q), ‖x-p‖ ≤ r ∧ ⟪v,p-u⟫=0 ∧
      (59/100)*a-4*w*(if good then 0 else 1) ≤ ⟪g,p-u⟫ := by
    by_cases ok : good
    · have eq := (good_position A F hk hd hr hL ε ok t ht (k*k) tm.le le_rfl).trans
        (good_position A F hk hd hr hL ε ok t ht (t*m) le_rfl tm.le).symm
      have hx : x ∈ ((hardCore F hk hd (t*m)).body hr).carrier := by
        change (e (k*k)).play A t ∈ _
        rw [show (e (k*k)).play A t = (e (t*m)).play A t from eq]
        exact feasible (t*m) (by simp)
      obtain ⟨p,hp,b,hb,raw⟩ := hx
      have near : ‖x-p‖ ≤ r := by rw [← raw,add_sub_cancel_left]; simpa [Metric.mem_closedBall] using hb
      have vp : ⟪v,p⟫=0 := (hardCore F hk hd (t*m)).flat _ hp
      refine ⟨p,near,by rw [inner_sub_right,vp,uf,sub_self],?_⟩
      have lower := truncated_gain F hk hd tm hp
      have gain := comparator_gain F hk hw.le tm
      rw [ite_eq_left ok,inner_sub_right]
      change -decoyRadius w k ≤ ⟪g,p⟫ at lower
      change ⟪g,u⟫ ≤ -(3/5)*a at gain
      dsimp only [decoyRadius] at lower; change - (a/100) ≤ _ at lower
      linarith
    · have hx : x ∈ ((hardCore F hk hd (k*k)).body hr).carrier := feasible (k*k) (by simp)
      obtain ⟨p,hp,b,hb,raw⟩ := hx
      have near : ‖x-p‖ ≤ r := by rw [← raw,add_sub_cancel_left]; simpa [Metric.mem_closedBall] using hb
      have vp : ⟪v,p⟫=0 := (hardCore F hk hd (k*k)).flat _ hp
      refine ⟨p,near,by rw [inner_sub_right,vp,uf,sub_self],?_⟩
      have width := (hardCore F hk hd (k*k)).width p hp u umax
      have hh := (abs_real_inner_le_norm g (p-u)).trans (by rwa [gn,one_mul] : ‖g‖*‖p-u‖ ≤ D-2*r)
      rw [ite_eq_right ok]; dsimp only [w] at *; linarith [(abs_le.mp hh).1]
  obtain ⟨p,near,flat,bound⟩ := result
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right (mul_le_mul_of_nonneg_left bound hε) _)
    (by positivity : 0 ≤ L/Real.sqrt (1+ε^2))).trans
      (tilt_loss_lower L ε r hL hr g v x p u gn (norm_verticalAxis ..) perp flat near)

end Lemmata.RollingBallRegret.Minimax
