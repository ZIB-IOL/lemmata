module

public import Lemmata.RollingBallRegret.Unknown.MovingCut
public import Mathlib.Tactic

/-! A simultaneous private-height gap for all calls, including the first
query that can reveal each name. The law is independent of the policy. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree.Frame
open Finset Classical Function LowerUnits Private
open scoped RealInnerProductSpace
variable {n T m : ℕ} {C η : ℝ} {U : LowerUnits T m C}
  (F : Frame U n η) {α : Type} [HeightSource U α] (w : Name U → α) (g : Guess (slots T m)) (P : Strategy (Space n) m)

def Gap : Prop :=
  ∀ (c : Call T m) (b : Name U), let q := F.replayDir w g P b c
    1 / 2 ≤ |⟪q,F.e⟫| → 2 * ε (ρ T m) (size U) <
      |⟪q,(F.moving w).node 0 b⟫ - ⟪q,(F.moving w).pick ((order U).filter (keep b)) q 0⟫|

/-- Conditional on an arbitrary fixed frame and signal rows, the fraction
of height assignments with any bad replay gap is at most 1/N⁴. -/
theorem few_gaps :
    ∃ bad : Finset (Draw U), bad.card * slots T m ^ 4 ≤ Fintype.card (Draw U) ∧
      ∀ w ∉ bad, F.Gap w g P := by
  let v (c : Call T m) (b : Name U) (w : Draw U) := F.replayDir w g P b c
  let coeff (c : Call T m) (b : Name U) (w : Draw U) := ⟪v c b w,F.e⟫
  let z (c : Call T m) (b : Name U) (w : Draw U) :=
    ⟪v c b w,F.display b⟫ + bonus (ρ T m) (top U) b * coeff c b w -
      ⟪v c b w,(F.moving w).pick ((order U).filter (keep b)) (v c b w) 0⟫
  have stable (c : Call T m) (b : Name U) (w : Draw U) (u : Fin (size U)) :
      coeff c b (update w b u) = coeff c b w ∧ z c b (update w b u) = z c b w := by
    have hh : F.AgreeOff F b := ⟨rfl,rfl,rfl,fun _ _ _ => rfl⟩
    have he : ∀ i, i ≠ b → update w b u i = w i := fun i hi => update_of_ne hi _ _
    have hv : v c b (update w b u) = v c b w :=
      (F.cut_constant F w _ g P b hh he c).symm
    simp only [z, coeff, hv, F.cut_pick F w _ b hh he, and_self]
  obtain ⟨bad, count, ok⟩ := few (rho_bounds U).1 (size_pos U) coeff z stable
  refine ⟨bad, ?_, ?_⟩
  · have hq : 0 < Fintype.card (Name U) := Fintype.card_pos_iff.mpr ⟨top U⟩
    have hc : Fintype.card (Call T m) ≤ slots T m := by
      simp only [Call, Fintype.card_prod, Fintype.card_fin, slots]
      nlinarith
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hq (slots_pos U.ht U.hm))
    calc
      _ = bad.card * size U := by
        have mul (B N Q : ℕ) : B * N ^ 4 * (Q * N) = B * (Q * N ^ 5) := by ring
        exact mul bad.card (slots T m) (Fintype.card (Name U))
      _ ≤ _ := count
      _ ≤ slots T m * Fintype.card (Name U) * Fintype.card (Draw U) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
      _ = _ := by ac_rfl
  intro w hw c b
  dsimp only
  intro h
  apply (ok w hw c b h).trans_eq
  congr 1
  change _ = ⟪v c b w,(F.moving w).node 0 b⟫ - ⟪v c b w,_⟫
  rw [MovingNodes.node, mul_zero, zero_smul, add_zero]
  change _ = ⟪v c b w,F.display b + shift (ρ T m) (top U) w b • F.e⟫ - _
  rw [inner_add_right, real_inner_smul_right]
  unfold z coeff shift
  ring

/-- A winning node must beat the solid ellipsoid. Even the weaker
absolute axial bound suffices for the small-interval count. -/
theorem axial {q : Space n} (hq : ‖q‖ = 1) {i : Name U}
    (hi : (F.moving w).Active (order U) q i) : 1 / 2 < |⟪q,F.e⟫| := by
  obtain ⟨u,hu,hw⟩ := (F.moving w).witness hi
  have h := (F.moving w).pick_base (order U) q u
  rw [(F.moving w).winner_point hw, Ellipsoid.score (F.moving w).unit
    (norm_ne_zero_iff.mp (by rw [hq]; norm_num))] at h
  have hh := real_inner_le_norm q (-((F.moving w).node u i))
  rw [inner_neg_right, norm_neg, hq, one_mul] at hh
  have hb : ‖(F.moving w).node u i‖ ≤ 18 := (F.moving w).bounded i u hu
  have he : ‖Ellipsoid.stretch (F.moving w).e q‖ ≤ 18 := by linarith
  have hs := Ellipsoid.sq (F.moving w).unit q
  rw [hq, real_inner_comm q (F.moving w).e] at hs
  by_contra! hlt
  have hp := pow_le_pow_left₀ (abs_nonneg _) hlt 2
  rw [sq_abs] at hp
  change ⟪q,(F.moving w).e⟫ ^ 2 ≤ _ at hp
  nlinarith only [hp, hs, pow_le_pow_left₀ (norm_nonneg _) he 2]

/-- At first disclosure the remaining combinatorial condition is that
each other active name survives deletion. The averaged answer then
equals just the raised intercept with its ball offset. -/
theorem discovery (ok : F.Gap w g P) (c : Call T m) (b : Name U)
    {q : Space n} (hq : q ≠ 0) (he : unitDirection q = F.replayDir w g P b c)
    (hi : (F.moving w).Active (order U) (unitDirection q) b)
    (survive : ∀ j, (F.moving w).Active (order U) (unitDirection q) j → j ≠ b → keep b j = true) :
    (∀ j, (F.moving w).Active (order U) (unitDirection q) j → j = b) ∧
    (F.movingGame w g).oracle.answer q = (F.moving w).x b - U.a • unitDirection q := by
  have hn := norm_unitDirection hq
  have gap := ok c b
  dsimp only at gap
  rw [← he] at gap
  have hw := (F.moving w).isolated hn (fun i => slope_le i) (keep b) hi survive
    (gap (F.axial w hn hi).le)
  refine ⟨?_, ?_⟩
  · intro j hj
    by_contra hne
    exact hj (hw.mono fun _ h h' => hne (Option.some.inj (h'.symm.trans h)))
  change ((F.moving w).oracle (nodup U) U.pos.le).answer q = _
  rw [((F.moving w).unique (nodup U) U.pos.le).normalize _ q,
    (F.moving w).single_answer (nodup U) U.pos.le (norm_ne_zero_iff.mp
      (by rw [hn]; norm_num)) hw]
  rw [show unitDirection (unitDirection q) = unitDirection q by
    rw [unitDirection, hn, inv_one, one_smul]]

end Lemmata.RollingBallRegret.Unknown.Tree.Frame
end
