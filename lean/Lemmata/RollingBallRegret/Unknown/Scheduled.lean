module

public import Lemmata.RollingBallRegret.Unknown.Plan
public import Lemmata.RollingBallRegret.Unknown.Virtual
public import Mathlib.Tactic

/-! Feed the scheduled data and the cumulative gradients to the geometric
bound. Path proves the pair recurrence for the list update. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown.Plan
open Real Finset Grid Refresh Core
open scoped RealInnerProductSpace
variable {T m n : ℕ} {U : Units T m} {G : Grid U} (P : Plan G)

noncomputable def smooth (T : ℕ) := 1000000000 * √T

theorem smooth_pos (ht : 0 < T) : 0 < smooth T := by unfold smooth; positivity

/-- Prefix gradient available at release, irrespective of how much later
the first query of the job is scheduled. -/
noncomputable def delayed (g : ℕ → Space n) (i : Fin (G.d + 1)) (t : ℕ) :=
  ∑ r ∈ range (2 * P.calendar.work i t), g r

theorem lag {t : ℕ} (ht : 3 * P.calendar.N ≤ t) (i : Fin (G.d + 1))
    (g : ℕ → Space n) (hg : ∀ r ≤ t, ‖g r‖ ≤ 1) :
    512 * ‖P.delayed g i t - ∑ r ∈ range (t + 1), g r‖ ≤ mass i * smooth T := by
  let s := 2 * P.calendar.work i t
  obtain ⟨_,hs,hl⟩ := P.calendar.data ht i
  have he : ‖P.delayed g i t - ∑ r ∈ range (t + 1), g r‖ ≤ 3 * (P.calendar.L i : ℝ) := by
    rw [norm_sub_rev, delayed, ← sum_Ico_eq_sub _ (show s ≤ t + 1 by omega)]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _r ∈ Ico s (t + 1), (1 : ℝ) :=
        sum_le_sum fun r hr => hg _ (Nat.le_of_lt_succ (mem_Ico.mp hr).2)
      _ ≤ _ := by
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
        exact_mod_cast (show t + 1 - s ≤ 3 * P.calendar.L i by unfold s; omega)
  have h := (div_le_iff₀ (mass_pos i)).mp (P.lag_max i)
  unfold smooth
  linarith only [he, h, mul_nonneg (mass_pos i).le (Real.sqrt_nonneg (T : ℝ))]

/-- Endpoints are indexed from zero (the current core for the analysis)
through the last job's average. -/
noncomputable def averages (z : ℕ → Space n) (t : ℕ) : ℕ → Space n
  | 0 => z t
  | i + 1 => average z (2 * 2 ^ (P.p - i)) t

/-- Local interface for the geometric worker on one path. No timing,
load, scale, gradient-lag, or cumulative regret assumptions. -/
def Path (z g : ℕ → Space n) (t : ℕ) (play : Space n) : Prop :=
  ∃ (E : ℕ → ℕ → ℝ) (Y : Space n),
    E 0 0 ≤ U.a / 2 + G.coeff 0 / 2 ∧
    (∀ i ≤ G.d, E (i + 1) 0 = E i (G.pairs i)) ∧
    (∀ i ≤ G.d, ∀ k < G.pairs i,
      let D := drift (P.averages z t i) (P.averages z t (i + 1)) (mass i)
      E i (k + 1) ≤ max (U.a * mass i / 8)
        (E i k + 2 * G.weight i * (⟪ballAt (smooth T) g t,D⟫ - U.a / 4 +
          (4 * ‖D‖ ^ 2 / U.a + 2 * U.a * G.coeff i ^ 2)))) ∧
    ‖blockTarget U.a (mass G.d) (smooth T) (P.averages z t (G.d + 1))
      (P.delayed g (Fin.last G.d) t) - Y‖ ≤ E (G.d + 1) 0 ∧
    ‖Y - play‖ ≤ U.a * mass G.d / 2

theorem distance {z g : ℕ → Space n} {t : ℕ} {play : Space n}
    (ht : 3 * P.calendar.N ≤ t) (hg : ∀ r ≤ t, ‖g r‖ ≤ 1) (hp : P.Path z g t play) :
    ‖z t + U.a • ballAt (smooth T) g t - play‖ ≤ 15 / (U.a * G.M) +
      29 * (∑ i : Fin (G.d + 1), cost (z t) (average z (P.calendar.L i) t) (mass i)) / U.a := by
  obtain ⟨E,Y,hi,hn,hs,he,hf⟩ := hp
  have h := track_distance (N := G.d + 1) (ρ := endpoint) (J := G.scale)
    (k := fun i => G.calls i) (l := G.coeff) (b := G.weight) (Z := P.averages z t)
    (z := z t) (E := E) (pairs := G.pairs) (Y := Y) (play := play)
    (G := ∑ r ∈ range (t + 1), g r) (H := P.delayed g (Fin.last G.d) t)
    (Nat.succ_pos _) U.pos G.M_pos (smooth_pos U.ht)
    (fun i _ => mul_pos (by norm_num) (mass_pos i)) (fun i _ => endpoint_half i)
    (fun i _ => (endpoint_mass i).trans (G.mass_scale i)) (by simp [scale]) G.final_mass
    (fun i _ => G.scale_pos i) (fun i _ => G.half i)
    (fun i _ => by rw [G.demand]; gcongr; norm_num) (fun _ _ => rfl)
    rfl hi (fun i h => hn i (Nat.le_of_lt_succ h))
    (fun i _ => by rw [endpoint_mass]; exact G.pair_mass i)
    (fun i h k hk => by rw [endpoint_mass]; exact hs i (Nat.le_of_lt_succ h) k hk)
    (by rw [endpoint_mass]; exact P.lag ht (Fin.last G.d) g hg)
    (by rw [endpoint_mass]; exact he) (by rw [endpoint_mass]; exact hf)
  simp_rw [endpoint_mass] at h
  rw [← Fin.sum_univ_eq_sum_range _ (G.d + 1)] at h
  exact h

theorem price :
    T * (15 / (U.a * G.M)) +
      3 * (∑ i : Fin (G.d + 1), 29 / (U.a * mass i) * P.calendar.L i) +
      U.a * smooth T ≤ 1300000000 * U.goal := by
  have ha := U.pos
  have hM := G.M_pos
  have hm : 0 < √m := Real.sqrt_pos.mpr (by exact_mod_cast U.hm)
  have ht := Real.sqrt_nonneg (T : ℝ)
  have hd : (T : ℝ) * (15 / (U.a * G.M)) ≤ 15 * U.goal := by
    rw [Units.goal, Real.sqrt_div (by positivity)]
    field_simp
    have hl : 2 * (√m * √T) ≤ G.M * U.J := G.lower
    have h := mul_le_mul_of_nonneg_right hl ht
    nlinarith only [h, mul_nonneg (Nat.cast_nonneg T) hm.le,
      congrArg (fun x : ℝ => x * √m) (Real.sq_sqrt (Nat.cast_nonneg T))]
  have hs : (∑ i : Fin (G.d + 1), 29 / (U.a * mass i) * P.calendar.L i) ≤
      87000000 * U.goal := by
    calc
      _ = 29 / U.a * ∑ i : Fin (G.d + 1), P.calendar.L i / mass i := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        have := mass_pos i
        field_simp
      _ ≤ 29 / U.a * (3000000 * U.J * √((T : ℝ) / m)) := by gcongr; exact P.lag_sum
      _ = _ := by unfold Units.goal; ring
  unfold smooth
  linarith only [hs,hd,U.goal_ge.1,U.goal_ge.2,ht]

/-- All served plays, including an incomplete final block and an empty
suffix. Uses the local update, the halfspace support property and
the per-pair worker interface. -/
theorem served {z g v c Y : ℕ → Space n} {u w : Space n}
    (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hz : ∀ i < 3 * P.calendar.N, z i = 0)
    (hg : ∀ i < 3 * P.calendar.N, g i = 0)
    (hgrad : ∀ i < T, ‖g i‖ ≤ 1)
    (hv : ∀ t ∈ Ico (3 * P.calendar.N) T, ‖v t‖ = 1)
    (hhalf : ∀ t ∈ Ico (3 * P.calendar.N) T, ⟪v t,u - c t⟫ ≤ 0)
    (hupd : ∀ t ∈ Ico (3 * P.calendar.N) T, z t =
      update (fun i : Fin (G.d + 1) => 29 / (U.a * mass i))
        (fun i => average z (P.calendar.L i) t) (g t) (v t) (c t))
    (hp : ∀ t ∈ Ico (3 * P.calendar.N) T, P.Path z g t (Y t)) :
    ∑ t ∈ Ico (3 * P.calendar.N) T, ⟪g t,Y t - (u + U.a • w)⟫ ≤ 1300000000 * U.goal := by
  refine le_trans (virtual_regret z g v c Y P.calendar.L (fun i => mass i)
    hu hw U.pos G.M_pos (smooth_pos U.ht) (fun _ => mass_pos _)
    (fun i => (P.calendar.aligned i).1) (fun i => (P.calendar.aligned i).2.1)
    (fun i => (P.calendar.aligned i).2.2) hz hg
    (fun i hi => hgrad _ (mem_Ico.mp hi).2) hv hhalf hupd ?_) P.price
  exact fun t ht => P.distance (mem_Ico.mp ht).1
    (fun i hi => hgrad i (hi.trans_lt (mem_Ico.mp ht).2)) (hp t ht)

end Lemmata.RollingBallRegret.Unknown.Plan
