module

public import Lemmata.FWSharpRates.WeakUpper
public import Mathlib.Analysis.PSeries

@[expose] public section

namespace Lemmata.FWNonstationary

open Filter Finset Lemmata.FWSharpRates Lemmata.FWLogAdaptive
open scoped Topology BigOperators

/-- A pointwise upper bound on a tail, with a constant independent of the horizon. -/
def HasRate (e w : ℕ → ℝ) : Prop := ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop, e n ≤ A*w n

noncomputable def harmonic (ℓ N : ℝ) (n : ℕ) : ℝ := ℓ / ((n:ℝ)+N)

private theorem harm_inv {ℓ N : ℝ} (hl : 0 < ℓ) (n : ℕ) :
    (harmonic ℓ N (n+1))⁻¹-(harmonic ℓ N n)⁻¹ = 1/ℓ := by
  simp only [harmonic,inv_div,Nat.cast_succ]; field_simp; ring

/-- A strict reciprocal-step bound absorbs the forcing at its natural scale.
The single-step comparison is the one from the sharp-rates entry. -/
theorem fast_rate {e g : ℕ → ℝ} {β K c : ℝ} (hb : 0 < β) (hc : c < 1)
    (hK : 0 ≤ K) (hg : ∀ n, 0 < g n ∧ g n ≤ 1)
    (rec : ∀ᶠ n in atTop, e (n+1) ≤ (1-g n)*e n+K*g n^(1+β))
    (inc : ∀ᶠ n in atTop, (g (n+1))⁻¹-(g n)⁻¹ ≤ c/β) :
    HasRate e (fun n => g n^β) := by
  obtain ⟨T,tail⟩ := eventually_atTop.1 (rec.and inc)
  let A := max (e T / g T^β) (K/(1-c))
  have hgT := Real.rpow_pos_of_pos (hg T).1 β
  have hc' : 0 < 1-c := by linarith
  have hA : 0 ≤ A := (div_nonneg hK hc'.le).trans (le_max_right _ _)
  have absorb : K ≤ A*(1-c) := (div_le_iff₀ hc').1 (le_max_right _ _)
  refine ⟨A,hA,eventually_atTop.2 ⟨T,?_⟩⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact (div_le_iff₀ hgT).1 (le_max_left _ _)
  | succ n hn ih =>
    have sched := reciprocal_schedule_step (hg n).1 (hg (n+1)).1 hb (tail n hn).2
    have r := (tail n hn).1
    rw [Real.rpow_add (hg n).1,Real.rpow_one] at r
    nlinarith only [r, mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hg n).2),
      mul_le_mul_of_nonneg_left sched hA,
      mul_le_mul_of_nonneg_right absorb (mul_nonneg (hg n).1.le (Real.rpow_nonneg (hg n).1.le β))]

private theorem normalized_step {u v g g' K ℓ β : ℝ}
    (hu : 0 ≤ u) (hg : 0 < g) (hg' : 0 < g') (hl : 0 < ℓ) (hK : 0 ≤ K)
    (ratio : g ≤ 2*g') (inc : g'⁻¹-g⁻¹ ≤ 1/ℓ)
    (rec : v ≤ (1-g)*u+K*g^(1+β)) :
    v/g'^ℓ ≤ u/g^ℓ + (K*2^ℓ)*g^(1+β-ℓ) := by
  have hs := reciprocal_schedule_step hg hg' hl inc
  have hpow := Real.rpow_le_rpow hg.le ratio hl.le
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hg'.le] at hpow
  have powid : g^(1+β) = g^(1+β-ℓ)*g^ℓ := by
    rw [← Real.rpow_add hg]; ring_nf
  have hp := Real.rpow_pos_of_pos hg ℓ
  have h1 := mul_le_mul_of_nonneg_right hs (div_nonneg hu hp.le)
  have cancel : g^ℓ*(u/g^ℓ) = u := by field_simp
  have h2 := mul_le_mul_of_nonneg_left hpow (mul_nonneg hK (Real.rpow_nonneg hg.le (1+β-ℓ)))
  rw [powid] at rec
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hg' _)).mpr
  rw [mul_assoc, cancel] at h1
  nlinarith only [rec,h1,h2]

private theorem harm_normalized {e : ℕ → ℝ} {ℓ N β K : ℝ}
    (hl : 0 < ℓ) (hN : 0 < N) (hK : 0 ≤ K) (he : ∀ n, 0 ≤ e n)
    (rec : ∀ᶠ n in atTop, e (n+1) ≤ (1-harmonic ℓ N n)*e n + K*(harmonic ℓ N n)^(1+β)) :
    ∀ᶠ n in atTop, let g := harmonic ℓ N
      e (n+1)/(g (n+1))^ℓ ≤ e n/(g n)^ℓ + (K*2^ℓ)*(g n)^(1+β-ℓ) := by
  filter_upwards [rec,eventually_ge_atTop 1] with n hr hn
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  apply normalized_step (he n) (by unfold harmonic; positivity) (by unfold harmonic; positivity)
    hl hK _ (harm_inv hl n).le hr
  simp only [harmonic,Nat.cast_succ]
  field_simp
  linarith

private theorem bounded_increments {w u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (sm : Summable u)
    (inc : ∀ᶠ n in atTop, w (n+1) ≤ w n+u n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, w n ≤ B := by
  obtain ⟨T,ht⟩ := eventually_atTop.1 inc
  refine ⟨|w T|+∑' j,u j, add_nonneg (abs_nonneg _) (tsum_nonneg hu),eventually_atTop.2 ⟨T,?_⟩⟩
  intro n hn
  have step : w n ≤ |w T|+∑ j ∈ range n,u j := by
    induction n, hn using Nat.le_induction with
    | base => linarith only [le_abs_self (w T),Finset.sum_nonneg (fun j (_ : j ∈ range T) => hu j)]
    | succ n hn ih => rw [sum_range_succ]; linarith only [ih,ht n hn]
  exact step.trans (add_le_add_right (sm.sum_le_tsum _ (fun j _ => hu j)) _)

theorem harmonic_subcritical {e : ℕ → ℝ} {ℓ N β K : ℝ}
    (hl : 0 < ℓ) (hN : 0 < N) (below : ℓ < β) (hK : 0 ≤ K) (he : ∀ n, 0 ≤ e n)
    (rec : ∀ᶠ n in atTop, e (n+1) ≤ (1-harmonic ℓ N n)*e n + K*(harmonic ℓ N n)^(1+β)) :
    HasRate e (fun n => (harmonic ℓ N n)^ℓ) := by
  let s := 1+β-ℓ
  have hs : 1 < s := by dsimp [s]; linarith
  have sm := ((Real.summable_one_div_nat_add_rpow N s).2 hs).mul_left ((K*2^ℓ)*ℓ^s)
  have eq (n : ℕ) : (K*2^ℓ)*(harmonic ℓ N n)^s =
      ((K*2^ℓ)*ℓ^s)*(1/|(n:ℝ)+N|^s) := by
    rw [harmonic,abs_of_pos (by positivity),Real.div_rpow hl.le (by positivity)]; ring
  obtain ⟨A,hA,ta⟩ := bounded_increments (w:=fun n => e n/(harmonic ℓ N n)^ℓ) (u:=fun n => (K*2^ℓ)*(harmonic ℓ N n)^s)
    (fun n => by unfold harmonic; positivity) (sm.congr fun n => (eq n).symm)
    (harm_normalized hl hN hK he rec)
  exact ⟨A,hA,ta.mono fun n h => (div_le_iff₀ (Real.rpow_pos_of_pos (by unfold harmonic; positivity) _)).mp h⟩

private theorem log_increment {X : ℝ} (hx : 1 ≤ X) :
    1/X ≤ 2*(Real.log (X+1)-Real.log X) := by
  have hp : 0 < X := by linarith
  have hp' : 0 < X+1 := by linarith
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hp' hp)
  rw [Real.log_div hp'.ne' hp.ne', inv_div] at h
  have h' : 1/X ≤ 2*(1-X/(X+1)) := by
    field_simp
    linarith
  linarith

theorem harmonic_critical {e : ℕ → ℝ} {ℓ N K : ℝ}
    (hl : 0 < ℓ) (hN : 0 < N) (hK : 0 ≤ K) (he : ∀ n, 0 ≤ e n)
    (rec : ∀ᶠ n in atTop, e (n+1) ≤ (1-harmonic ℓ N n)*e n + K*(harmonic ℓ N n)^(1+ℓ)) :
    HasRate e (fun n => (harmonic ℓ N n)^ℓ*(1+Real.log ((n:ℝ)+N))) := by
  let g := harmonic ℓ N
  let w (n : ℕ) := e n/(g n)^ℓ
  let B := (K*2^ℓ)*(2*ℓ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨T,tail⟩ := eventually_atTop.1 ((harm_normalized hl hN hK he rec).and (eventually_ge_atTop 1))
  have one (n : ℕ) (hn : T ≤ n) : 1 ≤ (n:ℝ)+N := by
    have h : (1:ℝ) ≤ n := by exact_mod_cast (tail n hn).2
    linarith
  let A := |w T|+B
  have hA : 0 ≤ A := add_nonneg (abs_nonneg _) hB
  refine ⟨A,hA,eventually_atTop.2 ⟨T,?_⟩⟩
  intro n hn
  have bound : w n ≤ |w T|+B*Real.log ((n:ℝ)+N) := by
    induction n, hn using Nat.le_induction with
    | base => linarith only [le_abs_self (w T),mul_nonneg hB (Real.log_nonneg (one T le_rfl))]
    | succ n hn ih =>
      have h := (tail n hn).1
      simp only [show 1+ℓ-ℓ=1 by ring,Real.rpow_one] at h
      change w (n+1) ≤ w n+(K*2^ℓ)*(ℓ/((n:ℝ)+N)) at h
      have inc := mul_le_mul_of_nonneg_left (log_increment (one n hn))
        (show 0 ≤ (K*2^ℓ)*ℓ by positivity)
      dsimp only [B] at ih ⊢
      rw [Nat.cast_succ,add_right_comm (n:ℝ) 1 N]
      simp only [div_eq_mul_inv,one_mul] at h inc
      nlinarith only [ih,h,inc]
  have zw := mul_nonneg (abs_nonneg (w T)) (Real.log_nonneg (one n hn))
  have h := (div_le_iff₀ (Real.rpow_pos_of_pos (show 0 < g n by dsimp [g,harmonic]; positivity) ℓ)).mp bound
  dsimp only [A]
  nlinarith only [h, mul_nonneg (show 0 ≤ B+|w T| * Real.log ((n:ℝ)+N) by linarith)
    (Real.rpow_nonneg (show 0 ≤ g n by dsimp [g,harmonic]; positivity) ℓ)]


theorem harmonic_properties {ℓ N : ℝ} (hl : 0 < ℓ) (hN : ℓ ≤ N) :
    (∀ n, 0 < harmonic ℓ N n ∧ harmonic ℓ N n ≤ 1) ∧ Tendsto (harmonic ℓ N) atTop (𝓝 0) := by
  have hn := hl.trans_le hN
  refine ⟨fun n => ⟨by unfold harmonic; positivity, (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α:=ℝ) n])⟩,?_⟩
  exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ N tendsto_natCast_atTop_atTop)

theorem harmonic_supercritical {e : ℕ → ℝ} {ℓ N β K : ℝ}
    (hl : 0 < ℓ) (hN : ℓ ≤ N) (hb : 0 < β) (above : β < ℓ) (hK : 0 ≤ K)
    (rec : ∀ᶠ n in atTop, e (n+1) ≤ (1-harmonic ℓ N n)*e n+K*(harmonic ℓ N n)^(1+β)) :
    HasRate e (fun n => (harmonic ℓ N n)^β) := by
  apply fast_rate (c:=β/ℓ) hb ((div_lt_one hl).2 above) hK (harmonic_properties hl hN).1 rec
  exact .of_forall fun n => by rw [harm_inv hl n]; field_simp; rfl

theorem log_properties :
    Tendsto (etaG logStep) atTop (𝓝 0) ∧
    ∀ b : ℝ, 0 < b → ∀ᶠ n : ℕ in atTop, (etaG logStep (n+1))⁻¹-(etaG logStep n)⁻¹ ≤ b := by
  have X : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have pos (n) : 0 < logStep n := lt_of_lt_of_le (by norm_num) (logStep_isAdmissible.1 n)
  have toInf : Tendsto logStep atTop atTop :=
    tendsto_atTop_add_const_left _ 2 (Real.tendsto_log_atTop.comp X)
  constructor
  · have hh : Tendsto (fun n : ℕ => 2/((n:ℝ)+1) + Real.log ((n:ℝ)+1)/((n:ℝ)+1)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (2:ℝ))).div_atTop X).add (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp X)
    apply squeeze_zero (fun n => (etaG_pos logStep_isAdmissible.1 n).le) _ hh
    intro n
    rw [← add_div]
    exact div_le_div_of_nonneg_left (pos n).le (by positivity)
      (by linarith only [logStep_isAdmissible.1 n])
  · intro b hb
    have d (n : ℕ) : (etaG logStep n)⁻¹ = (n:ℝ)/logStep n+1 := by
      unfold etaG; rw [inv_div]; field_simp [(pos n).ne']
    filter_upwards [toInf.eventually_ge_atTop (1/b)] with n hn
    rw [d,d,Nat.cast_succ]
    have up := div_le_div_of_nonneg_left (show 0 ≤ (n:ℝ)+1 by positivity)
      (pos n) (logStep_isAdmissible.2.1 (Nat.le_succ n))
    have inv : 1/logStep n ≤ b :=
      (div_le_iff₀ (pos n)).2 (by linarith only [(div_le_iff₀ hb).1 hn, mul_comm b (logStep n)])
    rw [add_div (n:ℝ) 1 (logStep n)] at up
    linarith only [up,inv]

/-- At power two the forcing vanishes eventually. The positive initial product can be
absorbed in the constant even when the algorithm takes a full step at time zero. -/
theorem product_rate {e g : ℕ → ℝ} (gap : ∀ n, 0 ≤ e n) (hlt : ∀ n ≥ 1, g n < 1)
    (rec : ∀ᶠ n in atTop, e (n+1) ≤ (1-g n)*e n) :
    HasRate e (fun n => ∏ i ∈ Ico 1 n, (1-g i)) := by
  let W (n : ℕ) := ∏ i ∈ Ico 1 n, (1-g i)
  have pos (n : ℕ) : 0 < W n := Finset.prod_pos fun i hi => sub_pos.mpr (hlt i (mem_Ico.1 hi).1)
  obtain ⟨T,ht⟩ := eventually_atTop.1 (rec.and (eventually_ge_atTop 1))
  refine ⟨e T / W T,div_nonneg (gap T) (pos T).le,eventually_atTop.2 ⟨T,?_⟩⟩
  intro n hn
  change e n ≤ e T / W T * W n
  induction n, hn using Nat.le_induction with
  | base => exact (div_mul_cancel₀ _ (pos T).ne').ge
  | succ n hn ih =>
    have step : W (n+1) = W n * (1-g n) := prod_Ico_succ_top (ht n hn).2 _
    rw [step]
    nlinarith only [(ht n hn).1, mul_le_mul_of_nonneg_left ih (sub_pos.mpr (hlt n (ht n hn).2)).le]


/-- The canonical log rule under the archive's affine-invariant strong growth condition,
for the actual best stored primal-dual gap. -/
theorem log_certificate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {f : E → ℝ} {M r : ℝ} {x v : ℕ → E}
    (conv : Convex ℝ C) (hM : 0 < M) (hr : r ∈ Set.Ico (0:ℝ) 1)
    (growth : Lemmata.FWAffineOpenLoop.IsStrongGrowth C f M r)
    (run : Lemmata.FrankWolfe.IsFWRun C (fderiv ℝ f) x v (etaG logStep)) :
    HasRate (Lemmata.FWAffineOpenLoop.pdGap f x v) (fun n => (etaG logStep n)^(1/(1-r))) := by
  let β := 1/(1-r)
  let g := etaG logStep
  let D := Lemmata.FWAffineOpenLoop.pdGap f x v
  have hb : 0 < β := one_div_pos.2 (sub_pos.mpr hr.2)
  have pos := etaG_pos logStep_isAdmissible.1
  obtain ⟨T,tail⟩ := eventually_atTop.1 (log_properties.2 ((1/2)/β) (by positivity))
  let A := max (D T/g T^β) (2*M^β)
  have hA : 0 ≤ A := (show 0 ≤ 2*M^β by positivity).trans (le_max_right _ _)
  have floor : 2*M^β ≤ A := le_max_right _ _
  refine ⟨A,hA,eventually_atTop.2 ⟨T,?_⟩⟩
  intro n hn
  change D n ≤ A*g n^β
  induction n, hn using Nat.le_induction with
  | base => exact (div_le_iff₀ (Real.rpow_pos_of_pos (pos _) _)).1 (le_max_left _ _)
  | succ n hn ih =>
    let G := fderiv ℝ f (x n) (x n-v n)
    have cases := Lemmata.FWAffineOpenLoop.growth_pd_step (θ:=1/2) conv hM hr
      (by norm_num) (by norm_num) growth run n (pos n)
    have cmp := reciprocal_schedule_step (pos n) (pos (n+1)) hb (tail n hn)
    have gu : g n ≤ 1 := etaG_le_one logStep_isAdmissible.1 n
    have gn : 0 < g n := pos n
    have gp : 0 ≤ g n^β := Real.rpow_nonneg gn.le _
    have c0 : 0 ≤ 1-(1/2)*g n := by linarith
    have threshold : (M*g n/(2*(1/2)))^β = M^β*g n^β := by norm_num [Real.mul_rpow hM.le gn.le]
    by_cases small : G ≤ (M*g n/(2*(1/2)))^β
    · have h := cases.1 small
      change D (n+1) ≤ (M*g n/(2*(1/2)))^β at h
      rw [threshold] at h
      change (1-(1/2)*g n)*g n^β ≤ g (n+1)^β at cmp
      have half : (1/2)*g n^β ≤ g (n+1)^β := by
        nlinarith only [cmp,mul_nonneg (sub_nonneg.mpr gu) gp]
      nlinarith only [h,mul_le_mul_of_nonneg_right floor gp,mul_le_mul_of_nonneg_left half hA]
    · have h := cases.2 (lt_of_not_ge small)
      change D (n+1) ≤ D n-(1-1/2)*(g n*G) at h
      have gap : D n ≤ G := Lemmata.FWAffineOpenLoop.pd_le_gap f x v n
      change (1-(1/2)*g n)*g n^β ≤ g (n+1)^β at cmp
      nlinarith only [h,mul_le_mul_of_nonneg_left gap gn.le,mul_le_mul_of_nonneg_left ih c0,
        mul_le_mul_of_nonneg_left cmp hA]

end Lemmata.FWNonstationary
