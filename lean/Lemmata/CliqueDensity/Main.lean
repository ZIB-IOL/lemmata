module

public import Lemmata.CliqueDensity.ConvexBound
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace Lemmata.CliqueDensity

/-! ### Parameter bijection for Reiher's theorem -/

/-- The ratio `q_k(b) = (k + b^2) / (k + b)^2` relating edge density to `(k, b)`. -/
private def ratio (k : ℕ) (b : ℝ) : ℝ :=
  ((k : ℝ) + b ^ 2) / ((k : ℝ) + b) ^ 2

private lemma ratio_strictAntiOn {k : ℕ} (hk : 1 ≤ k) :
    StrictAntiOn (ratio k) (Set.Icc (0 : ℝ) 1) := by
  intro s hs t ht hst
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hks : 0 < (k : ℝ) + s := by linarith [hs.1]
  have hkt : 0 < (k : ℝ) + t := by linarith [ht.1]
  have hnum : 0 < (k : ℝ) * (t - s) * (((k : ℝ) + t) * (1 - s) + ((k : ℝ) + s) * (1 - t)) := by
    have h1 : 0 < t - s := sub_pos.mpr hst
    have h2 : 0 < ((k : ℝ) + t) * (1 - s) := mul_pos hkt (by linarith [ht.2, hst])
    have h3 : 0 ≤ ((k : ℝ) + s) * (1 - t) := mul_nonneg hks.le (sub_nonneg.mpr ht.2)
    positivity
  have hdiff : ratio k s - ratio k t =
      (k : ℝ) * (t - s) * (((k : ℝ) + t) * (1 - s) + ((k : ℝ) + s) * (1 - t)) /
        (((k : ℝ) + s) ^ 2 * ((k : ℝ) + t) ^ 2) := by
    unfold ratio
    field_simp [hks.ne', hkt.ne']
    ring
  have hpos : 0 < ratio k s - ratio k t := by
    rw [hdiff]
    positivity
  linarith

private lemma ratio_zero {k : ℕ} (hk : 1 ≤ k) : ratio k 0 = 1 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  unfold ratio
  field_simp [hk_pos.ne']
  ring

private lemma ratio_one {k : ℕ} (hk : 1 ≤ k) : ratio k 1 = 1 / ((k : ℝ) + 1) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  unfold ratio
  field_simp [show (k : ℝ) + 1 ≠ 0 by linarith]

private lemma ratio_mem_Ioc {k : ℕ} (hk : 1 ≤ k) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    1 / ((k : ℝ) + 1) < ratio k b ∧ ratio k b ≤ 1 / (k : ℝ) := by
  have hanti := ratio_strictAntiOn hk
  refine ⟨?_, ?_⟩
  · rw [← ratio_one hk]
    exact hanti ⟨hb0, hb1.le⟩ ⟨by norm_num, le_rfl⟩ hb1
  · rw [← ratio_zero hk]
    rcases hb0.eq_or_lt with rfl | hpos
    · exact le_rfl
    · exact (hanti ⟨le_rfl, by norm_num⟩ ⟨hb0, hb1.le⟩ hpos).le

private lemma ratio_mem_Ioo {k : ℕ} (hk : 1 ≤ k) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    1 / ((k : ℝ) + 1) < ratio k b ∧ ratio k b < 1 / (k : ℝ) := by
  have hanti := ratio_strictAntiOn hk
  exact ⟨(ratio_one hk) ▸ hanti ⟨hb0.le, hb1.le⟩ ⟨by norm_num, le_rfl⟩ hb1,
    (ratio_zero hk) ▸ hanti ⟨le_rfl, by norm_num⟩ ⟨hb0.le, hb1.le⟩ hb0⟩

private lemma two_mul_choose_two_real (k : ℕ) :
    2 * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
  cases k with
  | zero => simp
  | succ k =>
    have hnat : 2 * (k + 1).choose 2 = (k + 1) * k := by
      simpa using two_mul_choose_two_nat (k + 1)
    have hcast : (2 * (k + 1).choose 2 : ℝ) = (((k + 1) * k : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast ⊢
    linarith

private lemma params_iff_ratio {n e : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : 1 ≤ k)
    {a b : ℝ} (ha : 0 < a) (hb0 : 0 ≤ b) :
    ((k : ℝ) + b = (n : ℝ) / a ∧ (k.choose 2 : ℝ) + k * b = (e : ℝ) / a ^ 2) ↔
      (a = (n : ℝ) / ((k : ℝ) + b) ∧ ratio k b = 1 - 2 * (e : ℝ) / (n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hkb_pos : 0 < (k : ℝ) + b := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    linarith
  have ha_iff : (k : ℝ) + b = (n : ℝ) / a ↔ a = (n : ℝ) / ((k : ℝ) + b) := by
    rw [eq_div_iff ha.ne', eq_div_iff hkb_pos.ne', mul_comm]
  constructor
  · rintro ⟨h1, h2⟩
    have ha_eq := ha_iff.mp h1
    refine ⟨ha_eq, ?_⟩
    rw [ha_eq] at h2
    unfold ratio
    have hch := two_mul_choose_two_real k
    field_simp [hn_pos.ne', hkb_pos.ne'] at h2 ⊢
    nlinarith
  · rintro ⟨ha_eq, hr⟩
    refine ⟨ha_iff.mpr ha_eq, ?_⟩
    rw [ha_eq]
    unfold ratio at hr
    have hch := two_mul_choose_two_real k
    field_simp [hn_pos.ne', hkb_pos.ne'] at hr ⊢
    nlinarith

private lemma existsUnique_reiher_params {n e : ℕ} (hn : 1 ≤ n) (he : 2 * e ≤ n * (n - 1)) :
    ∃! p : ℕ × ℝ × ℝ,
      1 ≤ p.1 ∧ 0 < p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.2 < 1 ∧
      (p.1 : ℝ) + p.2.2 = (n : ℝ) / p.2.1 ∧
      (p.1.choose 2 : ℝ) + p.1 * p.2.2 = (e : ℝ) / p.2.1 ^ 2 := by
  let y : ℝ := 1 - 2 * (e : ℝ) / (n : ℝ) ^ 2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have he_real : 2 * (e : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
    have hcast : (2 * e : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast he
    rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one] at hcast
    linarith
  have hy_pos : 0 < y := by
    dsimp only [y]
    have : 2 * (e : ℝ) / (n : ℝ) ^ 2 ≤ ((n : ℝ) - 1) / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hn_pos]
      nlinarith
    have : ((n : ℝ) - 1) / (n : ℝ) = 1 - 1 / (n : ℝ) := by field_simp [hn_pos.ne']
    have : 0 < 1 / (n : ℝ) := by positivity
    linarith
  have hy_le : y ≤ 1 := by
    dsimp only [y]
    have : 0 ≤ 2 * (e : ℝ) / (n : ℝ) ^ 2 := by positivity
    linarith
  let k : ℕ := Nat.floor (1 / y)
  have hk_ge : 1 ≤ k := Nat.le_floor (by rw [Nat.cast_one, one_le_div hy_pos]; exact hy_le)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk_ge
  have hy_hi : y ≤ 1 / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    have := Nat.floor_le (show (0 : ℝ) ≤ 1 / y by positivity)
    rw [le_div_iff₀ hy_pos] at this
    linarith
  have hy_lo : 1 / ((k : ℝ) + 1) < y := by
    rw [div_lt_iff₀ (by positivity)]
    have := Nat.lt_floor_add_one (1 / y)
    rw [div_lt_iff₀ hy_pos] at this
    linarith
  have hcont : ContinuousOn (ratio k) (Set.Icc 0 1) := by
    intro b hb
    refine ContinuousAt.continuousWithinAt ?_
    unfold ratio
    have hkb : 0 < (k : ℝ) + b := by linarith [hb.1]
    have hne : ((k : ℝ) + b) ^ 2 ≠ 0 := by positivity
    fun_prop (disch := assumption)
  have hy_mem : y ∈ Set.Icc (ratio k 1) (ratio k 0) := by
    rw [ratio_one hk_ge, ratio_zero hk_ge]
    exact ⟨hy_lo.le, hy_hi⟩
  obtain ⟨b, ⟨hb0, hb1_le⟩, hb_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont hy_mem
  have hb1 : b < 1 := lt_of_le_of_ne hb1_le fun h => by
    rw [h, ratio_one hk_ge] at hb_eq
    linarith
  let a : ℝ := (n : ℝ) / ((k : ℝ) + b)
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  refine ⟨(k, a, b), ?_, ?_⟩
  · refine ⟨hk_ge, ha_pos, hb0, hb1, ?_⟩
    exact (params_iff_ratio hn hk_ge ha_pos hb0).mpr ⟨rfl, hb_eq⟩
  · rintro ⟨k', a', b'⟩ ⟨hk', ha', hb'0, hb'1, h1, h2⟩
    obtain ⟨ha'_eq, hr'⟩ := (params_iff_ratio hn hk' ha' hb'0).mp ⟨h1, h2⟩
    obtain ⟨hlo', hhi'⟩ := ratio_mem_Ioc hk' hb'0 hb'1
    rw [hr'] at hlo' hhi'
    have hk_eq : k' = k := by
      have h1' : (k' : ℝ) ≤ 1 / y := by
        rw [le_div_iff₀ hy_pos]
        have hk'_pos : (0 : ℝ) < k' := by exact_mod_cast hk'
        rw [le_div_iff₀ hk'_pos] at hhi'
        linarith
      have h2' : 1 / y < (k' : ℝ) + 1 := by
        rw [div_lt_iff₀ hy_pos]
        rw [div_lt_iff₀ (by positivity)] at hlo'
        linarith
      exact (Nat.floor_eq_iff (show (0 : ℝ) ≤ 1 / y by positivity)).mpr ⟨h1', h2'⟩ |>.symm
    subst hk_eq
    have hb_eq' : b' = b :=
      (ratio_strictAntiOn hk').injOn ⟨hb'0, hb'1.le⟩ ⟨hb0, hb1.le⟩ (hr'.trans hb_eq.symm)
    subst hb_eq'
    exact Prod.ext rfl (Prod.ext ha'_eq rfl)

/-! ### Vertex-weighted clique density bound -/

/-- Proof of the vertex-weighted clique density bound (`WeightedCliqueDensity`). -/
lemma weighted_clique_density_proof : WeightedCliqueDensity := by
  intro V _ _ G _ w hw k r hk hr b hb hSw hEw
  let F : ℕ → (ℕ → ℝ) → ℝ := fun j c => c j - k.choose j - k.choose (j - 1) * (c 1 - k)
  let g : (ℕ → ℝ) →ᵃ[ℝ] ℝ :=
    { toFun := F 2
      linear := LinearMap.proj 2 - (k : ℝ) • LinearMap.proj 1
      map_vadd' := fun c v => by
        simp only [F, vadd_eq_add, Pi.add_apply, LinearMap.sub_apply, LinearMap.proj_apply,
          LinearMap.smul_apply, smul_eq_mul, show (2 : ℕ) - 1 = 1 by decide, Nat.choose_one_right]
        ring }
  let K : Set (V → ℝ) :=
    {y | (∀ v, 0 ≤ y v) ∧ (∑ v, y v) ∈ Set.Icc (k : ℝ) (k + 1) ∧ g (countCliques G y) = 0}
  have hF_cont (j : ℕ) : Continuous (fun y : V → ℝ => F j (countCliques G y)) := by
    have h1 := countCliques_continuous G j
    have h2 := countCliques_continuous G 1
    dsimp only [F]
    fun_prop
  have hK_compact : IsCompact K := by
    have hK_eq : K = Set.Icc (0 : V → ℝ) (fun _ => (k : ℝ) + 1) ∩
        ((fun y : V → ℝ => ∑ v, y v) ⁻¹' Set.Icc (k : ℝ) (k + 1) ∩
          {y | g (countCliques G y) = 0}) := by
      ext y
      constructor
      · rintro ⟨hy, hS, hE⟩
        exact ⟨⟨hy, fun v => (single_le_sum (f := y) (fun u _ => hy u) (mem_univ v)).trans hS.2⟩,
          hS, hE⟩
      · rintro ⟨⟨hy, _⟩, hS, hE⟩
        exact ⟨hy, hS, hE⟩
    rw [hK_eq]
    exact isCompact_Icc.inter_right
      ((isClosed_Icc.preimage (show Continuous (fun y : V → ℝ => ∑ v, y v) by fun_prop)).inter
        (isClosed_eq (hF_cont 2) continuous_const))
  have hwK : w ∈ K := by
    refine ⟨hw, ⟨by linarith [hb.1], by linarith [hb.2]⟩, ?_⟩
    simp only [g, AffineMap.coe_mk, F, countCliques_one, hSw, hEw,
      show (2 : ℕ) - 1 = 1 by decide, Nat.choose_one_right]
    ring
  obtain ⟨z, hzK, hzmin⟩ := hK_compact.exists_isMinOn ⟨w, hwK⟩ (hF_cont r).continuousOn
  have hM_compact : IsCompact (K ∩ {y | F r (countCliques G y) = F r (countCliques G z)}) :=
    hK_compact.inter_right (isClosed_eq (hF_cont r) continuous_const)
  have henergy_cont : Continuous (fun y : V → ℝ => ∑ v, (y v) ^ 2) := by fun_prop
  obtain ⟨x, ⟨hxK, hx_eq⟩, hx_max⟩ :=
    hM_compact.exists_isMaxOn ⟨z, hzK, rfl⟩ henergy_cont.continuousOn
  have hFr_le : F r (countCliques G x) ≤ F r (countCliques G w) :=
    hx_eq.le.trans (hzmin hwK)
  -- Rule out the interior `k < ∑ x < k + 1` using Fact 2.
  have hbdry : (∑ v, x v) = k ∨ (∑ v, x v) = (k : ℝ) + 1 := by
    rcases hxK.2.1.1.eq_or_lt with hlo | hlo
    · exact Or.inl hlo.symm
    rcases hxK.2.1.2.eq_or_lt with hhi | hhi
    · exact Or.inr hhi
    exfalso
    let U : Set (V → ℝ) := {y | (∑ v, y v) ∈ Set.Ioo (k : ℝ) (k + 1)}
    have hU : IsOpen U :=
      isOpen_Ioo.preimage (show Continuous (fun y : V → ℝ => ∑ v, y v) by fun_prop)
    have hFr_conc : ConcaveOn ℝ Set.univ (F r) := by
      refine ⟨convex_univ, fun c₁ _ c₂ _ a b _ _ hab => ?_⟩
      simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have ha' : a = 1 - b := by linarith
      rw [ha']
      exact le_of_eq (by ring)
    have hD_sub : ∀ y, (y ∈ U ∧ (∀ v, 0 ≤ y v) ∧ g (countCliques G y) = 0) → y ∈ K := by
      rintro y ⟨hyU, hy0, hyE⟩
      exact ⟨hy0, ⟨hyU.1.le, hyU.2.le⟩, hyE⟩
    have ⟨hclique, hunif⟩ := support_uniform_clique_proof G U hU (F r) hFr_conc g x
      ⟨⟨hlo, hhi⟩, hxK.1, hxK.2.2⟩
      (fun y hy => hx_eq.le.trans (hzmin (hD_sub y hy)))
      (fun y hy heq => hx_max ⟨hD_sub y hy, heq.trans hx_eq⟩)
    let b' : ℝ := (∑ v, x v) - k
    have hb'0 : 0 < b' := sub_pos.mpr hlo
    have hb'1 : b' < 1 := by dsimp only [b']; linarith
    have hS_pos : 0 < ∑ v, x v := by
      have : (0 : ℝ) < k := by exact_mod_cast hk
      linarith
    obtain ⟨m, hm, hcounts⟩ := countCliques_uniform_clique G hxK.1 hS_pos rfl hclique hunif
    have hC2 : countCliques G x 2 = (m.choose 2 : ℝ) * ((∑ v, x v) / m) ^ 2 := hcounts 2
    have hE : countCliques G x 2 = k.choose 2 + k * b' := by
      have hg0 := hxK.2.2
      simp only [g, AffineMap.coe_mk, F, countCliques_one,
        show (2 : ℕ) - 1 = 1 by decide, Nat.choose_one_right] at hg0
      dsimp only [b']
      linarith
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hsum_eq : ∑ v, x v = (k : ℝ) + b' := by dsimp only [b']; ring
    have hm_ratio : 1 / (m : ℝ) = ratio k b' := by
      rw [hsum_eq] at hC2
      have heq : (m.choose 2 : ℝ) * (((k : ℝ) + b') / m) ^ 2 = k.choose 2 + k * b' := by
        linarith
      unfold ratio
      have hch_m := two_mul_choose_two_real m
      have hch_k := two_mul_choose_two_real k
      have hkb_pos : 0 < (k : ℝ) + b' := by linarith
      field_simp [hm_pos.ne', hkb_pos.ne'] at heq ⊢
      nlinarith
    obtain ⟨hlo_r, hhi_r⟩ := ratio_mem_Ioo hk hb'0 hb'1
    rw [← hm_ratio] at hlo_r hhi_r
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hkm : (k : ℝ) < m := by
      rw [one_div_lt_one_div hm_pos hk_pos] at hhi_r
      exact hhi_r
    have hmk1 : (m : ℝ) < (k : ℝ) + 1 := by
      rw [one_div_lt_one_div (by positivity) hm_pos] at hlo_r
      exact hlo_r
    have hkm_nat : k < m := by exact_mod_cast hkm
    have hmk1_nat : m < k + 1 := by exact_mod_cast hmk1
    omega
  -- At either integer endpoint, apply the classical convex bound `ConvexCliqueBound`.
  have hFr_nonneg : 0 ≤ F r (countCliques G x) := by
    have hE0 := hxK.2.2
    simp only [g, AffineMap.coe_mk, F, countCliques_one,
      show (2 : ℕ) - 1 = 1 by decide, Nat.choose_one_right] at hE0
    have hbound_endpoint : ∀ N : ℕ, 1 ≤ N → (∑ v, x v) = N →
        countCliques G x 2 = N.choose 2 → (N.choose r : ℝ) ≤ countCliques G x r := by
      intro N hN hSN hEN
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
      have hconv := convex_clique_bound_proof G x hxK.1 N hN_pos hSN r hr
      have hq : 1 - 2 * countCliques G x 2 / (N : ℝ) ^ 2 = 1 / (N : ℝ) := by
        rw [hEN]
        have hch := two_mul_choose_two_real N
        field_simp [hN_pos.ne']
        nlinarith
      have hprof : convexProfile r (N : ℝ) (1 / (N : ℝ)) = (N.choose r : ℝ) := by
        rw [convexProfile_inv_nat r N hN (N : ℝ), div_self hN_pos.ne', one_pow, mul_one]
      dsimp only [convexProfile] at hprof
      rw [hq, hprof] at hconv
      exact hconv
    rcases hbdry with hS0 | hS1
    · have hE : countCliques G x 2 = k.choose 2 := by rw [hS0] at hE0; linarith
      have hCr := hbound_endpoint k hk hS0 hE
      dsimp only [F]
      rw [countCliques_one, hS0]
      linarith
    · have hpascal : ∀ j : ℕ, 1 ≤ j →
          ((k + 1).choose j : ℝ) = k.choose j + k.choose (j - 1) := by
        intro j hj
        cases j with
        | zero => omega
        | succ j => rw [Nat.choose_succ_succ, Nat.cast_add, add_comm, Nat.succ_sub_one]
      have hS1' : ∑ v, x v = ((k + 1 : ℕ) : ℝ) := by push_cast; exact hS1
      have hE : countCliques G x 2 = ((k + 1).choose 2 : ℝ) := by
        rw [hS1] at hE0
        rw [hpascal 2 (by decide), show (2 : ℕ) - 1 = 1 by decide, Nat.choose_one_right]
        linarith
      have hCr := hbound_endpoint (k + 1) (Nat.succ_pos k) hS1' hE
      rw [hpascal r (by omega)] at hCr
      dsimp only [F]
      rw [countCliques_one, hS1]
      linarith
  dsimp only [F] at hFr_le hFr_nonneg
  rw [countCliques_one, countCliques_one, hSw] at hFr_le
  rw [countCliques_one] at hFr_nonneg
  linarith

/-! ### Unweighted Reiher's clique density theorem -/

private lemma card_cliqueFinset_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.cliqueFinset 2).card = G.edgeFinset.card := by
  symm
  refine Finset.card_bij (fun e _ => e.toFinset) ?_ ?_ ?_
  · intro e he
    have he' : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := he'
      have hne : u ≠ v := hadj.ne
      rw [mem_cliqueFinset_iff, isNClique_iff]
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Sym2.mem_toFinset, Sym2.mem_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hadj
        · exact hadj.symm
        · exact (hab rfl).elim
      · rw [Sym2.toFinset_mk_eq]
        exact card_pair hne
  · intro e₁ _ e₂ _ h
    ext x
    have hx := Finset.ext_iff.mp h x
    simpa [Sym2.mem_toFinset] using hx
  · intro Q hQ
    obtain ⟨hc, hcard⟩ := mem_cliqueFinset_iff.mp hQ
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
    have hadj : G.Adj u v := hc (mem_insert_self u {v}) (mem_insert_of_mem (mem_singleton_self v)) huv
    refine ⟨s(u, v), G.mem_edgeFinset.mpr hadj, ?_⟩
    simp [Sym2.toFinset_mk_eq]

private lemma countCliques_const {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) (j : ℕ) :
    countCliques G (fun _ => c) j = ((G.cliqueFinset j).card : ℝ) * c ^ j := by
  unfold countCliques
  calc
    ∑ Q ∈ G.cliqueFinset j, ∏ _v ∈ Q, c
        = ∑ Q ∈ G.cliqueFinset j, c ^ j :=
          sum_congr rfl fun Q hQ => by rw [prod_const, (mem_cliqueFinset_iff.mp hQ).card_eq]
    _ = ((G.cliqueFinset j).card : ℝ) * c ^ j := by rw [sum_const, nsmul_eq_mul]

/-- Proof of **Theorem 1** (`ReiherCliqueDensity`). -/
lemma reiher_clique_density_proof : ReiherCliqueDensity := by
  intro V _ _ _ G _
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  have he_le : 2 * G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) := by
    have h1 : G.edgeFinset.card ≤ (Fintype.card V).choose 2 := by
      rw [← card_cliqueFinset_two G]
      exact G.card_cliqueFinset_le
    have h2 : 2 * (Fintype.card V).choose 2 = Fintype.card V * (Fintype.card V - 1) :=
      two_mul_choose_two_nat (Fintype.card V)
    omega
  refine ⟨existsUnique_reiher_params hn he_le, ?_⟩
  intro k a b ⟨hk, ha, hb0, hb1, hS, hE⟩ r hr
  have hwt := weighted_clique_density_proof G (fun _ => 1 / a) (fun _ => by positivity)
    k r hk hr b ⟨hb0, hb1.le⟩
    (by simp only [sum_const, card_univ, nsmul_eq_mul]; rw [hS]; ring)
    (by
      rw [countCliques_const, card_cliqueFinset_two, hE]
      field_simp [ha.ne'])
  rw [countCliques_const] at hwt
  have ha_pow : 0 < a ^ r := pow_pos ha r
  have hmul := mul_le_mul_of_nonneg_right hwt ha_pow.le
  have hcancel : ((G.cliqueFinset r).card : ℝ) * (1 / a) ^ r * a ^ r =
      ((G.cliqueFinset r).card : ℝ) := by
    rw [one_div, inv_pow]
    field_simp [ha_pow.ne']
  linarith

-- DOCS_BEGIN_MAIN
/-- Reiher's clique density theorem for nonempty finite simple graphs. -/
theorem reiher_clique_density : ReiherCliqueDensity :=
  reiher_clique_density_proof

/-- Vertex-weighted form of Reiher's clique density bound. -/
theorem weighted_clique_density : WeightedCliqueDensity :=
  weighted_clique_density_proof

/-- Positive-weight support of a norm-maximal minimizer is a uniformly weighted clique. -/
theorem support_uniform_clique : SupportUniformClique :=
  support_uniform_clique_proof

/-- Classical convex lower bound on weighted `r`-clique counts. -/
theorem convex_clique_bound : ConvexCliqueBound :=
  convex_clique_bound_proof
-- DOCS_END_MAIN

end Lemmata.CliqueDensity
