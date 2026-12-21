module

public import Lemmata.CliqueDensity.Perturbation
public import Mathlib.Topology.Order.Compact

@[expose] public section

open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace Lemmata.CliqueDensity

/-- The classical convex lower-bound profile `P_N(q) = (N^r / r!) ∏_{i=1}^{r-1} max(1 - i q, 0)`. -/
def convexProfile (r : ℕ) (N q : ℝ) : ℝ :=
  (N ^ r / (Nat.factorial r : ℝ)) * ∏ i ∈ Finset.Ico 1 r, max (1 - (i : ℝ) * q) 0

/-- The product of two nonnegative, antitone, convex functions on `ℝ` is again convex. -/
private lemma convexOn_mul_of_nonneg_antitone {u v : ℝ → ℝ}
    (hu0 : ∀ q, 0 ≤ u q) (hv0 : ∀ q, 0 ≤ v q)
    (hua : Antitone u) (hva : Antitone v)
    (huc : ConvexOn ℝ Set.univ u) (hvc : ConvexOn ℝ Set.univ v) :
    ConvexOn ℝ Set.univ (fun q => u q * v q) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hux := huc.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hvx := hvc.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hux hvx
  have hmul : u (a * x + b * y) * v (a * x + b * y) ≤
      (a * u x + b * u y) * (a * v x + b * v y) :=
    mul_le_mul hux hvx (hv0 _) (add_nonneg (mul_nonneg ha (hu0 x)) (mul_nonneg hb (hu0 y)))
  have hcheb : 0 ≤ (u x - u y) * (v x - v y) := by
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg (sub_nonneg.mpr (hua hxy)) (sub_nonneg.mpr (hva hxy))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hua hyx)) (sub_nonpos.mpr (hva hyx))
  have hid :
      a * (u x * v x) + b * (u y * v y) - (a * u x + b * u y) * (a * v x + b * v y) =
        a * b * ((u x - u y) * (v x - v y)) := by
    have ha' : a = 1 - b := by linarith
    rw [ha']
    ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) hcheb]

private lemma prod_max_props (r : ℕ) :
    (∀ q, 0 ≤ ∏ i ∈ Finset.Ico 1 r, max (1 - (i : ℝ) * q) 0) ∧
    Antitone (fun q => ∏ i ∈ Finset.Ico 1 r, max (1 - (i : ℝ) * q) 0) ∧
    ConvexOn ℝ Set.univ (fun q => ∏ i ∈ Finset.Ico 1 r, max (1 - (i : ℝ) * q) 0) := by
  induction r with
  | zero =>
    refine ⟨fun _ => by simp, fun _ _ _ => by simp, ?_⟩
    simpa using convexOn_const (1 : ℝ) convex_univ
  | succ r ih =>
    cases r with
    | zero =>
      refine ⟨fun _ => by simp, fun _ _ _ => by simp, ?_⟩
      simpa using convexOn_const (1 : ℝ) convex_univ
    | succ k =>
      have hIco : Finset.Ico 1 (k + 1 + 1) = insert (k + 1) (Finset.Ico 1 (k + 1)) := by
        ext i
        simp only [mem_Ico, mem_insert]
        omega
      have hnot : k + 1 ∉ Finset.Ico 1 (k + 1) := by simp
      have hprod (q : ℝ) :
          (∏ i ∈ Finset.Ico 1 (k + 1 + 1), max (1 - (i : ℝ) * q) 0) =
            max (1 - ((k + 1 : ℕ) : ℝ) * q) 0 *
              ∏ i ∈ Finset.Ico 1 (k + 1), max (1 - (i : ℝ) * q) 0 := by
        rw [hIco, prod_insert hnot]
      have hf0 : ∀ q : ℝ, 0 ≤ max (1 - ((k + 1 : ℕ) : ℝ) * q) 0 := fun _ => le_max_right _ _
      have hfa : Antitone (fun q : ℝ => max (1 - ((k + 1 : ℕ) : ℝ) * q) 0) := by
        intro q₁ q₂ hq
        exact max_le_max_right 0 (by nlinarith [show (0 : ℝ) ≤ (k + 1 : ℕ) by positivity])
      have hfc : ConvexOn ℝ Set.univ (fun q : ℝ => max (1 - ((k + 1 : ℕ) : ℝ) * q) 0) := by
        have hlin : ConvexOn ℝ Set.univ (fun q : ℝ => 1 - ((k + 1 : ℕ) : ℝ) * q) := by
          refine ⟨convex_univ, fun x _ y _ a b _ _ hab => ?_⟩
          simp only [smul_eq_mul]
          have ha' : a = 1 - b := by linarith
          rw [ha']
          exact le_of_eq (by ring)
        exact hlin.sup (convexOn_const 0 convex_univ)
      simp_rw [hprod]
      refine ⟨fun q => mul_nonneg (hf0 q) (ih.1 q),
        fun q₁ q₂ hq => mul_le_mul (hfa hq) (ih.2.1 hq) (ih.1 q₂) (hf0 q₁),
        convexOn_mul_of_nonneg_antitone hf0 ih.1 hfa ih.2.1 hfc ih.2.2⟩

/-- `P_N` is convex on all of `ℝ` whenever `N ≥ 0`. -/
lemma convexProfile_convex (r : ℕ) {N : ℝ} (hN : 0 ≤ N) :
    ConvexOn ℝ Set.univ (convexProfile r N) := by
  have hc : 0 ≤ N ^ r / (Nat.factorial r : ℝ) := by positivity
  exact (prod_max_props r).2.2.smul hc

lemma convexProfile_continuous (r : ℕ) (N : ℝ) : Continuous (convexProfile r N) := by
  unfold convexProfile
  fun_prop

lemma choose_mul_factorial (m r : ℕ) :
    m.choose r * r.factorial = ∏ i ∈ Finset.range r, (m - i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [prod_range_succ, Nat.factorial_succ, ← mul_assoc, Nat.choose_succ_right_eq,
      mul_right_comm, ih]

lemma two_mul_choose_two_nat (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  have h := choose_mul_factorial m 2
  rw [Finset.prod_range_succ, Finset.prod_range_one] at h
  simp only [Nat.factorial_two, Nat.sub_zero] at h
  omega

/-- At reciprocal integers `1 / m`, `P_N(1 / m) = C(m, r) * (N / m)^r`. -/
lemma convexProfile_inv_nat (r m : ℕ) (hm : 1 ≤ m) (N : ℝ) :
    convexProfile r N (1 / (m : ℝ)) = (m.choose r : ℝ) * (N / m) ^ r := by
  unfold convexProfile
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  cases r with
  | zero => simp
  | succ r' =>
    by_cases hmr : m < r' + 1
    · have hm_mem : m ∈ Finset.Ico 1 (r' + 1) := mem_Ico.mpr ⟨hm, hmr⟩
      have hzero : max (1 - (m : ℝ) * (1 / (m : ℝ))) 0 = 0 := by
        rw [mul_one_div_cancel hm_pos.ne', sub_self, max_self]
      rw [prod_eq_zero hm_mem hzero, mul_zero, Nat.choose_eq_zero_of_lt hmr, Nat.cast_zero,
        zero_mul]
    · push Not at hmr
      have hprod :
          ∏ i ∈ Finset.Ico 1 (r' + 1), max (1 - (i : ℝ) * (1 / (m : ℝ))) 0 =
            ∏ i ∈ Finset.Ico 1 (r' + 1), (((m - i : ℕ) : ℝ) / m) := by
        refine prod_congr rfl fun i hi => ?_
        have hir : i < r' + 1 := (mem_Ico.mp hi).2
        have him : i ≤ m := le_trans hir.le hmr
        have heq : 1 - (i : ℝ) * (1 / (m : ℝ)) = ((m - i : ℕ) : ℝ) / m := by
          rw [Nat.cast_sub him]
          field_simp [hm_pos.ne']
        rw [heq, max_eq_left (by positivity)]
      rw [hprod]
      have hnat : m * ∏ i ∈ Finset.Ico 1 (r' + 1), (m - i) =
          m.choose (r' + 1) * (r' + 1).factorial := by
        rw [choose_mul_factorial, range_eq_Ico]
        have hsplit : Finset.Ico 0 (r' + 1) = insert 0 (Finset.Ico 1 (r' + 1)) := by
          ext i; simp only [mem_Ico, mem_insert]; omega
        rw [hsplit, prod_insert (by simp), Nat.sub_zero]
      have hreal : (m : ℝ) * ∏ i ∈ Finset.Ico 1 (r' + 1), ((m - i : ℕ) : ℝ) =
          (m.choose (r' + 1) : ℝ) * (Nat.factorial (r' + 1) : ℝ) := by
        exact_mod_cast hnat
      have hdiv : ∏ i ∈ Finset.Ico 1 (r' + 1), (((m - i : ℕ) : ℝ) / m) =
          (∏ i ∈ Finset.Ico 1 (r' + 1), ((m - i : ℕ) : ℝ)) / (m : ℝ) ^ r' := by
        rw [prod_div_distrib, prod_const, Nat.card_Ico, Nat.add_sub_cancel]
      have hfac_pos : (0 : ℝ) < Nat.factorial (r' + 1) := by positivity
      have hm_pow : (m : ℝ) ^ (r' + 1) = (m : ℝ) * (m : ℝ) ^ r' := by
        rw [pow_succ, mul_comm]
      rw [hdiv, div_pow, hm_pow]
      field_simp [hm_pos.ne', hfac_pos.ne']
      calc
        N ^ (r' + 1) * (∏ i ∈ Finset.Ico 1 (r' + 1), ((m - i : ℕ) : ℝ)) * (m : ℝ)
            = N ^ (r' + 1) * ((m : ℝ) * ∏ i ∈ Finset.Ico 1 (r' + 1), ((m - i : ℕ) : ℝ)) := by
              ring
        _ = N ^ (r' + 1) * ((m.choose (r' + 1) : ℝ) * (Nat.factorial (r' + 1) : ℝ)) := by
              rw [hreal]
        _ = N ^ (r' + 1) * (Nat.factorial (r' + 1) : ℝ) * (m.choose (r' + 1) : ℝ) := by ring

/-- Proof of **Lemma** (`ConvexCliqueBound`) by applying `SupportUniformClique` on the simplex. -/
lemma convex_clique_bound_proof : ConvexCliqueBound := by
  intro V _ _ G _ x hx N hN hS r hr
  let K : Set (V → ℝ) := {y | (∀ v, 0 ≤ y v) ∧ (∑ v, y v) = N}
  let Φ : (ℕ → ℝ) → ℝ := fun c => c r - convexProfile r N (1 - 2 * c 2 / N ^ 2)
  let g : (ℕ → ℝ) →ᵃ[ℝ] ℝ :=
    { toFun := fun c => c 1 - N
      linear := LinearMap.proj 1
      map_vadd' := fun _ _ => by simp; ring }
  have hΦ_conc : ConcaveOn ℝ Set.univ Φ := by
    refine ⟨convex_univ, fun c₁ _ c₂ _ a b ha hb hab => ?_⟩
    simp only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have haff :
        1 - 2 * (a * c₁ 2 + b * c₂ 2) / N ^ 2 =
          a * (1 - 2 * c₁ 2 / N ^ 2) + b * (1 - 2 * c₂ 2 / N ^ 2) := by
      have ha' : a = 1 - b := by linarith
      rw [ha']
      ring
    have hconv := (convexProfile_convex r hN.le).2
      (Set.mem_univ (1 - 2 * c₁ 2 / N ^ 2)) (Set.mem_univ (1 - 2 * c₂ 2 / N ^ 2)) ha hb hab
    simp only [smul_eq_mul] at hconv
    rw [haff]
    linarith
  have hΦ_cont : Continuous (fun y : V → ℝ => Φ (countCliques G y)) := by
    have h1 := countCliques_continuous G r
    have h2 := countCliques_continuous G 2
    have h3 := (convexProfile_continuous r N).comp
      (show Continuous (fun y : V → ℝ => 1 - 2 * countCliques G y 2 / N ^ 2) by fun_prop)
    exact h1.sub h3
  have hK_compact : IsCompact K := by
    have hK_eq : K = Set.Icc (0 : V → ℝ) (fun _ => N) ∩ {y | (∑ v, y v) = N} := by
      ext y
      constructor
      · rintro ⟨hy, hSy⟩
        exact ⟨⟨hy, fun v => (single_le_sum (f := y) (fun u _ => hy u) (mem_univ v)).trans hSy.le⟩,
          hSy⟩
      · rintro ⟨⟨hy, _⟩, hSy⟩
        exact ⟨hy, hSy⟩
    rw [hK_eq]
    exact isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  have hxK : x ∈ K := ⟨hx, hS⟩
  obtain ⟨z, hzK, hzmin⟩ := hK_compact.exists_isMinOn ⟨x, hxK⟩ hΦ_cont.continuousOn
  have hM_compact : IsCompact (K ∩ {y | Φ (countCliques G y) = Φ (countCliques G z)}) :=
    hK_compact.inter_right (isClosed_eq hΦ_cont continuous_const)
  have henergy_cont : Continuous (fun y : V → ℝ => ∑ v, (y v) ^ 2) := by fun_prop
  obtain ⟨xhat, ⟨hxhatK, hxhat_eq⟩, hxhat_max⟩ :=
    hM_compact.exists_isMaxOn ⟨z, hzK, rfl⟩ henergy_cont.continuousOn
  have hD_eq : ∀ y : V → ℝ,
      (y ∈ Set.univ ∧ (∀ v, 0 ≤ y v) ∧ g (countCliques G y) = 0) ↔ y ∈ K := by
    intro y
    simp only [Set.mem_univ, true_and, g, AffineMap.coe_mk, countCliques_one, sub_eq_zero, K,
      Set.mem_ofPred_eq]
  have ⟨hclique, hunif⟩ := support_uniform_clique_proof G Set.univ isOpen_univ Φ hΦ_conc g xhat
    ((hD_eq xhat).mpr hxhatK)
    (fun y hy => hxhat_eq.le.trans (hzmin ((hD_eq y).mp hy)))
    (fun y hy heq => hxhat_max ⟨(hD_eq y).mp hy, heq.trans hxhat_eq⟩)
  obtain ⟨m, hm, hcounts⟩ :=
    countCliques_uniform_clique G hxhatK.1 hN hxhatK.2 hclique hunif
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hC2 : countCliques G xhat 2 = (m.choose 2 : ℝ) * (N / m) ^ 2 := hcounts 2
  have hCr : countCliques G xhat r = (m.choose r : ℝ) * (N / m) ^ r := hcounts r
  have hchoose2 : 2 * (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
    have hnat : 2 * m.choose 2 = m * (m - 1) := two_mul_choose_two_nat m
    have hcast : (2 * m.choose 2 : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one] at hcast
    linarith
  have hq : 1 - 2 * countCliques G xhat 2 / N ^ 2 = 1 / (m : ℝ) := by
    rw [hC2]
    field_simp [hN.ne', hm_pos.ne']
    nlinarith [hchoose2]
  have hΦ_xhat : Φ (countCliques G xhat) = 0 := by
    dsimp only [Φ]
    rw [hq, convexProfile_inv_nat r m hm N, hCr, sub_self]
  have hle : Φ (countCliques G xhat) ≤ Φ (countCliques G x) :=
    hxhat_eq.le.trans (hzmin hxK)
  dsimp only [Φ, convexProfile] at hle hΦ_xhat
  linarith

end Lemmata.CliqueDensity
