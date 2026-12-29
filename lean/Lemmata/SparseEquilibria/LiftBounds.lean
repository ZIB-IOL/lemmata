module

public import Lemmata.SparseEquilibria.StrictPoint

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Bounds on the lifted polytope of `thm:tables` (`app:score`, linear implementation)

"Evaluating at the strict point bounds every multiplier by a polynomial." "Thus `U` is a linear
function of the variables and bounded by a constant."

For a point `p` of `InLift R A L` with `P = R.poly ⊆ [0,1]^n`, `n > 0`:
* `InLift.law_le_one`, `reach_le_one`, `av_le_one`, `X_bounds`, `dd_bounds`: the law, the reaches
  and the scaled `x`, `d` lie in `[0,1]`, the scaled `x` in `[0, a_v]`, `a_w d_w` in `[0, a_w]`;
* `InLift.dual_eval`: the duality identity at any `w`,
  `a_v h_v − ⟨w, a_v t_v⟩_n = μ₀ + Σ_j μ_j (β_j − ⟨α_j, w⟩)`;
* **`InLift.mult_bound`**: at `w⁰` with slack `ζ` in every row, `μ₀ + ζ Σ_j μ_j ≤ 7 a_v`
  (`h ≤ 4`, `|⟨w⁰, t⟩_n| ≤ 3`); hence `μ₀ ≤ 7`, `μ_j ≤ 7/ζ` and `h ≥ −3` (`hh_ge`);
* `Lines.cap`: `|lo| + |α₀|(|l| + |r|) + |β₀|`; a scaled score between `a · lo` and the first
  line at an argument in `[l a, r a]` has `|g| ≤ a · cap` (`Lines.abs_le_cap`): `gp_abs`,
  `gq_abs`, `rr_abs`;
* **`InLift.U_abs`**: `|U(p)(ι, Θ)| ≤ UCap L = H 2^H (cap₊ + cap₋ + cap_q + 8c) + 2^H cap_r`,
  a constant of `L` (for `L = devLines H`, of `H` alone);
* **`InLift.coord_bound`**: every coordinate of `p` is at most `coordCap L ζ = 7 + 7/ζ + caps` in
  absolute value.
-/

open Real Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse

variable {n H m : ℕ}

/-! ### Scaled scores between their bounds -/

/-- `|m_𝒜| + |α₀| (|l| + |r|) + |β₀|` for the first line `α₀ u + β₀` of the family. -/
def Lines.cap {f : ℝ → ℝ} {l r ε : ℝ} (F : Lines f l r ε) : ℝ :=
  |F.lo| + |((F.A ⟨0, F.pos⟩).1 : ℝ)| * (|l| + |r|) + |((F.A ⟨0, F.pos⟩).2 : ℝ)|

lemma Lines.cap_nonneg {f : ℝ → ℝ} {l r ε : ℝ} (F : Lines f l r ε) : 0 ≤ F.cap := by
  unfold Lines.cap; positivity

/-- A scaled score between `a · m_𝒜` and the lines, at a scaled argument in `[l a, r a]`. -/
lemma Lines.abs_le_cap {f : ℝ → ℝ} {l r ε : ℝ} (F : Lines f l r ε) {g au a : ℝ} (ha : 0 ≤ a)
    (hl : l * a ≤ au) (hr : au ≤ r * a) (hle : ∀ j, g ≤ lineScaled (F.A j) au a)
    (hge : a * F.lo ≤ g) : |g| ≤ a * F.cap := by
  set q1 : ℝ := ((F.A ⟨0, F.pos⟩).1 : ℝ)
  set q2 : ℝ := ((F.A ⟨0, F.pos⟩).2 : ℝ)
  have hau : |au| ≤ (|l| + |r|) * a := by
    rw [abs_le]
    constructor
    · nlinarith [neg_abs_le l, abs_nonneg r]
    · nlinarith [le_abs_self r, abs_nonneg l]
  have h0 : g ≤ q1 * au + q2 * a := hle ⟨0, F.pos⟩
  have h1 : q1 * au ≤ |q1| * ((|l| + |r|) * a) :=
    le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hau (abs_nonneg _))
  have h2 : q2 * a ≤ |q2| * a := mul_le_mul_of_nonneg_right (le_abs_self _) ha
  have h3 : -(a * |F.lo|) ≤ a * F.lo := by nlinarith [neg_abs_le F.lo]
  have e : a * F.cap = a * |F.lo| + |q1| * ((|l| + |r|) * a) + |q2| * a := by
    unfold Lines.cap; ring
  have p1 : 0 ≤ a * |F.lo| := mul_nonneg ha (abs_nonneg _)
  have p2 : 0 ≤ |q1| * ((|l| + |r|) * a) := by positivity
  have p3 : 0 ≤ |q2| * a := by positivity
  rw [abs_le, e]
  constructor <;> linarith

/-! ### Bounds on the coordinates -/

section Bounds
variable {R : Rows n m} {A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)} {ε : ℝ}
  {L : ScoreLines ε (dLow H) (Fintype.card (Table H) + 1)} {p : Lift n H m}

lemma InLift.law_le_one (hp : InLift R A L p) (ι : Addr n H) (θ : Table H) : p.law ι θ ≤ 1 := by
  rw [← hp.law_sum ι]
  exact single_le_sum (fun φ _ => (hp.law_pos ι φ).le) (mem_univ θ)

lemma InLift.reach_le_one (hp : InLift R A L p) (ι : Addr n H) (s o : Signs H) (k : ℕ) :
    reach (p.law ι) s o k ≤ 1 := by
  rw [← hp.law_sum ι]
  exact sum_le_sum fun θ _ => by split_ifs <;> [exact le_rfl; exact (hp.law_pos ι θ).le]

lemma InLift.av_le_one (hp : InLift R A L p) (hn : 0 < n) (k : Fin H) (ιp : Fin k → Fin n)
    (sp op : Fin k → Bool) : p.av k ιp sp op ≤ 1 := by
  have e := hp.reach_eq (extend ιp ⟨0, hn⟩) (extend sp false) (extend op false) k
  simp only [HFun.at, pre_extend] at e
  rw [← e]; exact hp.reach_le_one _ _ _ _

variable (hR : ∀ x ∈ R.poly, ∀ i, 0 ≤ x i ∧ x i ≤ 1)

include hR in
/-- `0 ≤ a_v x_v ≤ a_v`. -/
lemma InLift.X_bounds (hp : InLift R A L p) (hn : 0 < n) (k : Fin H) (ιp : Fin k → Fin n)
    (sp op : Fin k → Bool) (i : Fin n) :
    0 ≤ p.X k ιp sp op i ∧ p.X k ιp sp op i ≤ p.av k ιp sp op := by
  have ha := hp.av_pos hn k ιp sp op
  have h := hR _ (hp.x_mem hn k ιp sp op) i
  simp only [Lift.x, le_div_iff₀ ha, div_le_iff₀ ha, zero_mul, one_mul] at h
  exact h

/-- `0 ≤ a_w d_w ≤ a_w`. -/
lemma InLift.dd_bounds (hp : InLift R A L p) (ι : Addr n H) (w : Signs H × Signs H)
    (φ : Table H) : 0 ≤ p.dd ι w φ ∧ p.dd ι w φ ≤ reach (p.law ι) w.1 w.2 H := by
  have hr := hp.reachH_pos ι w
  have hnn : ∀ θ, 0 ≤ chi w θ * p.dd ι w θ := fun θ => by
    rcases chi_cases w θ with h | h
    · rw [h, one_mul]
      exact le_trans (mul_nonneg dLow_pos.le hr.le) (hp.d_low ι w θ h)
    · rw [h, zero_mul]
  rcases chi_cases w φ with h | h
  · have h0 := hnn φ
    rw [h, one_mul] at h0
    refine ⟨h0, ?_⟩
    have := single_le_sum (fun θ _ => hnn θ) (mem_univ φ)
    rw [hp.d_sum, h, one_mul] at this
    exact this
  · rw [hp.d_off ι w φ h]; exact ⟨le_rfl, hr.le⟩

/-- The duality identity of `eq:support` at any `w`. -/
lemma InLift.dual_eval (hp : InLift R A L p) (k : Fin H) (ιp : Fin k → Fin n)
    (sp op : Fin k → Bool) (w : Fin n → ℝ) :
    p.hh k ιp sp op - ipn w (p.T k ιp sp op) =
      p.mu0 k ιp sp op + ∑ j, p.mu k ιp sp op j * (R.β j - ∑ i, R.α j i * w i) := by
  have e : ipn w (p.T k ιp sp op) = ∑ j, p.mu k ιp sp op j * ∑ i, R.α j i * w i := by
    unfold ipn
    rw [sum_div]
    simp_rw [mul_div_assoc, hp.dual_t, mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [e, hp.dual_h]
  simp only [mul_sub, sum_sub_distrib]
  ring

lemma InLift.ipn_T_abs (hp : InLift R A L p) (hn : 0 < n) (k : Fin H) (ιp : Fin k → Fin n)
    (sp op : Fin k → Bool) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) :
    |ipn w (p.T k ιp sp op)| ≤ 3 * p.av k ιp sp op := by
  unfold ipn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
  calc |∑ i, w i * p.T k ιp sp op i| ≤ ∑ i, |w i * p.T k ιp sp op i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, 3 * p.av k ιp sp op := sum_le_sum fun i _ => by
        rw [abs_mul, abs_of_nonneg (hw i).1]
        have ht : |p.T k ιp sp op i| ≤ 3 * p.av k ιp sp op :=
          abs_le.mpr ⟨hp.tlo k ιp sp op i, hp.thi k ιp sp op i⟩
        have := (hw i).2
        nlinarith [abs_nonneg (p.T k ιp sp op i)]
    _ = 3 * p.av k ιp sp op * n := by simp [mul_comm]

variable {w₀ : Fin n → ℝ} {ζ : ℝ} (hw₀ : ∀ j, ∑ i, R.α j i * w₀ i + ζ ≤ R.β j) (hζ : 0 < ζ)

include hR hw₀ hζ in
/-- **The multipliers at `w⁰`.** `μ₀ + ζ Σ_j μ_j ≤ a_v h_v − ⟨w⁰, a_v t_v⟩_n ≤ 7 a_v`. -/
theorem InLift.mult_bound (hp : InLift R A L p) (hn : 0 < n) (k : Fin H) (ιp : Fin k → Fin n)
    (sp op : Fin k → Bool) :
    p.mu0 k ιp sp op + ζ * ∑ j, p.mu k ιp sp op j ≤ 7 * p.av k ιp sp op := by
  have hw := hR _ (w0_mem hw₀ hζ)
  have e := hp.dual_eval k ιp sp op w₀
  have hi := abs_le.mp (hp.ipn_T_abs hn k ιp sp op hw)
  have hs : ζ * ∑ j, p.mu k ιp sp op j ≤
      ∑ j, p.mu k ιp sp op j * (R.β j - ∑ i, R.α j i * w₀ i) := by
    rw [mul_sum]
    exact sum_le_sum fun j _ => by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [hw₀ j]) (hp.mu_nonneg k ιp sp op j)
  linarith [hp.hbox k ιp sp op]

include hR hw₀ hζ in
lemma InLift.mu0_le (hp : InLift R A L p) (hn : 0 < n) (k : Fin H) (ιp : Fin k → Fin n)
    (sp op : Fin k → Bool) : p.mu0 k ιp sp op ≤ 7 := by
  have h := hp.mult_bound hR hw₀ hζ hn k ιp sp op
  have : 0 ≤ ζ * ∑ j, p.mu k ιp sp op j :=
    mul_nonneg hζ.le (sum_nonneg fun j _ => hp.mu_nonneg k ιp sp op j)
  linarith [hp.av_le_one hn k ιp sp op]

include hR hw₀ hζ in
lemma InLift.mu_le (hp : InLift R A L p) (hn : 0 < n) (k : Fin H) (ιp : Fin k → Fin n)
    (sp op : Fin k → Bool) (j : Fin m) : p.mu k ιp sp op j ≤ 7 / ζ := by
  have h := hp.mult_bound hR hw₀ hζ hn k ιp sp op
  have h1 : p.mu k ιp sp op j ≤ ∑ j, p.mu k ιp sp op j :=
    single_le_sum (fun j _ => hp.mu_nonneg k ιp sp op j) (mem_univ j)
  rw [le_div_iff₀ hζ]
  nlinarith [hp.av_le_one hn k ιp sp op, hp.mu0_nonneg k ιp sp op]

include hR hw₀ hζ in
/-- `a_v h_v ≥ −3 a_v`. -/
lemma InLift.hh_ge (hp : InLift R A L p) (hn : 0 < n) (k : Fin H) (ιp : Fin k → Fin n)
    (sp op : Fin k → Bool) : -(3 * p.av k ιp sp op) ≤ p.hh k ιp sp op := by
  have hw := hR _ (w0_mem hw₀ hζ)
  have e := hp.dual_eval k ιp sp op w₀
  have hi := abs_le.mp (hp.ipn_T_abs hn k ιp sp op hw)
  have : 0 ≤ ∑ j, p.mu k ιp sp op j * (R.β j - ∑ i, R.α j i * w₀ i) :=
    sum_nonneg fun j _ => mul_nonneg (hp.mu_nonneg k ιp sp op j) (by linarith [hw₀ j])
  linarith [hp.mu0_nonneg k ιp sp op]

/-! ### The scores and `U` -/

include hR in
lemma InLift.gp_abs (hp : InLift R A L p) (hn : 0 < n) (k : Fin H) (ιp : Fin k → Fin n)
    (sp op : Fin k → Bool) (i : Fin n) (σ : Bool) :
    |p.gp k ιp sp op i σ| ≤ p.av k ιp sp op * (L.plus.cap + L.minus.cap) := by
  have ha := (hp.av_pos hn k ιp sp op).le
  have hx := hp.X_bounds hR hn k ιp sp op i
  have ht1 := hp.tlo k ιp sp op i
  have ht2 := hp.thi k ιp sp op i
  have h := hp.gp_lines k ιp sp op i σ
  have hl : (-4) * p.av k ιp sp op ≤ p.X k ιp sp op i + p.T k ιp sp op i := by linarith
  have hr : p.X k ιp sp op i + p.T k ιp sp op i ≤ 4 * p.av k ιp sp op := by linarith
  have c1 := L.plus.cap_nonneg
  have c2 := L.minus.cap_nonneg
  cases σ
  · simp only [signLines, Bool.false_eq_true, ↓reduceIte] at h
    have := L.minus.abs_le_cap ha hl hr h.1 h.2
    nlinarith
  · simp only [signLines, ↓reduceIte] at h
    have := L.plus.abs_le_cap ha hl hr h.1 h.2
    nlinarith

include hR in
lemma InLift.gq_abs (hp : InLift R A L p) (hn : 0 < n) (k : Fin H) (ιp : Fin k → Fin n)
    (sp op : Fin k → Bool) (i : Fin n) :
    |p.gq k ιp sp op i| ≤ p.av k ιp sp op * L.quad.cap := by
  have ha := (hp.av_pos hn k ιp sp op).le
  have hx := hp.X_bounds hR hn k ιp sp op i
  have ht1 := hp.tlo k ιp sp op i
  have ht2 := hp.thi k ιp sp op i
  exact L.quad.abs_le_cap ha (by linarith) (by linarith) (hp.gq_le k ιp sp op i)
    (hp.gq_ge k ιp sp op i)

lemma InLift.rr_abs (hp : InLift R A L p) (ι : Addr n H) (w : Signs H × Signs H)
    (φ : Table H) : |p.rr ι w φ| ≤ reach (p.law ι) w.1 w.2 H * L.rest.cap := by
  have hr := (hp.reachH_pos ι w).le
  rcases chi_cases w φ with h | h
  · have hd := hp.dd_bounds ι w φ
    have hdl := hp.d_low ι w φ h
    have h1 := cardF_ge_one h
    have h2 := cardF_le w
    refine L.rest.abs_le_cap hr ?_ ?_ (hp.rr_le ι w φ h) (hp.rr_ge ι w φ h)
    · nlinarith
    · nlinarith
  · rw [hp.rr_off ι w φ h, abs_zero]; exact mul_nonneg hr L.rest.cap_nonneg

/-- The constant bound on `U`. -/
def UCap {ε m₀ M₀ : ℝ} (L : ScoreLines ε m₀ M₀) (H : ℕ) : ℝ :=
  H * 2 ^ H * (L.plus.cap + L.minus.cap + L.quad.cap + 8 * cS) + 2 ^ H * L.rest.cap

include hR hw₀ hζ in
/-- **`U` is bounded by a constant of the lines.** -/
theorem InLift.U_abs (hp : InLift R A L p) (hn : 0 < n) (ι : Addr n H) (φ : Table H) :
    |p.U ι φ| ≤ UCap L H := by
  set C := L.plus.cap + L.minus.cap + L.quad.cap + 8 * cS
  have hC : 0 ≤ C := by
    have := L.plus.cap_nonneg; have := L.minus.cap_nonneg; have := L.quad.cap_nonneg
    simp only [C, cS]; positivity
  have hcard : (Fintype.card (Signs H) : ℝ) = 2 ^ H := by simp
  have hterm : ∀ (k : Fin H) (s : Signs H),
      |p.gp k (pre ι k) (pre s k) (pre (resp φ s) k) (ι k) (resp φ s k) +
        p.gq k (pre ι k) (pre s k) (pre (resp φ s) k) (ι k) -
          2 * cS * p.hh k (pre ι k) (pre s k) (pre (resp φ s) k)| ≤ C := by
    intro k s
    set a := p.av k (pre ι k) (pre s k) (pre (resp φ s) k)
    have h1 := hp.gp_abs hR hn k (pre ι k) (pre s k) (pre (resp φ s) k) (ι k) (resp φ s k)
    have h2 := hp.gq_abs hR hn k (pre ι k) (pre s k) (pre (resp φ s) k) (ι k)
    have h3 := hp.hh_ge hR hw₀ hζ hn k (pre ι k) (pre s k) (pre (resp φ s) k)
    have h4 := hp.hbox k (pre ι k) (pre s k) (pre (resp φ s) k)
    have ha1 := hp.av_le_one hn k (pre ι k) (pre s k) (pre (resp φ s) k)
    have ha0 := (hp.av_pos hn k (pre ι k) (pre s k) (pre (resp φ s) k)).le
    have hh : |p.hh k (pre ι k) (pre s k) (pre (resp φ s) k)| ≤ 4 * a :=
      abs_le.mpr ⟨by linarith, h4⟩
    have hc : (0 : ℝ) < cS := by unfold cS; norm_num
    calc _ ≤ |p.gp k (pre ι k) (pre s k) (pre (resp φ s) k) (ι k) (resp φ s k)| +
          |p.gq k (pre ι k) (pre s k) (pre (resp φ s) k) (ι k)| +
          |2 * cS * p.hh k (pre ι k) (pre s k) (pre (resp φ s) k)| := by
            rw [sub_eq_add_neg]
            refine le_trans (abs_add_le _ _) ?_
            rw [abs_neg]
            linarith [abs_add_le (p.gp k (pre ι k) (pre s k) (pre (resp φ s) k) (ι k) (resp φ s k))
              (p.gq k (pre ι k) (pre s k) (pre (resp φ s) k) (ι k))]
      _ ≤ a * C := by
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * cS)]
            simp only [C]; nlinarith
      _ ≤ C := by nlinarith
  have hrest : ∀ s : Signs H, |p.rr ι (s, resp φ s) φ| ≤ L.rest.cap := fun s => by
    have := hp.rr_abs ι (s, resp φ s) φ
    have := hp.reach_le_one ι s (resp φ s) H
    have := L.rest.cap_nonneg
    nlinarith [(hp.reachH_pos ι (s, resp φ s)).le]
  unfold Lift.U UCap
  refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
  · refine le_trans (abs_sum_le_sum_abs _ _) ?_
    calc ∑ k : Fin H, |∑ s : Signs H, _| ≤ ∑ _k : Fin H, ∑ _s : Signs H, C :=
          sum_le_sum fun k _ => le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun s _ => by
            split_ifs
            · exact hterm k s
            · rw [abs_zero]; exact hC)
      _ = H * 2 ^ H * C := by rw [sum_const, sum_const, card_univ, card_univ]; simp; ring
  · refine le_trans (abs_sum_le_sum_abs _ _) ?_
    calc ∑ s : Signs H, |p.rr ι (s, resp φ s) φ| ≤ ∑ _s : Signs H, L.rest.cap :=
          sum_le_sum fun s _ => hrest s
      _ = 2 ^ H * L.rest.cap := by rw [sum_const, card_univ]; simp

/-- The bound on every coordinate. -/
def coordCap {ε m₀ M₀ : ℝ} (L : ScoreLines ε m₀ M₀) (ζ : ℝ) : ℝ :=
  7 + 7 / ζ + (L.plus.cap + L.minus.cap) + L.quad.cap + L.rest.cap

include hR hw₀ hζ in
/-- **Every coordinate of a point of the lifted polytope is bounded** by `coordCap L ζ`. -/
theorem InLift.coord_bound (hp : InLift R A L p) (hn : 0 < n) :
    (∀ ι θ, |p.law ι θ| ≤ coordCap L ζ) ∧ (∀ k ιp sp op, |p.av k ιp sp op| ≤ coordCap L ζ) ∧
    (∀ k ιp sp op i, |p.X k ιp sp op i| ≤ coordCap L ζ) ∧
    (∀ k ιp sp op i, |p.T k ιp sp op i| ≤ coordCap L ζ) ∧
    (∀ k ιp sp op, |p.hh k ιp sp op| ≤ coordCap L ζ) ∧
    (∀ k ιp sp op, |p.mu0 k ιp sp op| ≤ coordCap L ζ) ∧
    (∀ k ιp sp op j, |p.mu k ιp sp op j| ≤ coordCap L ζ) ∧
    (∀ ι w φ, |p.dd ι w φ| ≤ coordCap L ζ) ∧
    (∀ k ιp sp op i σ, |p.gp k ιp sp op i σ| ≤ coordCap L ζ) ∧
    (∀ k ιp sp op i, |p.gq k ιp sp op i| ≤ coordCap L ζ) ∧
    (∀ ι w φ, |p.rr ι w φ| ≤ coordCap L ζ) := by
  have c1 := L.plus.cap_nonneg
  have c2 := L.minus.cap_nonneg
  have c3 := L.quad.cap_nonneg
  have c4 := L.rest.cap_nonneg
  have c5 : 0 ≤ 7 / ζ := by positivity
  have key : ∀ x : ℝ, |x| ≤ 7 → |x| ≤ coordCap L ζ := fun x h => by unfold coordCap; linarith
  refine ⟨fun ι θ => key _ ?_, fun k ιp sp op => key _ ?_, fun k ιp sp op i => key _ ?_,
    fun k ιp sp op i => key _ ?_, fun k ιp sp op => key _ ?_, fun k ιp sp op => key _ ?_,
    fun k ιp sp op j => ?_, fun ι w φ => key _ ?_, fun k ιp sp op i σ => ?_,
    fun k ιp sp op i => ?_, fun ι w φ => ?_⟩
  · rw [abs_of_pos (hp.law_pos ι θ)]; linarith [hp.law_le_one ι θ]
  · rw [abs_of_pos (hp.av_pos hn k ιp sp op)]; linarith [hp.av_le_one hn k ιp sp op]
  · have := hp.X_bounds hR hn k ιp sp op i
    rw [abs_of_nonneg this.1]; linarith [hp.av_le_one hn k ιp sp op]
  · have := hp.av_le_one hn k ιp sp op
    exact abs_le.mpr ⟨by linarith [hp.tlo k ιp sp op i], by linarith [hp.thi k ιp sp op i]⟩
  · have := hp.av_le_one hn k ιp sp op
    exact abs_le.mpr ⟨by linarith [hp.hh_ge hR hw₀ hζ hn k ιp sp op],
      by linarith [hp.hbox k ιp sp op]⟩
  · rw [abs_of_nonneg (hp.mu0_nonneg k ιp sp op)]; exact hp.mu0_le hR hw₀ hζ hn k ιp sp op
  · rw [abs_of_nonneg (hp.mu_nonneg k ιp sp op j)]
    have := hp.mu_le hR hw₀ hζ hn k ιp sp op j
    unfold coordCap; linarith
  · have := hp.dd_bounds ι w φ
    rw [abs_of_nonneg this.1]; linarith [hp.reach_le_one ι w.1 w.2 H]
  · have := hp.gp_abs hR hn k ιp sp op i σ
    have := hp.av_le_one hn k ιp sp op
    have := (hp.av_pos hn k ιp sp op).le
    unfold coordCap; nlinarith
  · have := hp.gq_abs hR hn k ιp sp op i
    have := hp.av_le_one hn k ιp sp op
    have := (hp.av_pos hn k ιp sp op).le
    unfold coordCap; nlinarith
  · have := hp.rr_abs ι w φ
    have := hp.reach_le_one ι w.1 w.2 H
    have := (hp.reachH_pos ι w).le
    unfold coordCap; nlinarith

end Bounds

end Lemmata.SparseEquilibria.Exchange
