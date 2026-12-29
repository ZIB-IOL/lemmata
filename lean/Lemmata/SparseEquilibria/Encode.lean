module

public import Lemmata.SparseEquilibria.Lifted
public import Lemmata.PolyhedralPPAD.Basic.Farkas

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The lifted polytope of `thm:tables`: the deviations are points (`eq:support` by LP duality)

`support_mult`: by LP duality (`Farkas.lp_dual`), a support inequality `⟨w, t⟩_n ≤ h` on a
nonempty `P = {⟨α_j, w⟩ ≤ β_j}` has multipliers `μ₀, μ ≥ 0` with `t/n = Σ_j μ_j α_j` and
`h = μ₀ + Σ_j μ_j β_j`, i.e. `h − ⟨w, t⟩_n = μ₀ + Σ_j μ_j (β_j − ⟨α_j, w⟩)` identically in `w`.

`encode L σ`: any strategy as a lifted point: the reaches `a_v` of its law, its scaled vectors
`a_v x_v`, `a_v t_v`, `a_v h_v`, the scaled chosen multipliers, `a_w d_w`, and the scaled minima
of the lines `L` at its score arguments. `encode_in`: **every legal strategy gives a point of the
lifted polytope** (the minima lie below every line and above `m_𝒜`, the arguments lie in the
line intervals by the boxes, `eq:support` has multipliers by LP duality); `encode_U`: if the
implemented scores of the strategy are these minima, the visible array is its implemented `U`,
so its payoff is the bilinear form at the point (`encode_payoff`). The deviations `devStrat` are of
this form (`encodeDev`, `encodeDev_in`, `encodeDev_payoff`).
-/

open Real Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse

variable {n H m : ℕ}

/-! ### Multipliers of a support inequality -/

/-- The multiplier conditions for `(t, h)`. -/
def MultOK (R : Rows n m) (t : Fin n → ℝ) (h : ℝ) (μ₀ : ℝ) (μ : Fin m → ℝ) : Prop :=
  0 ≤ μ₀ ∧ (∀ j, 0 ≤ μ j) ∧ (∀ i, t i / n = ∑ j, μ j * R.α j i) ∧ h = μ₀ + ∑ j, μ j * R.β j

/-- **`eq:support` by LP duality.** -/
theorem support_mult (R : Rows n m) (hne : R.poly.Nonempty) (t : Fin n → ℝ) (h : ℝ)
    (hs : ∀ w ∈ R.poly, ipn w t ≤ h) : ∃ μ₀ μ, MultOK R t h μ₀ μ := by
  obtain ⟨μ, hμ, ht, hh⟩ := Farkas.lp_dual R.α R.β (fun i => t i / n) h hne (fun w hw => by
    have := hs w hw
    unfold ipn at this
    rw [sum_div] at this
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) this
    ring)
  exact ⟨h - ∑ j, μ j * R.β j, μ, by linarith, hμ, ht, by ring⟩

/-- Chosen multipliers (zero if there are none). -/
def mult (R : Rows n m) (t : Fin n → ℝ) (h : ℝ) : ℝ × (Fin m → ℝ) :=
  if hx : ∃ μ₀ μ, MultOK R t h μ₀ μ then (hx.choose, hx.choose_spec.choose) else (0, 0)

lemma mult_ok (R : Rows n m) (hne : R.poly.Nonempty) (t : Fin n → ℝ) (h : ℝ)
    (hs : ∀ w ∈ R.poly, ipn w t ≤ h) : MultOK R t h (mult R t h).1 (mult R t h).2 := by
  have hx := support_mult R hne t h hs
  unfold mult; rw [dif_pos hx]
  exact hx.choose_spec.choose_spec

/-! ### Lines: the minimum lies above `m_𝒜` -/

lemma line_ge_min (q : ℚ × ℚ) {l r u : ℝ} (hu : u ∈ Set.Icc l r) :
    Min.min (lineEval q l) (lineEval q r) ≤ lineEval q u := by
  unfold lineEval
  rcases le_total 0 (q.1 : ℝ) with h | h
  · exact (min_le_left _ _).trans (by nlinarith [hu.1])
  · exact (min_le_right _ _).trans (by nlinarith [hu.2])

lemma Lines.lo_le {f : ℝ → ℝ} {l r ε : ℝ} (F : Lines f l r ε) {u : ℝ} (hu : u ∈ Set.Icc l r) :
    F.lo ≤ F.min u := by
  unfold Lines.lo Lines.min
  refine le_inf' _ _ fun j _ => ?_
  have h1 : (univ.inf' ⟨⟨0, F.pos⟩, mem_univ _⟩ fun j =>
      Min.min (lineEval (F.A j) l) (lineEval (F.A j) r)) ≤
      Min.min (lineEval (F.A j) l) (lineEval (F.A j) r) := inf'_le _ (mem_univ j)
  linarith [line_ge_min (F.A j) hu]

lemma Lines.min_le_line {f : ℝ → ℝ} {l r ε : ℝ} (F : Lines f l r ε) (u : ℝ) (j : Fin F.N) :
    F.min u ≤ lineEval (F.A j) u := inf'_le _ (mem_univ j)

lemma scaled_line (q : ℚ × ℚ) (a u : ℝ) : a * lineEval q u = lineScaled q (a * u) a := by
  unfold lineEval lineScaled; ring

/-! ### Legal strategies with line-minimum scores as lifted points -/

/-- The reach of a history under a law, read at the completion by `0` and `false`. -/
def histReach (hn : 0 < n) (law : Addr n H → Table H → ℝ) : HFun n H :=
  fun k ιp sp op => reach (law (extend ιp ⟨0, hn⟩)) (extend sp false) (extend op false) k.val

lemma histReach_eq (hn : 0 < n) (a : ActionLaw n H) (ι : Addr n H) (s o : Signs H) (k : Fin H) :
    reach (a.law ι) s o k.val = (histReach hn a.law).at ι s o k := by
  unfold histReach HFun.at
  rw [a.reach_prefix _ _ k.val k.isLt.le ι (extend (pre ι k) ⟨0, hn⟩)
    (fun j hj => (extend_pre ι k _ j hj).symm)]
  exact reach_congr _ (fun j hj => (extend_pre s k _ j hj).symm)
    (fun j hj => (extend_pre o k _ j hj).symm)

lemma histReach_pos (hn : 0 < n) (a : ActionLaw n H) (k : Fin H) (ιp : Fin k → Fin n)
    (sp op : Fin k → Bool) : 0 < histReach hn a.law k ιp sp op := a.reach_pos _ _ _ _ k.isLt.le

lemma Rows.nonempty_of_proj {R : Rows n m} {pr : (Fin n → ℝ) → Fin n → ℝ}
    (hpr : IsProj R.poly pr) : R.poly.Nonempty := ⟨pr 0, (hpr 0).1⟩

section Enc
variable {R : Rows n m} {A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)} {ε : ℝ}
  (L : ScoreLines ε (dLow H) (Fintype.card (Table H) + 1)) (hn : 0 < n) (σ : Strat n H)

/-- **A strategy as a lifted point**: scaled vectors, scaled multipliers of its support
inequalities, `a_w d_w`, and the scaled minima of the lines at its score arguments. -/
def encode : Lift n H m :=
  let av := histReach hn σ.a.law
  { law := σ.a.law
    av := av
    X := fun k ιp sp op i => av k ιp sp op * σ.S.x k ιp sp op i
    T := fun k ιp sp op i => av k ιp sp op * σ.S.t k ιp sp op i
    hh := fun k ιp sp op => av k ιp sp op * σ.S.h k ιp sp op
    mu0 := fun k ιp sp op => av k ιp sp op * (mult R (σ.S.t k ιp sp op) (σ.S.h k ιp sp op)).1
    mu := fun k ιp sp op j => av k ιp sp op * (mult R (σ.S.t k ιp sp op) (σ.S.h k ιp sp op)).2 j
    dd := fun ι w φ => if chi w φ = 1 then reach (σ.a.law ι) w.1 w.2 H * σ.S.d ι w φ else 0
    gp := fun k ιp sp op i χ => av k ιp sp op * L.sign χ (σ.S.x k ιp sp op i + σ.S.t k ιp sp op i)
    gq := fun k ιp sp op i => av k ιp sp op * L.quad.min (σ.S.x k ιp sp op i - σ.S.t k ιp sp op i)
    rr := fun ι w φ => if chi w φ = 1 then
      reach (σ.a.law ι) w.1 w.2 H * L.rest.min (cardF w * σ.S.d ι w φ) else 0 }

@[simp] lemma encode_law : (encode (R := R) L hn σ).law = σ.a.law := rfl

/-- `d_w ≤ 1` on the cell. -/
lemma Scorer.d_le_one {a : ActionLaw n H} (S : Scorer a) (ι : Addr n H) (w : Signs H × Signs H)
    (φ : Table H) (h : chi w φ = 1) : S.d ι w φ ≤ 1 := by
  have hs := S.d_sum ι w
  have := Finset.single_le_sum (f := fun θ => chi w θ * S.d ι w θ)
    (fun θ _ => mul_nonneg (by unfold chi; split_ifs <;> norm_num) (S.d_pos ι w θ).le)
    (mem_univ φ)
  simp only [h, one_mul] at this
  linarith

variable {L hn σ}

/-- **A legal strategy is a point of the lifted polytope** (its scores replaced by the minima
of the lines). -/
theorem encode_in (hR : ∀ x ∈ R.poly, ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hne : R.poly.Nonempty)
    (hleg : Legal R.poly A σ) : InLift R A L (encode (R := R) L hn σ) := by
  have hav := histReach_pos hn σ.a
  have hx : ∀ k ιp sp op i, 0 ≤ σ.S.x k ιp sp op i ∧ σ.S.x k ιp sp op i ≤ 1 :=
    fun k ιp sp op i => hR _ (hleg.mem k ιp sp op) i
  have hu : ∀ k ιp sp op i, σ.S.x k ιp sp op i + σ.S.t k ιp sp op i ∈ Set.Icc (-4 : ℝ) 4 :=
    fun k ιp sp op i => ⟨(abs_le.mp (σ.S.bound k ιp sp op i)).1,
      (abs_le.mp (σ.S.bound k ιp sp op i)).2⟩
  have hy : ∀ k ιp sp op i, σ.S.x k ιp sp op i - σ.S.t k ιp sp op i ∈ Set.Icc (-12 : ℝ) 12 := by
    intro k ιp sp op i
    have h1 := hx k ιp sp op i
    have h2 := abs_le.mp (hleg.tbox k ιp sp op i)
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hmult : ∀ k ιp sp op, MultOK R (σ.S.t k ιp sp op) (σ.S.h k ιp sp op)
      (mult R (σ.S.t k ιp sp op) (σ.S.h k ιp sp op)).1
      (mult R (σ.S.t k ιp sp op) (σ.S.h k ιp sp op)).2 :=
    fun k ιp sp op => mult_ok R hne _ _ (hleg.support k ιp sp op)
  have hcell : ∀ ι w φ, chi w φ = 1 → cardF w * σ.S.d ι w φ ∈
      Set.Icc (dLow H) (Fintype.card (Table H) + 1) := by
    intro ι w φ h
    have h1 := cardF_ge_one h
    have h2 := cardF_le w
    have hd1 := σ.S.d_le_one ι w φ h
    have hd0 := hleg.dlow ι w φ h
    constructor
    · calc dLow H ≤ σ.S.d ι w φ := hd0
        _ = 1 * σ.S.d ι w φ := (one_mul _).symm
        _ ≤ cardF w * σ.S.d ι w φ := mul_le_mul_of_nonneg_right h1 (σ.S.d_pos ι w φ).le
    · calc cardF w * σ.S.d ι w φ ≤ cardF w * 1 := mul_le_mul_of_nonneg_left hd1 (by linarith)
        _ ≤ _ := by linarith
  have hr : ∀ ι (w : Signs H × Signs H), 0 ≤ reach (σ.a.law ι) w.1 w.2 H :=
    fun ι w => (σ.a.reach_pos ι w.1 w.2 H le_rfl).le
  refine
  { law_low := hleg.density
    law_sum := σ.a.sum_one
    reach_eq := fun ι s o k => histReach_eq hn σ.a ι s o k
    plus := fun ι s o k => ?_
    mem := fun k ιp sp op j => ?_
    tlo := fun k ιp sp op i => ?_
    thi := fun k ιp sp op i => ?_
    hbox := fun k ιp sp op => ?_
    mu0_nonneg := fun k ιp sp op => mul_nonneg (hav k ιp sp op).le (hmult k ιp sp op).1
    mu_nonneg := fun k ιp sp op j => mul_nonneg (hav k ιp sp op).le ((hmult k ιp sp op).2.1 j)
    dual_t := fun k ιp sp op i => ?_
    dual_h := fun k ιp sp op => ?_
    d_low := fun ι w φ h => ?_
    d_off := fun ι w φ h => by simp [encode, h]
    d_sum := fun ι w => ?_
    gp_lines := fun k ιp sp op i χ => ?_
    gq_le := fun k ιp sp op i j => ?_
    gq_ge := fun k ιp sp op i => ?_
    rr_le := fun ι w φ h j => ?_
    rr_ge := fun ι w φ h => ?_
    rr_off := fun ι w φ h => by simp [encode, h] }
  all_goals simp only [encode]
  · -- plus-probabilities
    rw [σ.a.plus, histReach_eq hn σ.a]
    have hX : (fun i => histReach hn σ.a.law k (pre ι k) (pre s k) (pre o k) *
        σ.S.x k (pre ι k) (pre s k) (pre o k) i) =
        histReach hn σ.a.law k (pre ι k) (pre s k) (pre o k) • σ.S.x k (pre ι k) (pre s k) (pre o k) :=
      rfl
    rw [hX, map_smul]
    simp only [HField.at, HFun.at, prob, Pi.smul_apply, smul_eq_mul, hleg.field]
    ring
  · have := hleg.mem k ιp sp op j
    simp_rw [mul_left_comm (R.α j _), ← mul_sum]
    rw [mul_comm (R.β j)]
    exact mul_le_mul_of_nonneg_left this (hav k ιp sp op).le
  · have := abs_le.mp (hleg.tbox k ιp sp op i)
    nlinarith [hav k ιp sp op]
  · have := abs_le.mp (hleg.tbox k ιp sp op i)
    nlinarith [hav k ιp sp op]
  · have := hleg.hbox k ιp sp op
    nlinarith [hav k ιp sp op]
  · rw [mul_div_assoc, (hmult k ιp sp op).2.2.1 i, mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · have h1 := (hmult k ιp sp op).2.2.2
    have e2 : ∑ j, histReach hn σ.a.law k ιp sp op *
        (mult R (σ.S.t k ιp sp op) (σ.S.h k ιp sp op)).2 j * R.β j =
        histReach hn σ.a.law k ιp sp op *
          ∑ j, (mult R (σ.S.t k ιp sp op) (σ.S.h k ιp sp op)).2 j * R.β j := by
      rw [mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e2]
    linear_combination histReach hn σ.a.law k ιp sp op * h1
  · rw [if_pos h, mul_comm (dLow H)]
    exact mul_le_mul_of_nonneg_left (hleg.dlow ι w φ h) (hr ι w)
  · have e (φ : Table H) : chi w φ * (if chi w φ = 1 then reach (σ.a.law ι) w.1 w.2 H *
        σ.S.d ι w φ else 0) = reach (σ.a.law ι) w.1 w.2 H * (chi w φ * σ.S.d ι w φ) := by
      rcases chi_cases w φ with h | h <;> simp [h]
    simp_rw [e]
    rw [← mul_sum, σ.S.d_sum ι w, mul_one]
  · have ha := (hav k ιp sp op).le
    have e : histReach hn σ.a.law k ιp sp op * σ.S.x k ιp sp op i +
        histReach hn σ.a.law k ιp sp op * σ.S.t k ιp sp op i =
        histReach hn σ.a.law k ιp sp op * (σ.S.x k ιp sp op i + σ.S.t k ιp sp op i) := by ring
    rw [e]
    cases χ
    · simp only [signLines, ScoreLines.sign, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun j => ?_, mul_le_mul_of_nonneg_left (L.minus.lo_le (hu k ιp sp op i)) ha⟩
      rw [← scaled_line]
      exact mul_le_mul_of_nonneg_left (L.minus.min_le_line _ j) ha
    · simp only [signLines, ScoreLines.sign, ↓reduceIte]
      refine ⟨fun j => ?_, mul_le_mul_of_nonneg_left (L.plus.lo_le (hu k ιp sp op i)) ha⟩
      rw [← scaled_line]
      exact mul_le_mul_of_nonneg_left (L.plus.min_le_line _ j) ha
  · have e : histReach hn σ.a.law k ιp sp op * σ.S.x k ιp sp op i -
        histReach hn σ.a.law k ιp sp op * σ.S.t k ιp sp op i =
        histReach hn σ.a.law k ιp sp op * (σ.S.x k ιp sp op i - σ.S.t k ιp sp op i) := by ring
    rw [e, ← scaled_line]
    exact mul_le_mul_of_nonneg_left (L.quad.min_le_line _ j) (hav k ιp sp op).le
  · exact mul_le_mul_of_nonneg_left (L.quad.lo_le (hy k ιp sp op i)) (hav k ιp sp op).le
  · rw [if_pos h, if_pos h, show cardF w * (reach (σ.a.law ι) w.1 w.2 H * σ.S.d ι w φ) =
      reach (σ.a.law ι) w.1 w.2 H * (cardF w * σ.S.d ι w φ) by ring, ← scaled_line]
    exact mul_le_mul_of_nonneg_left (L.rest.min_le_line _ j) (hr ι w)
  · rw [if_pos h]
    exact mul_le_mul_of_nonneg_left (L.rest.lo_le (hcell ι w φ h)) (hr ι w)

/-- **The visible array of the encoded strategy is its implemented `U`**, when its implemented
scores are the minima of the lines (as for `devStrat`). -/
theorem encode_U
    (hg : ∀ k ιp sp op i χ, σ.I.g k ιp sp op i χ =
      L.sign χ (σ.S.x k ιp sp op i + σ.S.t k ιp sp op i) +
        L.quad.min (σ.S.x k ιp sp op i - σ.S.t k ιp sp op i) - 2 * cS * σ.S.h k ιp sp op)
    (hrr : ∀ ι w φ, chi w φ = 1 → σ.I.r ι w φ = L.rest.min (cardF w * σ.S.d ι w φ))
    (ι : Addr n H) (φ : Table H) :
    (encode (R := R) L hn σ).U ι φ = Uimpl σ.I ι φ := by
  rw [Uimpl_eq]
  unfold Lift.U
  congr 1
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · rw [histReach_eq hn σ.a]
      simp only [encode, HSign.at, HFun.at, hg]
      ring
    · rfl
  · refine Finset.sum_congr rfl fun s _ => ?_
    have hc : chi (s, resp φ s) φ = 1 := by
      unfold chi; rw [if_pos (agrees_resp φ s H)]
    simp only [encode, if_pos hc, hrr ι _ φ hc]

theorem encode_payoff
    (hg : ∀ k ιp sp op i χ, σ.I.g k ιp sp op i χ =
      L.sign χ (σ.S.x k ιp sp op i + σ.S.t k ιp sp op i) +
        L.quad.min (σ.S.x k ιp sp op i - σ.S.t k ιp sp op i) - 2 * cS * σ.S.h k ιp sp op)
    (hrr : ∀ ι w φ, chi w φ = 1 → σ.I.r ι w φ = L.rest.min (cardF w * σ.S.d ι w φ))
    (τ : Strat n H) : payoff σ τ = pairL (encode (R := R) L hn σ).U τ.a.law := by
  unfold payoff pairing pairL
  simp_rw [encode_U hg hrr]

end Enc

/-! ### The deviations -/

section Dev
variable {R : Rows n m} {pr : (Fin n → ℝ) → Fin n → ℝ} {A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)}
  (hR : ∀ x ∈ R.poly, ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hpr : IsProj R.poly pr)
  (hA : ∀ x ∈ R.poly, ∀ i, 0 ≤ A x i ∧ A x i ≤ 2) (hn : 0 < n)
  (b : ActionLaw n H) (hb : ∀ ι φ, lawLow H ≤ b.law ι φ)

/-- The deviation against `b` as a lifted point. -/
def encodeDev : Lift n H m := encode (R := R) (devLines H) hn (devStrat hR hpr (A := ⇑A) hA b hb)

/-- **The deviation is a point of the lifted polytope.** -/
theorem encodeDev_in (hz : ∀ k ι s o i, 0 ≤ b.z k ι s o i ∧ b.z k ι s o i ≤ 2) :
    InLift R A (devLines H) (encodeDev hR hpr hA hn b hb) :=
  encode_in hR (Rows.nonempty_of_proj hpr) (dev_legal hR hpr hA b hb hz)

/-- **Its payoff is the bilinear form at the point.** -/
theorem encodeDev_payoff (τ : Strat n H) :
    payoff (devStrat hR hpr (A := ⇑A) hA b hb) τ = pairL (encodeDev hR hpr hA hn b hb).U τ.a.law :=
  encode_payoff (fun _ _ _ _ _ _ => rfl) (fun ι w φ h => by
    simp only [devStrat, lineImpl, if_pos h]) τ

@[simp] lemma encodeDev_law :
    (encodeDev hR hpr hA hn b hb).law = (devStrat hR hpr (A := ⇑A) hA b hb).a.law := rfl

end Dev

end Lemmata.SparseEquilibria.Exchange
