module

public import Lemmata.SparseEquilibria.Implement
public import Lemmata.SparseEquilibria.Lines
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The scalar score functions and their rational lines (`app:score`, linear implementation)

With `u = x_i + t_i` the sign score `eq:score` is
`log(1 + χu/8) + 2c(x_i t_i − h) = signPiece χ u + quadPiece (x_i − t_i) − 2c h` (`exactSign_eq`),
where `signPiece χ u = log(1 + χu/8) + (c/2)u²` is concave on `[−4,4]` because `c < 1/144`
(`signPiece_concave`) and `quadPiece y = −(c/2)y²` is concave. The remaining score is `log` on a
compact interval of positive reals. Each piece is Lipschitz there, so `exists_lines` gives fixed
rational line families (`Lines`) within any `ε` below it (`exists_score_lines`).

`lineImpl`: against `b`, the tight scorer with every score replaced by the minimum of its lines
is an `Impl` (`≤` the exact score) with errors `2ε` per sign score and `ε` per remaining score
(`lineImpl_sign`, `lineImpl_rest`), hence `eq_lower_lines`: with `ε = η₀/(2H+1)`,
`⟨U_impl, b⟩ ≥ Ent(b) − η₀`. Hypotheses: the opposing law is `≥ m₀ > 0` (the density bound);
`|x|, |z| ≤ 4` (always) puts `u` in `[−4,4]` and `x − t = 2x − z` in `[−12,12]`. The families
depend only on `ε` and `m₀` and on the number of tables, i.e. on `H` (and not on `n`, `P`, `a`,
`b`).
-/

open Real Set Finset
open scoped Classical
noncomputable section
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse

/-! Concavity and Lipschitz bounds from derivatives. -/

lemma concave_of_hasDeriv {f f' : ℝ → ℝ} {l r : ℝ} (hd : ∀ u ∈ Icc l r, HasDerivAt f (f' u) u)
    (hanti : ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, x ≤ y → f' y ≤ f' x) : ConcaveOn ℝ (Icc l r) f := by
  have hint : interior (Icc l r) = Ioo l r := interior_Icc
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc l r)
  · exact fun u hu => (hd u hu).continuousAt.continuousWithinAt
  · intro u hu
    rw [hint] at hu
    exact (hd u (Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [hint] at hx hy
    rw [(hd x (Ioo_subset_Icc_self hx)).deriv, (hd y (Ioo_subset_Icc_self hy)).deriv]
    exact hanti x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy) hxy

lemma lip_of_hasDeriv {f f' : ℝ → ℝ} {l r L : ℝ} (hd : ∀ u ∈ Icc l r, HasDerivAt f (f' u) u)
    (hb : ∀ u ∈ Icc l r, |f' u| ≤ L) :
    ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, |f x - f y| ≤ L * |x - y| := by
  intro x hx y hy
  have := (convex_Icc l r).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hd u hu).differentiableAt) (fun u hu => by
      rw [(hd u hu).deriv, Real.norm_eq_abs]; exact hb u hu) hy hx
  simpa [Real.norm_eq_abs] using this

/-! The pieces. -/

/-- `log(1 + s u/8) + (c/2) u²`, `s = ±1` the opposing sign. -/
def signPiece (s u : ℝ) : ℝ := log (1 + s / 8 * u) + cS / 2 * u ^ 2

/-- `−(c/2) y²`. -/
def quadPiece (y : ℝ) : ℝ := -(cS / 2) * y ^ 2

lemma sq_sign {s : ℝ} (hs : s = 1 ∨ s = -1) : s ^ 2 = 1 := by
  rcases hs with rfl | rfl <;> norm_num

lemma abs_sign {s : ℝ} (hs : s = 1 ∨ s = -1) : |s| = 1 := by
  rcases hs with rfl | rfl <;> norm_num

lemma arg_mem {s u : ℝ} (hs : s = 1 ∨ s = -1) (hu : u ∈ Icc (-4 : ℝ) 4) :
    1 / 2 ≤ 1 + s / 8 * u ∧ 1 + s / 8 * u ≤ 3 / 2 := by
  obtain ⟨h1, h2⟩ := hu
  rcases hs with rfl | rfl <;> constructor <;> linarith

lemma signPiece_hasDeriv {s : ℝ} (hs : s = 1 ∨ s = -1) (u : ℝ) (hu : u ∈ Icc (-4 : ℝ) 4) :
    HasDerivAt (signPiece s) (s / 8 / (1 + s / 8 * u) + cS * u) u := by
  have h1 : HasDerivAt (fun x => 1 + s / 8 * x) (s / 8) u := by
    simpa using ((hasDerivAt_id u).const_mul (s / 8)).const_add 1
  have h2 := h1.log (by linarith [(arg_mem hs hu).1])
  have h3 : HasDerivAt (fun x : ℝ => cS / 2 * x ^ 2) (cS * u) u := by
    have := (hasDerivAt_pow 2 u).const_mul (cS / 2)
    exact this.congr_deriv (by push_cast; ring)
  exact h2.add h3

theorem signPiece_concave {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ConcaveOn ℝ (Icc (-4 : ℝ) 4) (signPiece s) := by
  refine concave_of_hasDeriv (signPiece_hasDeriv hs) fun x hx y hy hxy => ?_
  obtain ⟨hA1, hA2⟩ := arg_mem hs hx
  obtain ⟨hB1, hB2⟩ := arg_mem hs hy
  set A := 1 + s / 8 * x
  set B := 1 + s / 8 * y
  have hA : 0 < A := by linarith
  have hB : 0 < B := by linarith
  have e : s / 8 / B - s / 8 / A = (x - y) / (64 * (A * B)) := by
    rw [div_sub_div _ _ hB.ne' hA.ne', div_eq_div_iff (by positivity) (by positivity)]
    have := sq_sign hs
    simp only [A, B]
    linear_combination ((1 + s / 8 * x) * (1 + s / 8 * y) * (x - y)) * this
  have hAB : A * B ≤ 9 / 4 := by nlinarith
  have hAB0 : 0 < A * B := mul_pos hA hB
  have hxy' : x - y ≤ 0 := by linarith
  have h1 : (x - y) / (64 * (A * B)) ≤ (x - y) / 144 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have : s / 8 / B + cS * y - (s / 8 / A + cS * x) ≤ 0 := by
    have : s / 8 / B + cS * y - (s / 8 / A + cS * x) = (s / 8 / B - s / 8 / A) + cS * (y - x) := by
      ring
    rw [this, e]
    unfold cS
    linarith
  linarith

theorem signPiece_lip {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∀ x ∈ Icc (-4 : ℝ) 4, ∀ y ∈ Icc (-4 : ℝ) 4,
      |signPiece s x - signPiece s y| ≤ (1 / 4 + 4 * cS) * |x - y| := by
  refine lip_of_hasDeriv (signPiece_hasDeriv hs) fun u hu => ?_
  obtain ⟨hA1, hA2⟩ := arg_mem hs hu
  have hA : 0 < 1 + s / 8 * u := by linarith
  have h1 : |s / 8 / (1 + s / 8 * u)| ≤ 1 / 4 := by
    rw [abs_div, abs_div, abs_sign hs, abs_of_pos hA, div_le_iff₀ hA]
    norm_num
    linarith
  have h2 : |cS * u| ≤ 4 * cS := by
    rw [abs_mul, abs_of_pos (by unfold cS; norm_num)]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [hu.1], hu.2⟩) (by unfold cS; norm_num)
  calc |s / 8 / (1 + s / 8 * u) + cS * u| ≤ |s / 8 / (1 + s / 8 * u)| + |cS * u| := abs_add_le _ _
    _ ≤ 1 / 4 + 4 * cS := add_le_add h1 h2

lemma quadPiece_hasDeriv (y : ℝ) : HasDerivAt quadPiece (-(cS * y)) y := by
  have := (hasDerivAt_pow 2 y).const_mul (-(cS / 2))
  exact this.congr_deriv (by push_cast; ring)

theorem quadPiece_concave (A : ℝ) : ConcaveOn ℝ (Icc (-A) A) quadPiece :=
  concave_of_hasDeriv (fun y _ => quadPiece_hasDeriv y) fun x _ y _ hxy => by
    have : 0 < cS := by unfold cS; norm_num
    nlinarith

theorem quadPiece_lip (A : ℝ) :
    ∀ x ∈ Icc (-A) A, ∀ y ∈ Icc (-A) A, |quadPiece x - quadPiece y| ≤ (cS * A) * |x - y| := by
  refine lip_of_hasDeriv (fun y _ => quadPiece_hasDeriv y) fun u hu => ?_
  have : 0 < cS := by unfold cS; norm_num
  rw [abs_neg, abs_mul, abs_of_pos this]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hu.1, hu.2⟩) this.le

theorem log_concave {m M : ℝ} (hm : 0 < m) : ConcaveOn ℝ (Icc m M) log :=
  strictConcaveOn_log_Ioi.concaveOn.subset (fun _ hu => lt_of_lt_of_le hm hu.1) (convex_Icc m M)

theorem log_lip {m M : ℝ} (hm : 0 < m) :
    ∀ x ∈ Icc m M, ∀ y ∈ Icc m M, |log x - log y| ≤ (1 / m) * |x - y| := by
  refine lip_of_hasDeriv (f' := fun u => u⁻¹)
    (fun u hu => hasDerivAt_log (by linarith [hu.1])) fun u hu => ?_
  have hu0 : 0 < u := lt_of_lt_of_le hm hu.1
  rw [abs_of_pos (inv_pos.mpr hu0), one_div]
  exact inv_anti₀ hm hu.1

/-- The sign score in pieces. -/
theorem exactSign_eq {n H : ℕ} {a : ActionLaw n H} (S : Scorer a) (k : Fin H) (ι : Fin k → Fin n)
    (s o : Fin k → Bool) (i : Fin n) (σ : Bool) :
    exactSign S k ι s o i σ =
      signPiece (sgn σ 1) (S.x k ι s o i + S.t k ι s o i) +
        quadPiece (S.x k ι s o i - S.t k ι s o i) - 2 * cS * S.h k ι s o := by
  unfold exactSign signPiece quadPiece
  cases σ <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte] <;> ring_nf

/-! Line families. -/

/-- A fixed family of rational lines within `ε` below `f` on `[l, r]`. -/
structure Lines (f : ℝ → ℝ) (l r ε : ℝ) where
  N : ℕ
  pos : 0 < N
  A : Fin N → ℚ × ℚ
  below : ∀ u ∈ Icc l r, ∃ j, lineEval (A j) u ≤ f u
  close : ∀ u ∈ Icc l r, ∀ j, f u - ε ≤ lineEval (A j) u

/-- The minimum of the lines. -/
def Lines.min {f : ℝ → ℝ} {l r ε : ℝ} (F : Lines f l r ε) (u : ℝ) : ℝ :=
  univ.inf' ⟨⟨0, F.pos⟩, mem_univ _⟩ fun j => lineEval (F.A j) u

lemma Lines.min_le {f : ℝ → ℝ} {l r ε : ℝ} (F : Lines f l r ε) {u : ℝ} (hu : u ∈ Icc l r) :
    F.min u ≤ f u :=
  (min_lines_mem F.pos F.below F.close u hu).2 _ fun j => inf'_le _ (mem_univ j)

lemma Lines.le_min {f : ℝ → ℝ} {l r ε : ℝ} (F : Lines f l r ε) {u : ℝ} (hu : u ∈ Icc l r) :
    f u - ε ≤ F.min u :=
  (min_lines_mem F.pos F.below F.close u hu).1

lemma lines_exist {f : ℝ → ℝ} {l r L ε : ℝ} (hlr : l < r) (hε : 0 < ε)
    (hf : ConcaveOn ℝ (Icc l r) f)
    (hLip : ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, |f x - f y| ≤ L * |x - y|) :
    Nonempty (Lines f l r ε) := by
  obtain ⟨N, A, h1, h2⟩ := exists_lines hlr hε hf hLip
  have hN : 0 < N := by
    obtain ⟨j, _⟩ := h1 l ⟨le_rfl, hlr.le⟩
    exact Fin.pos j
  exact ⟨⟨N, hN, A, h1, h2⟩⟩

/-- The four families of the implementation, for the error `ε` and the box `[m₀, M₀]` of the
remaining argument `|F_w| d_w(Θ)`. -/
structure ScoreLines (ε m₀ M₀ : ℝ) where
  plus : Lines (signPiece 1) (-4) 4 ε
  minus : Lines (signPiece (-1)) (-4) 4 ε
  quad : Lines quadPiece (-12) 12 ε
  rest : Lines log m₀ M₀ ε

theorem exists_score_lines {ε m₀ M₀ : ℝ} (hε : 0 < ε) (hm : 0 < m₀) (hmM : m₀ < M₀) :
    Nonempty (ScoreLines ε m₀ M₀) := by
  obtain ⟨F₁⟩ := lines_exist (by norm_num) hε (signPiece_concave (Or.inl rfl))
    (signPiece_lip (Or.inl rfl))
  obtain ⟨F₂⟩ := lines_exist (by norm_num) hε (signPiece_concave (Or.inr rfl))
    (signPiece_lip (Or.inr rfl))
  obtain ⟨G⟩ := lines_exist (show (-12 : ℝ) < 12 by norm_num) hε (quadPiece_concave 12)
    (quadPiece_lip 12)
  obtain ⟨R⟩ := lines_exist hmM hε (log_concave hm) (log_lip hm)
  exact ⟨⟨F₁, F₂, G, R⟩⟩

/-! The implementation at the tight scorer. -/

variable {n H : ℕ}

/-- The sign family for the opposing sign `σ`. -/
def ScoreLines.sign {ε m₀ M₀ : ℝ} (L : ScoreLines ε m₀ M₀) (σ : Bool) (u : ℝ) : ℝ :=
  if σ then L.plus.min u else L.minus.min u

lemma sgn_one (σ : Bool) : sgn σ 1 = if σ then 1 else -1 := by cases σ <;> rfl

lemma ScoreLines.sign_le {ε m₀ M₀ : ℝ} (L : ScoreLines ε m₀ M₀) (σ : Bool) {u : ℝ}
    (hu : u ∈ Icc (-4 : ℝ) 4) :
    L.sign σ u ≤ signPiece (sgn σ 1) u ∧ signPiece (sgn σ 1) u - ε ≤ L.sign σ u := by
  cases σ
  · simp only [ScoreLines.sign, Bool.false_eq_true, ↓reduceIte, sgn]
    exact ⟨L.minus.min_le hu, L.minus.le_min hu⟩
  · simp only [ScoreLines.sign, ↓reduceIte, sgn]
    exact ⟨L.plus.min_le hu, L.plus.le_min hu⟩

lemma box_u (x : ℝ) {z : ℝ} (hz : |z| ≤ 4) : x + (z - x) ∈ Icc (-4 : ℝ) 4 := by
  rw [show x + (z - x) = z by ring]; exact ⟨(abs_le.mp hz).1, (abs_le.mp hz).2⟩

lemma box_y {x z : ℝ} (hx : |x| ≤ 4) (hz : |z| ≤ 4) : x - (z - x) ∈ Icc (-12 : ℝ) 12 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  obtain ⟨h3, h4⟩ := abs_le.mp hz
  constructor <;> linarith

/-- `|F_w| d_w(Θ)` at the tight scorer lies in `[m₀, N + 1]` on the cell, `N` the number of
tables, when the opposing law is `≥ m₀`. -/
lemma rest_arg_mem (b : ActionLaw n H) {m₀ : ℝ} (hb : ∀ ι φ, m₀ ≤ b.law ι φ)
    (ι : Addr n H) (w : Signs H × Signs H) (φ : Table H) (hφ : chi w φ = 1) :
    cardF w * condLaw b ι w φ ∈ Icc m₀ (Fintype.card (Table H) + 1) := by
  have hr := b.reach_pos ι w.2 w.1 H le_rfl
  have hag : Agrees φ w.2 w.1 H := by
    by_contra h; simp [chi, h] at hφ
  have hlaw_le : b.law ι φ ≤ reach (b.law ι) w.2 w.1 H := by
    unfold reach
    have := Finset.single_le_sum (f := fun θ => if Agrees θ w.2 w.1 H then b.law ι θ else 0)
      (fun θ _ => by split_ifs <;> [exact (b.pos ι θ).le; exact le_rfl]) (mem_univ φ)
    simpa [hag] using this
  have hc1 : condLaw b ι w φ ≤ 1 := by
    unfold condLaw; rw [div_le_one hr]; exact hlaw_le
  have hc0 := condLaw_pos b ι w φ
  have hF1 : 1 ≤ cardF w := by
    unfold cardF
    have := Finset.single_le_sum (f := fun θ => chi w θ)
      (fun θ _ => by unfold chi; split_ifs <;> norm_num) (mem_univ φ)
    simpa [hφ] using this
  have hFN : cardF w ≤ Fintype.card (Table H) := by
    unfold cardF
    calc ∑ θ, chi w θ ≤ ∑ _θ : Table H, (1 : ℝ) :=
          sum_le_sum fun θ _ => by unfold chi; split_ifs <;> norm_num
      _ = Fintype.card (Table H) := by simp
  constructor
  · calc m₀ ≤ condLaw b ι w φ := tight_d_lower b ι w φ (hb ι φ)
      _ = 1 * condLaw b ι w φ := (one_mul _).symm
      _ ≤ cardF w * condLaw b ι w φ := mul_le_mul_of_nonneg_right hF1 hc0.le
  · calc cardF w * condLaw b ι w φ ≤ cardF w * 1 := mul_le_mul_of_nonneg_left hc1 (by linarith)
      _ ≤ Fintype.card (Table H) + 1 := by linarith

/-- The implementation by the minima of the lines at the tight scorer with score vector `x`,
`|x| ≤ 4` (off the cell the remaining score is left exact; it is never used there). -/
def lineImpl {ε m₀ : ℝ} (L : ScoreLines ε m₀ (Fintype.card (Table H) + 1)) (a b : ActionLaw n H)
    (x : HField n H) (hx : ∀ k ι s o i, |x k ι s o i| ≤ 4) (hb : ∀ ι φ, m₀ ≤ b.law ι φ) :
    Impl (tightScorer a b x) where
  g k ι s o i σ := L.sign σ (x k ι s o i + (tightScorer a b x).t k ι s o i) +
    L.quad.min (x k ι s o i - (tightScorer a b x).t k ι s o i) -
      2 * cS * (tightScorer a b x).h k ι s o
  r ι w φ := if chi w φ = 1 then L.rest.min (cardF w * (tightScorer a b x).d ι w φ)
    else log (cardF w * (tightScorer a b x).d ι w φ)
  g_le k ι s o i σ := by
    rw [exactSign_eq]
    have h1 := (L.sign_le σ (box_u (x k ι s o i) (b.bound k ι o s i))).1
    have h2 := L.quad.min_le (box_y (hx k ι s o i) (b.bound k ι o s i))
    simp only [tightScorer] at h1 h2 ⊢
    linarith
  r_le ι w φ := by
    split_ifs with hφ
    · exact L.rest.min_le (rest_arg_mem b hb ι w φ hφ)
    · exact le_rfl

theorem lineImpl_sign {ε m₀ : ℝ} (L : ScoreLines ε m₀ (Fintype.card (Table H) + 1))
    (a b : ActionLaw n H) (x : HField n H) (hx : ∀ k ι s o i, |x k ι s o i| ≤ 4)
    (hb : ∀ ι φ, m₀ ≤ b.law ι φ) :
    ∀ k ι s o i σ, exactSign (tightScorer a b x) k ι s o i σ - 2 * ε ≤
      (lineImpl L a b x hx hb).g k ι s o i σ := by
  intro k ι s o i σ
  rw [exactSign_eq]
  have h1 := (L.sign_le σ (box_u (x k ι s o i) (b.bound k ι o s i))).2
  have h2 := L.quad.le_min (box_y (hx k ι s o i) (b.bound k ι o s i))
  simp only [lineImpl, tightScorer] at h1 h2 ⊢
  linarith

theorem lineImpl_rest {ε m₀ : ℝ} (hε : 0 ≤ ε) (L : ScoreLines ε m₀ (Fintype.card (Table H) + 1))
    (a b : ActionLaw n H) (x : HField n H) (hx : ∀ k ι s o i, |x k ι s o i| ≤ 4)
    (hb : ∀ ι φ, m₀ ≤ b.law ι φ) :
    ∀ ι w φ, log (cardF w * (tightScorer a b x).d ι w φ) - ε ≤ (lineImpl L a b x hx hb).r ι w φ := by
  intro ι w φ
  simp only [lineImpl]
  split_ifs with hφ
  · exact L.rest.le_min (rest_arg_mem b hb ι w φ hφ)
  · linarith

/-- `eq:lower` by rational lines: for fixed families with `ε = η₀/(2H+1)`, against every
opposing law `b ≥ m₀`, `⟨U_impl, b⟩ ≥ Ent(b) − η₀` at the tight scorer, for every own law and
every score vector `|x| ≤ 4`. -/
theorem eq_lower_lines {m₀ : ℝ}
    (L : ScoreLines (eta0 / (2 * H + 1)) m₀ (Fintype.card (Table H) + 1))
    (a b : ActionLaw n H) (x : HField n H) (hx : ∀ k ι s o i, |x k ι s o i| ≤ 4)
    (hb : ∀ ι φ, m₀ ≤ b.law ι φ) :
    KLlaw b (uniformLaw n H) - eta0 ≤ pairing (Uimpl (lineImpl L a b x hx hb)) b :=
  eq_lower_paper a b x (lineImpl L a b x hx hb) (lineImpl_sign L a b x hx hb)
    (lineImpl_rest (by unfold eta0; positivity) L a b x hx hb)

/-- The families exist for every `m₀ ∈ (0, 1]`. -/
theorem exists_paper_lines {m₀ : ℝ} (hm : 0 < m₀) (hm1 : m₀ ≤ 1) :
    Nonempty (ScoreLines (eta0 / (2 * H + 1)) m₀ (Fintype.card (Table H) + 1)) :=
  exists_score_lines (by unfold eta0; positivity) hm (by
    have : (0 : ℝ) < Fintype.card (Table H) := Nat.cast_pos.mpr card_table_pos
    linarith)

end Lemmata.SparseEquilibria.Exchange
