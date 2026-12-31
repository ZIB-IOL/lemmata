module

public import Lemmata.RollingBallRegret.Geometry
public import Mathlib.Tactic

/-! The two core moves and one frozen ball displacement in a pair refresh.
Label the retained entry first, breaking ties in a fixed order in the worker.
The targets and the list are in the virtual, translated coordinates. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown.Refresh
open scoped RealInnerProductSpace
variable {n : ℕ} {a b l s : ℝ} {g v x y x' y' : Space n}

/-- Gain in the support score of the perturbed query. -/
noncomputable def gain (g : Space n) (l : ℝ) (x x' : Space n) : ℝ :=
  ⟪g + l • x, x' - x⟫

theorem tilt_ne_zero (hg : ‖g‖ = 1) (hl : 0 ≤ l) (hx : l * ‖x‖ < 1) :
    g + l • x ≠ 0 := by
  intro h
  have he := congrArg norm (eq_neg_of_add_eq_zero_left h)
  rw [hg, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hl] at he
  exact hx.ne he.symm

theorem tilt_close (hg : ‖g‖ = 1) (hl : 0 ≤ l) (hl1 : l < 1) (hx : ‖x‖ ≤ 1) :
    ‖g - unitDirection (g + l • x)‖ ≤ 2 * l := by
  let d := g + l • x
  have hd : d ≠ 0 := tilt_ne_zero hg hl ((mul_le_of_le_one_right hl hx).trans_lt hl1)
  have he : ‖d‖ • unitDirection d = d := by simp [unitDirection, smul_smul, hd]
  have hgd : ‖d - g‖ ≤ l := by
    simp only [d, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hl]
    exact mul_le_of_le_one_right hl hx
  have hdu : ‖d - unitDirection d‖ ≤ l := by
    rw [show d - unitDirection d = (‖d‖ - 1) • unitDirection d by rw [sub_smul, he, one_smul],
      norm_smul, Real.norm_eq_abs, norm_unitDirection hd, mul_one]
    simpa [hg] using (abs_norm_sub_norm_le d g).trans hgd
  calc
    _ ≤ ‖g - d‖ + ‖d - unitDirection d‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ _ := by rw [norm_sub_rev g d]; linarith

/-- Deconvolving the actual reply at a unit direction yields a core
maximizer. The input need not itself be normalized. -/
theorem oracle_gain {anchor : Space n} {D r : ℝ} {C : Body anchor D r}
    (O : Oracle C) (hr : 0 ≤ r) (hx : x ∈ C.core) (hd : g + l • x ≠ 0) :
    let v := unitDirection (g + l • x)
    let z := O.answer (-v) - r • v
    z ∈ C.core ∧ 0 ≤ gain g l x z := by
  let v := unitDirection (g + l • x)
  obtain ⟨hz, hmax⟩ := O.core_reply C hr (q := -v) (by simpa [v] using norm_unitDirection hd)
  rw [smul_neg, ← sub_eq_add_neg] at hz hmax
  refine ⟨hz, ?_⟩
  have he : ‖g + l • x‖ • v = g + l • x := by simp [v, unitDirection, smul_smul, hd]
  have h : 0 ≤ ⟪v, O.answer (-v) - r • v - x⟫ := by
    rw [inner_sub_right, sub_nonneg]
    simpa using hmax x hx
  have hm := mul_nonneg (norm_nonneg (g + l • x)) h
  rw [← real_inner_smul_left, he] at hm
  exact hm

/-- The factor one half permits charging only the longer new core. -/
theorem core_bracket (hg : ‖g‖ = 1) (l : ℝ) (x x' : Space n) :
    ‖g - l • (x' - x)‖ ≤
      1 - l * gain g l x x' + l ^ 2 / 2 * (‖x'‖ ^ 2 - ‖x‖ ^ 2) := by
  have he : ‖g - l • (x' - x)‖ ^ 2 =
      1 - 2 * l * gain g l x x' + l ^ 2 * (‖x'‖ ^ 2 - ‖x‖ ^ 2) := by
    simp only [gain, ← real_inner_self_eq_norm_sq, inner_add_left, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm g x', real_inner_comm g x, real_inner_comm x x',
      real_inner_self_eq_norm_sq g, hg]
    ring
  nlinarith only [he, sq_nonneg (‖g - l • (x' - x)‖ - 1)]

theorem ball_bracket (hg : ‖g‖ = 1) (hv : ‖v‖ = 1) (ha : 0 ≤ a)
    (hl : 0 < l) (hal : a * l ≤ 1) (hclose : ‖g - v‖ ≤ 2 * l) :
    ‖g + (a * l) • (g - v)‖ ≤ 1 + 4 * a * l ^ 3 := by
  have he : ‖g + (a * l) • (g - v)‖ ^ 2 =
      1 + a * l * (1 + a * l) * ‖g - v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real,
      hg, hv, mul_pow (a * l), norm_sub_sq_real g v, hg, hv]
    ring
  have hb : a * l * (1 + a * l) * ‖g - v‖ ^ 2 ≤ a * l * 2 * (2 * l) ^ 2 := by
    gcongr
    linarith
  nlinarith only [he, hb, sq_nonneg (‖g + (a * l) • (g - v)‖ - 1)]

/-- One bracket pays for each of the two cores and one for the frozen ball. -/
theorem residual (hg : ‖g‖ = 1) (hv : ‖v‖ = 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : 0 < l) (hal : a * l ≤ 1) (hclose : ‖g - v‖ ≤ 2 * l)
    (hs : 0 ≤ s) (x y x' y' : Space n) :
    ‖s • g - b • ((x' - x) + (y' - y) + a • v)‖ ≤
      max (s - a * b) (a * b + 6 * b / l) - b * (gain g l x x' + gain g l y y') +
        b * l / 2 * (‖x'‖ ^ 2 + ‖y'‖ ^ 2 - ‖x‖ ^ 2 - ‖y‖ ^ 2) + 4 * b * a * l ^ 2 := by
  let d := b / l
  let c := a * b + 3 * d
  let X := g - l • (x' - x)
  let Y := g - l • (y' - y)
  let V := g + (a * l) • (g - v)
  have hd : 0 ≤ d := div_nonneg hb hl.le
  have hdl : d * l = b := div_mul_cancel₀ _ hl.ne'
  have he : s • g - b • ((x' - x) + (y' - y) + a • v) =
      (s - c) • g + d • (X + Y + V) := by
    unfold c X Y V
    rw [← hdl]
    module
  have htri : ‖X + Y + V‖ ≤ ‖X‖ + ‖Y‖ + ‖V‖ :=
    (norm_add_le ..).trans (add_le_add_left (norm_add_le ..) _)
  have hsum := htri.trans (add_le_add (add_le_add (core_bracket hg l x x')
    (core_bracket hg l y y')) (ball_bracket hg hv ha hl hal hclose))
  have hspl : |s - c| + 3 * d ≤ max (s - a * b) (a * b + 6 * b / l) := by
    rw [show 6 * b / l = 6 * d by unfold d; ring]
    unfold c
    rcases le_total 0 (s - (a * b + 3 * d)) with h | h
    · rw [abs_of_nonneg h]
      exact le_max_of_le_left (by linarith)
    · rw [abs_of_nonpos h]
      exact le_max_of_le_right (by linarith)
  rw [he]
  apply (norm_add_le ..).trans
  rw [norm_smul, norm_smul, hg, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hd, mul_one]
  apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hsum hd) _)
  rw [← hdl] at hspl ⊢
  linarith only [hspl]

/-- Charge on an active entry of mass `b`, created at coefficient `l`. -/
noncomputable def charge (b l : ℝ) (x : Space n) := b * l * (1 - ‖x‖ ^ 2)

/-- The retained entry has the larger new norm. Each old charge coefficient
can be as small as half the current one. -/
theorem charge_change {l₁ l₂ : ℝ} (hb : 0 ≤ b) (hl : 0 ≤ l)
    (h₁ : l / 2 ≤ l₁) (h₂ : l / 2 ≤ l₂) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hkeep : ‖y'‖ ≤ ‖x'‖) :
    b * l / 2 * (‖x'‖ ^ 2 + ‖y'‖ ^ 2 - ‖x‖ ^ 2 - ‖y‖ ^ 2) + charge b l x' ≤
      charge b l₁ x + charge b l₂ y := by
  have hold (z : Space n) (hz : ‖z‖ ≤ 1) (k : ℝ) (hk : l / 2 ≤ k) :
      charge b (l / 2) z ≤ charge b k z :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hb)
      (by nlinarith [norm_nonneg z])
  have hnew := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hkeep 2)
    (mul_nonneg hb hl)
  apply le_trans _ (add_le_add (hold x hx l₁ h₁) (hold y hy l₂ h₂))
  unfold charge
  linarith only [hnew]

/-- The pair estimate with an arbitrary charge `R` on all untouched entries.
Here `s • g` is the residual just after advancing the target. -/
theorem one_pair {l₁ l₂ R : ℝ} (hg : ‖g‖ = 1) (hv : ‖v‖ = 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 < l) (hal : a * l ≤ 1)
    (hclose : ‖g - v‖ ≤ 2 * l) (hs : 0 ≤ s)
    (h₁ : l / 2 ≤ l₁) (h₂ : l / 2 ≤ l₂) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hkeep : ‖y'‖ ≤ ‖x'‖) :
    ‖s • g - b • ((x' - x) + (y' - y) + a • v)‖ + (R + charge b l x') ≤
      max (s - a * b) (a * b + 6 * b / l) + (R + charge b l₁ x + charge b l₂ y) -
        b * (gain g l x x' + gain g l y y') + 4 * b * a * l ^ 2 := by
  linarith only [residual hg hv ha hb hl hal hclose hs x y x' y',
    charge_change hb hl.le h₁ h₂ hx hy hkeep]

end Lemmata.RollingBallRegret.Unknown.Refresh
