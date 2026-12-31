module

public import Lemmata.RollingBallRegret.Geometric.Algorithm
public import Lemmata.RollingBallRegret.Model
public import Mathlib.Tactic

/-!
# Progress, certification and regret at a tolerance

`tex/addenda/inner_radius_geometric.tex`, the feasibility paragraph of
Section 2, Lemma 5 (progress over one round), Lemma 6 (progress pays for
clipping) and Proposition 7 (regret at tolerance `h`).
-/

@[expose] public section
namespace Lemmata.RollingBallRegret.Geometric

open Finset
open scoped RealInnerProductSpace

variable {n m : ℕ} {x₀ : Space n} {D r : ℝ}

theorem drop_nonneg (D r b : ℝ) : 0 ≤ drop D r b := by unfold drop; positivity

theorem drop_self (D r : ℝ) : drop D r r = 0 := by simp [drop]

/-- `b ↦ (b-r)²/2 · (b/(b+2D))²` is monotone on `[r, ∞)`. -/
theorem drop_mono {D r b b' : ℝ} (hD : 0 ≤ D) (hr : 0 ≤ r) (hb : r ≤ b) (hbb : b ≤ b') :
    drop D r b ≤ drop D r b' := by
  unfold drop
  have hb0 : 0 ≤ b := hr.trans hb
  have h1 : (b - r) ^ 2 ≤ (b' - r) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h2 : b / (b + 2 * D) ≤ b' / (b' + 2 * D) := by
    rcases hb0.eq_or_lt with h | h
    · rw [← h, zero_div]; exact div_nonneg (by linarith) (by linarith)
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have h3 : (b / (b + 2 * D)) ^ 2 ≤ (b' / (b' + 2 * D)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  exact mul_le_mul (by linarith) h3 (by positivity) (by nlinarith)

theorem potential_nonneg (u : Space n) (p : State n) : 0 ≤ potential u p := by
  unfold potential; positivity

variable (C : Body x₀ D r) (O : Oracle C)

include C in
theorem diam_nonneg : 0 ≤ D := (norm_nonneg _).trans (C.diameter _ C.anchor_mem _ C.anchor_mem)

/-- One slot of the loop: an active slot is one correction (Lemma 3),
an inactive slot leaves the state unchanged. -/
theorem slot_spec (hr : 0 ≤ r) {p : State n} (hk : p.2 ∈ C.core) :
    (slotStep D r p (O.answer (slotQuery r p))).2 ∈ C.core ∧
    sep (slotStep D r p (O.answer (slotQuery r p))) ≤ sep p ∧
    ∀ u ∈ C.carrier, potential u (slotStep D r p (O.answer (slotQuery r p))) ≤ potential u p ∧
      (r < sep p →
        drop D r (sep p) ≤ potential u p - potential u (slotStep D r p (O.answer (slotQuery r p)))) := by
  by_cases h : r < sep p
  · have hp' : slotStep D r p (O.answer (slotQuery r p)) = corr D r p (O.answer (corrQuery p)) := by
      simp [slotStep, slotQuery, h]
    obtain ⟨h1, h2, h3⟩ := one_correction C O hr hk h
    rw [hp']
    refine ⟨h1, h2, fun u hu => ⟨?_, fun _ => h3 u hu⟩⟩
    have := h3 u hu
    have := drop_nonneg D r (sep p)
    linarith
  · have hp' : slotStep D r p (O.answer (slotQuery r p)) = p := by simp [slotStep, h]
    rw [hp']; exact ⟨hk, le_rfl, fun u _ => ⟨le_rfl, fun h' => absurd h' h⟩⟩

/-- The clipping error `E = (‖z-k‖ - r)₊` left after the slots. -/
noncomputable def clipError (r : ℝ) (p : State n) : ℝ := max 0 (sep p - r)

/-- Lemma 5 (progress over one round). If every reply answers its slot query, the
final center is certified and, for every comparator, the potential drops by at
least `m · E²/2 · ((r+E)/(r+E+2D))²`, where `E` is the final clipping error. -/
theorem batch (hr : 0 ≤ r) {p : State n} (hk : p.2 ∈ C.core) {rep : ℕ → Space n}
    (hrep : ∀ j < m, rep j = O.answer (slotQuery r (runSlots D r p rep j))) :
    (runSlots D r p rep m).2 ∈ C.core ∧ ∀ u ∈ C.carrier,
      m * drop D r (r + clipError r (runSlots D r p rep m)) ≤
        potential u p - potential u (runSlots D r p rep m) := by
  set S := runSlots D r p rep with hS
  have hD := diam_nonneg C
  have hstep : ∀ j < m, S (j + 1) = slotStep D r (S j) (O.answer (slotQuery r (S j))) := by
    intro j hj; change slotStep D r (S j) (rep j) = _; rw [hrep j hj]
  have hcore : ∀ j ≤ m, (S j).2 ∈ C.core := by
    intro j hj
    induction j with
    | zero => exact hk
    | succ j ih => rw [hstep j hj]; exact (slot_spec C O hr (ih (by omega))).1
  have hsep : ∀ j < m, sep (S (j + 1)) ≤ sep (S j) := fun j hj => by
    rw [hstep j hj]; exact (slot_spec C O hr (hcore j hj.le)).2.1
  have hanti : ∀ i j, j + i ≤ m → sep (S (j + i)) ≤ sep (S j) := by
    intro i
    induction i with
    | zero => intro j _; exact le_rfl
    | succ i ih => intro j hji; exact (hsep (j + i) (by omega)).trans (ih j (by omega))
  refine ⟨hcore m le_rfl, fun u hu => ?_⟩
  set δ := drop D r (r + clipError r (S m))
  have hone : ∀ j < m, δ ≤ potential u (S j) - potential u (S (j + 1)) := by
    intro j hj
    have hspec := (slot_spec C O hr (hcore j hj.le)).2.2 u hu
    rw [← hstep j hj] at hspec
    by_cases hE : 0 < sep (S m) - r
    · have hmj : sep (S m) ≤ sep (S j) := by
        have := hanti (m - j) j (by omega); rwa [Nat.add_sub_cancel' hj.le] at this
      have hact : r < sep (S j) := by linarith
      have hδ : δ = drop D r (sep (S m)) := by
        simp only [δ, clipError, max_eq_right hE.le]; ring_nf
      rw [hδ]
      exact (drop_mono hD hr (by linarith) hmj).trans (hspec.2 hact)
    · have hδ : δ = 0 := by
        simp only [δ, clipError, max_eq_left (not_lt.mp hE), add_zero, drop_self]
      rw [hδ]; linarith [hspec.1]
  have hsum : ∀ j ≤ m, (j : ℝ) * δ ≤ potential u p - potential u (S j) := by
    intro j hj
    induction j with
    | zero => simp [hS, runSlots]
    | succ j ih =>
      have := ih (by omega)
      have := hone j (by omega)
      push_cast; linarith
  exact hsum m le_rfl

/-! ## The realized trajectory of Algorithm 1 -/

variable {D' r' η : ℝ} {e : Space n} {ω : ℕ → Round (Space n) m}

/-- The ball of every round `t ≥ 1` is certified on every consistent body. -/
theorem post_core (hr : 0 ≤ r) (he : ‖e‖ = 1) (hm : 0 < m) {k : ℕ}
    (hc : (strategy (m := m) D r η e).Consistent O ω k) :
    ∀ t, 1 ≤ t → t < k → (post D r η e ω t).2 ∈ C.core := by
  intro t ht htk
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0
      have hy := reply_one D r η e ω O hc htk hm
      simp only [post, roundEnd, ↓reduceIte, hy, zero_add]
      exact (O.core_reply C hr he).1
    · have hpre : (pre D r η e ω (t + 1)).2 ∈ C.core := by
        rw [pre_succ]; exact ih h0 (by omega)
      have hpost : post D r η e ω (t + 1) = runSlots D r (pre D r η e ω (t + 1)) (replies ω (t + 1)) m := by
        simp [post, roundEnd, show t ≠ 0 by omega]
      rw [hpost]
      exact (batch C O hr hpre fun j hj =>
        reply_eq D r η e ω O hc htk (by omega) (by omega) hj).1

/-- Lemma 5 along the trajectory, for rounds `t ≥ 2`. -/
theorem round_progress (hr : 0 ≤ r) (he : ‖e‖ = 1) (hm : 0 < m) {k : ℕ}
    (hc : (strategy (m := m) D r η e).Consistent O ω k) {t : ℕ} (ht : 2 ≤ t) (htk : t < k) :
    ∀ u ∈ C.carrier, m * drop D r (r + clipError r (post D r η e ω t)) ≤
      potential u (pre D r η e ω t) - potential u (post D r η e ω t) := by
  obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hpre : (pre D r η e ω (t + 1)).2 ∈ C.core := by
    rw [pre_succ]; exact post_core C O hr he hm hc t (by omega) (by omega)
  have hpost : post D r η e ω (t + 1) = runSlots D r (pre D r η e ω (t + 1)) (replies ω (t + 1)) m := by
    simp [post, roundEnd, show t ≠ 0 by omega]
  rw [hpost]
  exact (batch C O hr hpre fun j hj =>
    reply_eq D r η e ω O hc htk (by omega) (by omega) hj).2

theorem clipPlay_mem {p : State n} (hr : 0 ≤ r) (hk : p.2 ∈ C.core) : clipPlay r p ∈ C.carrier :=
  hk _ (norm_clip_le hr _)

theorem norm_sub_clipPlay (hr : 0 ≤ r) (p : State n) : ‖p.1 - clipPlay r p‖ = clipError r p := by
  rw [clipPlay, show p.1 - (p.2 + clip r (p.1 - p.2)) = (p.1 - p.2) - clip r (p.1 - p.2) by abel,
    clip_error hr]
  rfl

/-- Feasibility (Section 2): every play of Algorithm 1 is certified. -/
theorem strategy_certified (hr : 0 ≤ r) (he : ‖e‖ = 1) (hm : 0 < m) :
    (strategy (m := m) D r η e).Certified x₀ D r := by
  intro C O ω t hc
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · subst h0; simpa [Strategy.position] using C.anchor_mem
  · rw [position_eq D r η e ω h0.ne']
    exact clipPlay_mem C hr (post_core C O hr he hm hc t h0 (by omega))

/-! ## Lemma 6 -/

/-- Lemma 6 (progress pays for clipping), as a statement about real numbers. -/
theorem payment {L h E P η : ℝ} {T : ℕ} (hL : 0 < L) (hr : 0 ≤ r) (hrD : 2 * r ≤ D)
    (hh : 0 < h) (hhD : h ≤ D) (hbal : D ^ 4 ≤ m * T * h ^ 2 * (r + h) ^ 2)
    (hη : η = D ^ 2 / (4 * L * T * h)) (hT : 0 < T) (hE : 0 ≤ E)
    (hP : m * drop D r (r + E) ≤ P) : L * E - P / η ≤ 2 * L * h := by
  have hD : 0 < D := hh.trans_le hhD
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hη0 : 0 < η := by rw [hη]; positivity
  have hP0 : 0 ≤ P := le_trans (by have := drop_nonneg D r (r + E); positivity) hP
  have hPη : P / η = P * (4 * L * T * h) / D ^ 2 := by rw [hη]; field_simp
  rcases lt_or_ge E h with hEh | hEh
  · have : 0 ≤ P / η := div_nonneg hP0 hη0.le
    nlinarith
  · -- `(r+E)/(r+E+2D) ≥ (r+h)/(r+h+2D) ≥ (r+h)/(4D)`.
    have hq1 : (r + h) / (4 * D) ≤ (r + E) / (r + E + 2 * D) := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
    have hq2 : ((r + h) / (4 * D)) ^ 2 ≤ ((r + E) / (r + E + 2 * D)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hq1 2
    have hdrop : E ^ 2 * (r + h) ^ 2 / (32 * D ^ 2) ≤ drop D r (r + E) := by
      have : drop D r (r + E) = E ^ 2 / 2 * ((r + E) / (r + E + 2 * D)) ^ 2 := by
        simp [drop]
      rw [this]
      calc E ^ 2 * (r + h) ^ 2 / (32 * D ^ 2) = E ^ 2 / 2 * ((r + h) / (4 * D)) ^ 2 := by
            field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hq2 (by positivity)
    -- `P ≥ D² E² / (32 T h²)`, hence `P/η ≥ L E²/(8h)`.
    have hm2 : (m : ℝ) * (r + h) ^ 2 * (T * h ^ 2) ≥ D ^ 4 := by nlinarith
    have hPl : D ^ 2 * E ^ 2 / (32 * T * h ^ 2) ≤ P := by
      refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left hdrop (by positivity)) hP)
      rw [div_le_iff₀ (by positivity)]
      have : (m : ℝ) * (E ^ 2 * (r + h) ^ 2 / (32 * D ^ 2)) * (32 * T * h ^ 2) =
          E ^ 2 * ((m : ℝ) * (r + h) ^ 2 * (T * h ^ 2)) / D ^ 2 := by field_simp
      rw [this, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg E]
    have hPη' : L * E ^ 2 / (8 * h) ≤ P / η := by
      rw [hPη, le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right hPl (by positivity : (0 : ℝ) ≤ 4 * L * T * h)
      calc L * E ^ 2 / (8 * h) * D ^ 2 = D ^ 2 * E ^ 2 / (32 * T * h ^ 2) * (4 * L * T * h) := by
            field_simp; ring
        _ ≤ _ := this
    -- `E - E²/(8h) ≤ 2h`.
    have hsq : L * E - L * E ^ 2 / (8 * h) ≤ 2 * L * h := by
      have : 2 * L * h - (L * E - L * E ^ 2 / (8 * h)) = L * (E - 4 * h) ^ 2 / (8 * h) := by
        field_simp; ring
      have : 0 ≤ L * (E - 4 * h) ^ 2 / (8 * h) := by positivity
      linarith
    linarith

/-! ## Proposition 7 -/

/-- Proposition 7 (regret at tolerance `h`). Under the balance condition (12),
Algorithm 1 with `η = D²/(4LTh)` has linearized regret at most `8LTh` against
every comparator, on every consistent realized path. -/
theorem regret_at_tolerance_nonneg {L h : ℝ} {T : ℕ} (hL : 0 < L) (hr0 : 0 ≤ r) (hrD : 2 * r ≤ D)
    (he : ‖e‖ = 1) (hm : 0 < m) (hT : 0 < T) (hh : 0 < h)
    (hTh : D ≤ T * h) (hTh2 : D ^ 2 ≤ T * h ^ 2) (hhD : h ≤ D)
    (hbal : D ^ 4 ≤ m * T * h ^ 2 * (r + h) ^ 2) (hη : η = D ^ 2 / (4 * L * T * h)) :
    (strategy (m := m) D r η e).LinearBound x₀ D L r T (8 * L * T * h) := by
  intro C O ω hc hg u hu
  have hD : 0 < D := hh.trans_le hhD
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hη0 : 0 < η := by rw [hη]; positivity
  set A := strategy (m := m) D r η e
  let W : ℕ → ℝ := fun t =>
    if t = 1 then potential u (post D r η e ω 1) else potential u (pre D r η e ω t)
  -- One-round inequality (14), for every round `1 ≤ t < T`.
  have hround : ∀ t, 1 ≤ t → t < T →
      ⟪(ω t).2, A.position x₀ ω t - u⟫ ≤ (W t - W (t + 1)) / η + η * L ^ 2 / 2 + 2 * L * h := by
    intro t ht htT
    set p := post D r η e ω t with hp
    set g := (ω t).2
    have hgL : ‖g‖ ≤ L := hg t htT
    rw [position_eq D r η e ω (by omega)]
    -- Clipping cost (13).
    have hclip : ⟪g, clipPlay r p - u⟫ ≤ ⟪g, p.1 - u⟫ + L * clipError r p := by
      have h1 : ⟪g, clipPlay r p - u⟫ = ⟪g, p.1 - u⟫ - ⟪g, p.1 - clipPlay r p⟫ := by
        rw [← inner_sub_right]; congr 1; abel
      have h2 : -⟪g, p.1 - clipPlay r p⟫ ≤ L * clipError r p := by
        rw [← norm_sub_clipPlay hr0 p]
        exact (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right hgL (norm_nonneg _)))
      linarith
    -- Gradient step: exact expansion of the `z`-coordinate.
    have hpot : potential u (pre D r η e ω (t + 1)) =
        potential u p - η * ⟪g, p.1 - u⟫ + η ^ 2 / 2 * ‖g‖ ^ 2 := by
      rw [pre_succ]
      simp only [potential, ← hp]
      rw [show p.1 - η • g - u = (p.1 - u) - η • g by abel, norm_sub_sq_real, norm_smul,
        real_inner_smul_right, real_inner_comm, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hg2 : η ^ 2 / 2 * ‖g‖ ^ 2 ≤ η ^ 2 / 2 * L ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hgL 2) (by positivity)
    have hlin : ⟪g, p.1 - u⟫ ≤ (potential u p - potential u (pre D r η e ω (t + 1))) / η +
        η * L ^ 2 / 2 := by
      have hG : ‖g‖ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgL 2
      rw [hpot, show (potential u p - (potential u p - η * ⟪g, p.1 - u⟫ + η ^ 2 / 2 * ‖g‖ ^ 2)) / η
        = ⟪g, p.1 - u⟫ - η / 2 * ‖g‖ ^ 2 by field_simp; ring]
      nlinarith [mul_le_mul_of_nonneg_left hG hη0.le]
    have hW1 : W (t + 1) = potential u (pre D r η e ω (t + 1)) := by
      simp [W, show t ≠ 0 by omega]
    rw [hW1]
    rcases Nat.lt_or_ge t 2 with h2 | h2
    · -- Round 1 plays the certified center itself: no clipping error.
      have h1 : t = 1 := by omega
      subst h1
      have hE : clipError r p = 0 := by
        simp only [hp, clipError, sep, post, roundEnd, ↓reduceIte, sub_self, norm_zero, zero_sub]
        exact max_eq_left (by linarith)
      have hWt : W 1 = potential u p := by simp [W, hp]
      rw [hWt]
      rw [hE, mul_zero, add_zero] at hclip
      have : 0 ≤ 2 * L * h := by positivity
      linarith [hlin, hclip]
    · have hWt : W t = potential u (pre D r η e ω t) := by simp [W, show t ≠ 1 by omega]
      rw [hWt]
      have hprog := round_progress C O hr0 he hm hc h2 htT u hu
      have hpay : L * clipError r p - (potential u (pre D r η e ω t) - potential u p) / η ≤
          2 * L * h := payment hL hr0 hrD hh hhD hbal hη hT (le_max_left _ _) hprog
      rw [← hp]
      have hsplit : (potential u (pre D r η e ω t) - potential u (pre D r η e ω (t + 1))) / η =
          (potential u p - potential u (pre D r η e ω (t + 1))) / η +
            (potential u (pre D r η e ω t) - potential u p) / η := by
        rw [← add_div]; ring_nf
      rw [hsplit]
      linarith
  -- Sum over rounds.
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  rw [sum_range_succ']
  have h0 : ⟪(ω 0).2, A.position x₀ ω 0 - u⟫ ≤ L * D := by
    simp only [Strategy.position, ↓reduceIte]
    exact (real_inner_le_norm _ _).trans (mul_le_mul (hg 0 (by omega))
      (C.diameter _ C.anchor_mem _ hu) (norm_nonneg _) hL.le)
  have hsum : ∑ i ∈ range T', ⟪(ω (i + 1)).2, A.position x₀ ω (i + 1) - u⟫ ≤
      ∑ i ∈ range T', ((W (i + 1) - W (i + 1 + 1)) / η + (η * L ^ 2 / 2 + 2 * L * h)) :=
    sum_le_sum fun i hi => by
      have := hround (i + 1) (by omega) (by simp at hi; omega); linarith
  rw [sum_add_distrib, ← sum_div, sum_range_sub' (fun i => W (i + 1)), sum_const, card_range,
    nsmul_eq_mul] at hsum
  -- `W 1 - W (T'+1) ≤ D²`.
  have hW : W 1 - W (T' + 1) ≤ D ^ 2 := by
    rcases Nat.eq_zero_or_pos T' with h | h
    · subst h; simp; positivity
    · have hk := post_core C O hr0 he hm hc 1 le_rfl (by omega)
      have hkC := C.core_subset hr0 hk
      have hp1 : (post D r η e ω 1).1 = (post D r η e ω 1).2 := by simp [post, roundEnd]
      have hW1 : W 1 = ‖(post D r η e ω 1).2 - u‖ ^ 2 := by
        simp only [W, ↓reduceIte, potential, hp1]; ring
      have hd := C.diameter _ hkC _ hu
      have hWT : 0 ≤ W (T' + 1) := by
        simp only [W]; split <;> exact potential_nonneg _ _
      rw [hW1]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hd 2]
  have hT' : (T' : ℝ) ≤ T' + 1 := by linarith
  push_cast at hTh hTh2 hTr hη ⊢
  have hDη : D ^ 2 / η = 4 * L * (T' + 1) * h := by rw [hη]; field_simp
  have hηL : (T' + 1) * (η * L ^ 2 / 2) ≤ L * (T' + 1) * h := by
    rw [hη]
    rw [show ((T' : ℝ) + 1) * (D ^ 2 / (4 * L * (T' + 1) * h) * L ^ 2 / 2) = L * D ^ 2 / (8 * h) by
      field_simp; ring]
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hWη : (W 1 - W (T' + 1)) / η ≤ D ^ 2 / η := div_le_div_of_nonneg_right hW hη0.le
  have hnn : 0 ≤ η * L ^ 2 / 2 + 2 * L * h := by positivity
  have := mul_le_mul_of_nonneg_right hT' hnn
  nlinarith

/-- Proposition 7 (regret at tolerance `h`). Under the balance condition (12),
Algorithm 1 with `η = D²/(4LTh)` has linearized regret at most `8LTh` against
every comparator, on every consistent realized path. -/
theorem regret_at_tolerance {L h : ℝ} {T : ℕ} (hL : 0 < L) (hr : 0 < r) (hrD : 2 * r ≤ D)
    (he : ‖e‖ = 1) (hm : 0 < m) (hT : 0 < T) (hh : 0 < h)
    (hTh : D ≤ T * h) (hTh2 : D ^ 2 ≤ T * h ^ 2) (hhD : h ≤ D)
    (hbal : D ^ 4 ≤ m * T * h ^ 2 * (r + h) ^ 2) (hη : η = D ^ 2 / (4 * L * T * h)) :
    (strategy (m := m) D r η e).LinearBound x₀ D L r T (8 * L * T * h) :=
  regret_at_tolerance_nonneg hL hr.le hrD he hm hT hh hTh hTh2 hhD hbal hη

end Lemmata.RollingBallRegret.Geometric
