module

public import Lemmata.SparseEquilibria.FinForcing
public import Lemmata.SparseEquilibria.Replace

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Replacing the empirical distributions in the game of `thm:finite`

"On each of the relevant blocks the one-hot next letter has conditional second moment matrix at
most `I/(8m̄)` … By `eq:pairing`, replacing `Z, W` by `Z₀, W₀` one at a time changes each expected
loss `E_{π̃} G_k` by at most `2D̄T/(8m̄√λ) = C²T/(4√λ)`."

For a class (2) instance `A` (`0 < A.n`):

* **`finLetter_vis_le`**: every visible letter of `p(z)`, `z ∈ S`, has probability at most
  `1/(8m̄)` (densities `|Table|·law/(C m̄) ≤ 1/(16 m̄)` since `|Table| < B`, arrays
  `(B − U)/(C m̄) ≤ 2B/(C m̄) = 1/(8m̄)`);
* `spre_eq_iff`, `cmass_spre` (`= prefP`), **`condL_eq`** (the conditional letter law is
  `nextV / prefP`);
* **`finPos_le`**: for a legal law on strings, every position marginal of a visible letter is at
  most `1/(8m̄)` (tower property and `fin_next_letter`);
* `pairD1_eq`, `pairD2_eq`: `D₁, D₂` as matching forms;
* **`fin_replace`**: for a joint law `μ` of strings with legal marginals and rank at most `T`,
  `|E_μ G_k − D̄ E_μ (Z₀ᵀ D_k W₀)| ≤ D̄ · 2T/(8m̄√λ)` for `k = 1, 2`, with `Z₀` computed from the
  row and `W₀` from the column marginal;
* **`fin_dev_row`**, **`fin_dev_col`**: a deviation by an independent power `w^{⊗λ}` has
  `E G₁ = D̄ E_q(wᵀD₁W₀)`, `E G₂ = D̄ E_p(Z₀ᵀD₂w)`.
-/

open Real Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax

variable {A : FullInstance} {H lam : ℕ}

/-- `finScale · B = 1/(16 m̄)`. -/
lemma finScale_capB (hn : 0 < A.n) : finScale A H * capB H = 1 / (16 * mBar A H) := by
  have := mBar_pos (H := H) hn
  have := capB_ge_two (H := H)
  unfold finScale; field_simp

/-- **Every visible letter has probability at most `1/(8m̄)` on `S`.** -/
theorem finLetter_vis_le (hn : 0 < A.n) {z : FVar A H ⊕ FVar A H → ℝ}
    (hz : SatAll (finRows A H) z) (a : FinVis A H) :
    (finLetter A H).p z (.inl a) ≤ 1 / (8 * mBar A H) := by
  obtain ⟨b, k, ι, φ⟩ := a
  obtain ⟨Aₗ, hq⟩ := finSide_inLift hz b
  have hs := finScale_pos (H := H) hn
  have hm := mBar_pos (H := H) hn
  have hsb := finScale_capB (H := H) hn
  have h16 : 1 / (16 * mBar A H) ≤ 1 / (8 * mBar A H) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  rw [finLetter_vis]
  cases k
  · rw [finVis_law]
    have h1 := hq.law_le_one ι φ
    have h0 := (hq.law_pos ι φ).le
    have hT := card_table_add_one_lt (H := H)
    have hT0 : (0 : ℝ) ≤ Fintype.card (Table H) := Nat.cast_nonneg _
    have : finScale A H * Fintype.card (Table H) * (ofVec (z ∘ finSide b)).law ι φ ≤
        finScale A H * capB H := by
      have : (Fintype.card (Table H) : ℝ) * (ofVec (z ∘ finSide b)).law ι φ ≤ capB H := by
        nlinarith
      nlinarith
    linarith
  · rw [finVis_U]
    have hU := (abs_le.mp (full_U_abs A hq hn ι φ)).1
    have hB := UCap_add_one_lt (H := H)
    have : finScale A H * (capB H - (ofVec (z ∘ finSide b)).U ι φ) ≤ 2 * (finScale A H * capB H) := by
      nlinarith
    rw [hsb] at this
    calc _ ≤ 2 * (1 / (16 * mBar A H)) := this
      _ = 1 / (8 * mBar A H) := by field_simp; ring

/-! ### Conditional letter laws as next-letter laws -/

section Cond
variable {Λ : Type*} [Fintype Λ]

omit [Fintype Λ] in
lemma spre_eq_iff (k : Fin lam) (s s' : Str Λ lam) :
    spre k s' = spre k s ↔ ∀ i : Fin lam, i < k → s' i = s i :=
  ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i.1 i.2⟩

lemma cmass_spre (r : Str Λ lam → ℝ) (k : Fin lam) (s : Str Λ lam) :
    cmass r (spre k) s = prefP r k s := by
  unfold cmass; rw [prefP_eq]
  simp only [spre_eq_iff]

/-- **The conditional letter law is the normalized next-letter law.** -/
lemma condL_eq (r : Str Λ lam → ℝ) (k : Fin lam) (s : Str Λ lam) (l : Λ) :
    condL r k s l = nextV r k s l / prefP r k s := by
  unfold condL condE
  rw [cmass_spre, nextV_apply]
  congr 1
  refine sum_congr rfl fun s' _ => ?_
  rw [spre_eq_iff]
  unfold ind
  by_cases h1 : ∀ i : Fin lam, i < k → s' i = s i
  · by_cases h2 : s' k = l
    · simp [h2]
    · simp [h2]
  · simp [h1]

end Cond

/-- **Position marginals of visible letters are at most `1/(8m̄)`** for a legal law on strings. -/
theorem finPos_le (hn : 0 < A.n) {r : FStr A H lam → ℝ} (hr : IsLaw r)
    (hL : r ∈ finLegal A H lam) (k : Fin lam) (a : FinVis A H) :
    ∑ s, r s * ind k (.inl a) s ≤ 1 / (8 * mBar A H) := by
  have ht := condE_tower hr.1 (key := spre k) (H := fun _ => (1 : ℝ)) (fun _ _ _ => rfl)
    (ind k (.inl a))
  simp only [one_mul] at ht
  rw [← ht]
  calc ∑ s, r s * condE r (spre k) (ind k (.inl a)) s ≤ ∑ s, r s * (1 / (8 * mBar A H)) := by
        refine sum_le_sum fun s _ => ?_
        by_cases h0 : r s = 0
        · rw [h0, zero_mul, zero_mul]
        have hpos : 0 < r s := lt_of_le_of_ne (hr.1 s) (Ne.symm h0)
        have hp : 0 < prefP r k s := by
          rw [← cmass_spre]; exact hpos.trans_le (le_cmass hr.1 s)
        obtain ⟨z, hz, e⟩ := fin_next_letter hn hL hr.1 k s hp
        refine mul_le_mul_of_nonneg_left ?_ (hr.1 s)
        have : condE r (spre k) (ind k (.inl a)) s = (finLetter A H).p z (.inl a) := by
          change condL r k s (.inl a) = _
          rw [condL_eq, e]
          simp [div_eq_inv_mul]
        rw [this]
        exact finLetter_vis_le hn ((satAll_finRows z).mpr hz) a
    _ = 1 / (8 * mBar A H) := by rw [← sum_mul, hr.2, one_mul]

/-! ### The replacement in `eq:game` -/

/-- `D₁` as a matching form. -/
lemma pairD1_eq (v w : FinAlph A H → ℝ) :
    pairD1 v w = mform (fun x : Addr A.n H × Table H => (.inl (false, true, x.1, x.2) : FinAlph A H))
      (fun x => .inl (true, false, x.1, x.2)) v w := by
  unfold pairD1 mform; rw [Fintype.sum_prod_type]

/-- `D₂` as a matching form. -/
lemma pairD2_eq (v w : FinAlph A H → ℝ) :
    pairD2 v w = mform (fun x : Addr A.n H × Table H => (.inl (false, false, x.1, x.2) : FinAlph A H))
      (fun x => .inl (true, true, x.1, x.2)) v w := by
  unfold pairD2 mform; rw [Fintype.sum_prod_type]

/-- A visible-letter map is injective. -/
lemma vis_inj (b k : Bool) :
    Function.Injective fun x : Addr A.n H × Table H => (.inl (b, k, x.1, x.2) : FinAlph A H) :=
  fun x y e => by simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at e; exact Prod.ext e.1 e.2

/-- The generic replacement for one matching. -/
lemma fin_replace_one (hn : 0 < A.n) (hl : 0 < lam) {μ : FStr A H lam → FStr A H lam → ℝ}
    (hμ : IsJoint μ) (hp : rowM μ ∈ finLegal A H lam) (hq : colM μ ∈ finLegal A H lam) {T : ℕ}
    (hT : Matrix.rank (tab μ) ≤ T) (b₁ k₁ b₂ k₂ : Bool) :
    |∑ s, ∑ t, μ s t *
      (mform (fun x : Addr A.n H × Table H => (.inl (b₁, k₁, x.1, x.2) : FinAlph A H))
        (fun x => .inl (b₂, k₂, x.1, x.2)) (emp s) (emp t) -
      mform (fun x : Addr A.n H × Table H => (.inl (b₁, k₁, x.1, x.2) : FinAlph A H))
        (fun x => .inl (b₂, k₂, x.1, x.2)) (Z0 (rowM μ) s) (Z0 (colM μ) t))| ≤
      2 * T * (1 / (8 * mBar A H)) / √lam := by
  have hm := mBar_pos (H := H) hn
  refine replace_bound hl hμ hT (vis_inj b₁ k₁) (vis_inj b₂ k₂) (Blk := fun l => ∃ a, l = .inl a)
    (fun x => ⟨_, rfl⟩) (fun x => ⟨_, rfl⟩) (by positivity) ?_ ?_
  · rintro k l ⟨a, rfl⟩; exact finPos_le hn hμ.rowM hp k a
  · rintro k l ⟨a, rfl⟩; exact finPos_le hn hμ.colM hq k a

/-- **Replacing the empirical distributions in `eq:game`.** For a joint law `μ` of strings with
legal marginals and rank at most `T`, replacing the empirical letter laws `Z, W` by `Z₀, W₀`
(computed from the row and the column marginal) changes `E_μ G_k` by at most
`D̄ · 2T/(8m̄√λ)`. -/
theorem fin_replace (hn : 0 < A.n) (hl : 0 < lam) {μ : FStr A H lam → FStr A H lam → ℝ}
    (hμ : IsJoint μ) (hp : rowM μ ∈ finLegal A H lam) (hq : colM μ ∈ finLegal A H lam) {T : ℕ}
    (hT : Matrix.rank (tab μ) ≤ T) :
    |∑ s, ∑ t, μ s t * (finG1 s t -
        finDbar A H * pairD1 (Z0 (rowM μ) s) (Z0 (colM μ) t))| ≤
      finDbar A H * (2 * T * (1 / (8 * mBar A H)) / √lam) ∧
    |∑ s, ∑ t, μ s t * (finG2 s t -
        finDbar A H * pairD2 (Z0 (rowM μ) s) (Z0 (colM μ) t))| ≤
      finDbar A H * (2 * T * (1 / (8 * mBar A H)) / √lam) := by
  have hD := (finDbar_pos (H := H) hn).le
  have key : ∀ (P : (FinAlph A H → ℝ) → (FinAlph A H → ℝ) → ℝ) (G : FStr A H lam → FStr A H lam → ℝ),
      (∀ s t, G s t = finDbar A H * P (emp s) (emp t)) →
      |∑ s, ∑ t, μ s t * (P (emp s) (emp t) - P (Z0 (rowM μ) s) (Z0 (colM μ) t))| ≤
        2 * T * (1 / (8 * mBar A H)) / √lam →
      |∑ s, ∑ t, μ s t * (G s t - finDbar A H * P (Z0 (rowM μ) s) (Z0 (colM μ) t))| ≤
        finDbar A H * (2 * T * (1 / (8 * mBar A H)) / √lam) := by
    intro P G hG h
    have e : ∑ s, ∑ t, μ s t * (G s t - finDbar A H * P (Z0 (rowM μ) s) (Z0 (colM μ) t)) =
        finDbar A H * ∑ s, ∑ t, μ s t * (P (emp s) (emp t) - P (Z0 (rowM μ) s) (Z0 (colM μ) t)) := by
      rw [mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun t _ => by rw [hG]; ring
    rw [e, abs_mul, abs_of_nonneg hD]
    exact mul_le_mul_of_nonneg_left h hD
  refine ⟨key pairD1 finG1 (fun s t => rfl) ?_, key pairD2 finG2 (fun s t => rfl) ?_⟩
  · simp only [pairD1_eq]; exact fin_replace_one hn hl hμ hp hq hT false true true false
  · simp only [pairD2_eq]; exact fin_replace_one hn hl hμ hp hq hT false false true true

/-! ### Deviations by independent powers -/

/-- **A row deviation by a power in `eq:game`**: `E_{w^{⊗λ} ⊗ q} G₁ = D̄ E_q (wᵀ D₁ W₀)`. -/
theorem fin_dev_row (hl : 0 < lam) {w : FinAlph A H → ℝ} (hw : ∑ l, w l = 1)
    {q : FStr A H lam → ℝ} (hq : ∀ t, 0 ≤ q t) :
    ∑ s : FStr A H lam, ∑ t, powLaw w s * q t * finG1 s t =
      finDbar A H * ∑ t, q t * pairD1 w (Z0 q t) := by
  unfold finG1
  simp_rw [pairD1_eq]
  rw [← dev_left hl _ _ hw hq, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun t _ => by ring

/-- **A column deviation by a power in `eq:game`**: `E_{p ⊗ w^{⊗λ}} G₂ = D̄ E_p (Z₀ᵀ D₂ w)`. -/
theorem fin_dev_col (hl : 0 < lam) {w : FinAlph A H → ℝ} (hw : ∑ l, w l = 1)
    {p : FStr A H lam → ℝ} (hp : ∀ s, 0 ≤ p s) :
    ∑ s, ∑ t : FStr A H lam, p s * powLaw w t * finG2 s t =
      finDbar A H * ∑ s, p s * pairD2 (Z0 p s) w := by
  unfold finG2
  simp_rw [pairD2_eq]
  rw [← dev_right hl _ _ hw hp, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun t _ => by ring

end Lemmata.SparseEquilibria.Exchange
