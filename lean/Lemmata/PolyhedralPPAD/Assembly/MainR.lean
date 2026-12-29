module

public import Lemmata.PolyhedralPPAD.Assembly.SoundR
public import Lemmata.PolyhedralPPAD.Assembly.Main

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The End-of-Line reduction, full-dimensional variant (class (2) of `thm:core`)

Manuscript: `thm:core`, part 2 (hardness for `{x ∈ [0,1]^n : |∑_{i∈S} x_i − 1| ≤ ζ}` with
`|S| ≤ 3`, every coordinate in at most three sets, a supplied strict point with slack `ζ/4`).

For an `EndOfLine` instance `E`:

* `Dz E = (κ + 1)·|B|·|F|·F`, a natural number, with `F = 2(|X| + 1)(1 + 36N)`;
* `zetaE E = c₀ / Dz E`: an explicit rational. `c₀ = min(qEps, σ/200)` is one absolute
  positive rational, chosen before any instance (`qEps < ε₀/(20(B0 + 1))`). Both conditions
  of `quad_soundR` hold (`zeta_h1`, `zeta_h2`), and `ζ · Dz = c₀` (`zetaE_mul_Dz`);
* `instF E = (QE E).full (zetaE E)`: the class (2) instance;
* `decF E x`: the label decoded from the output variables of the first lookup.

`eol_reduction_full`: `∃ ρ > 0, ∀ E, ∀ x ∈ P, gap_P(x; M) ≤ ρ → E.IsSolution (decF E x)`,
with `ρ = rhoF = ε₀/(4C₃)` fixed before `E`.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Asm

open Lookup Coding LG Compiler
open _root_.Lemmata.PolyhedralPPAD.Field

variable (E : EndOfLine)

/-- The factor `F` with `dEq = F · ζ`. -/
noncomputable def zF : ℝ :=
  2 * (Fintype.card (XV (encE E) (progA (encE E).m).nF) + 1) *
    (1 + 36 * Fintype.card (Ports.O' (QE E).S (QE E).k))

lemma zF_pos : 0 < zF E := by unfold zF; positivity

lemma dEq_eq (ζ : ℚ) : dEq (encE E) (recip E) ζ = zF E * ζ := by
  unfold dEq QuadInput.dW zF QE; ring

lemma Dlk_pos : (0 : ℝ) < (encE E).Dlk := by
  unfold Enc.Dlk
  have : 0 < Fintype.card (Branch (graph E)) := Fintype.card_pos
  have : 0 < Fintype.card (encE E).F := Fintype.card_pos
  positivity

/-- The factor `F` as a natural number. -/
noncomputable def zFn : ℕ :=
  2 * (Fintype.card (XV (encE E) (progA (encE E).m).nF) + 1) *
    (1 + 36 * Fintype.card (Ports.O' (QE E).S (QE E).k))

lemma zFn_cast : (zFn E : ℝ) = zF E := by unfold zFn zF; push_cast; ring

lemma zFn_pos : 0 < zFn E := by unfold zFn; positivity

/-! ### The absolute constant of the relaxation

`eps0` and `B0` are absolute reals (`eps0` comes from the existential `lem_logical_at 6`).
`qEps` is one absolute positive rational below `eps0 / (20 (B0 + 1))`. It is chosen once,
before any instance, so it is an existential *constant* and not part of the computation. -/

lemma qEps_exists : ∃ q : ℚ, (0 : ℝ) < q ∧ (q : ℝ) < eps0 / (20 * (B0 + 1)) := by
  have := eps0_pos; have := B0_nonneg
  exact exists_rat_btwn (by positivity)

/-- An absolute rational in `(0, eps0 / (20 (B0 + 1)))`. -/
noncomputable def qEps : ℚ := Classical.choose qEps_exists

lemma qEps_spec : (0 : ℝ) < qEps ∧ (qEps : ℝ) < eps0 / (20 * (B0 + 1)) :=
  Classical.choose_spec qEps_exists

/-- **The absolute numerator** `c₀ = min(qEps, σ/200)`, with `σ = sgOf 6 = 10⁻⁶/7`. -/
noncomputable def c0 : ℚ := min qEps (sgOf 6 / 200)

lemma c0_pos : 0 < c0 := by
  have h1 : (0 : ℚ) < qEps := by exact_mod_cast qEps_spec.1
  have h2 : (0 : ℚ) < sgOf 6 := by simp only [sgOf]; norm_num
  exact lt_min h1 (by positivity)

lemma c0_le_sg : (200 : ℝ) * c0 ≤ ((sgOf 6 : ℚ) : ℝ) := by
  have : c0 ≤ sgOf 6 / 200 := min_le_right _ _
  have : (c0 : ℝ) ≤ ((sgOf 6 / 200 : ℚ) : ℝ) := by exact_mod_cast this
  push_cast at this; linarith

lemma c0_le_eps : 20 * (B0 + 1) * (c0 : ℝ) ≤ eps0 := by
  have h1 : (c0 : ℝ) ≤ qEps := by exact_mod_cast (min_le_left _ _ : c0 ≤ qEps)
  have h2 := qEps_spec.2
  have := B0_nonneg
  rw [lt_div_iff₀ (by positivity)] at h2
  nlinarith

lemma c0_le_one : c0 ≤ 1 := by
  refine (min_le_right _ _).trans ?_
  simp only [sgOf]; norm_num

/-- **The denominator of the relaxation**, a natural number:
`Dz E = (κ + 1) · |B| · |F| · F` with `F = 2(|X| + 1)(1 + 36 N)`. -/
noncomputable def Dz : ℕ := ((encE E).κ + 1) * (encE E).Dlk * zFn E

lemma Dlk_pos_nat : 0 < (encE E).Dlk := by exact_mod_cast Dlk_pos E

lemma Dz_pos : 0 < Dz E := by
  have := Dlk_pos_nat E; have := zFn_pos E; unfold Dz; positivity

lemma zFn_le_Dz : zFn E ≤ Dz E := by
  have := Dlk_pos_nat E
  unfold Dz
  exact Nat.le_mul_of_pos_left _ (by positivity)

/-- **The relaxation** `ζ(E) = c₀ / Dz(E)`: an explicit rational. -/
noncomputable def zetaE : ℚ := c0 / Dz E

lemma zetaE_eq : zetaE E = c0 / (Dz E : ℚ) := rfl

lemma zetaE_ok : 0 < zetaE E ∧ zetaE E ≤ 1 := by
  have h0 := c0_pos
  have hD : (1 : ℚ) ≤ Dz E := by exact_mod_cast Dz_pos E
  refine ⟨div_pos h0 (by linarith), ?_⟩
  rw [zetaE_eq, div_le_one (by linarith)]
  exact c0_le_one.trans hD

/-- `ζ(E) · Dz(E) = c₀`: the scale of `ζ` is exactly the inverse of the natural number
`Dz(E)`, so `ζ` is inverse polynomial as soon as `Dz` is polynomial. -/
theorem zetaE_mul_Dz : zetaE E * Dz E = c0 := by
  have : (Dz E : ℚ) ≠ 0 := by exact_mod_cast (Dz_pos E).ne'
  rw [zetaE_eq]; field_simp

/-- **The class (2) instance** of `E`. -/
noncomputable def instF : FullInstance := (QE E).full (zetaE E) (zetaE_ok E)

/-- **The decoder.** -/
noncomputable def decF (x : Fin (instF E).n → ℝ) : Fin E.n → Bool :=
  match Field.dec ((encE E).toCode (recip E))
      (Ov ((QE E).decodeZ (hζ := zetaE_ok E) x ∘ Sum.inl) false) with
  | some v => decode E v.1
  | none => fun _ => false

lemma zeta_zF : zF E * (zetaE E : ℝ) ≤ c0 := by
  have hD : (0 : ℝ) < Dz E := by exact_mod_cast Dz_pos E
  have hle : (zFn E : ℝ) ≤ Dz E := by exact_mod_cast zFn_le_Dz E
  have h0 : (0 : ℝ) ≤ c0 := by exact_mod_cast c0_pos.le
  rw [← zFn_cast, zetaE_eq]; push_cast
  rw [mul_div_assoc', div_le_iff₀ hD]
  nlinarith

lemma zeta_h1 : 20 * B0 * dEq (encE E) (recip E) (zetaE E) ≤ eps0 := by
  rw [dEq_eq]
  have h := zeta_zF E
  have hB := B0_nonneg
  have hz : 0 ≤ zF E * (zetaE E : ℝ) := by
    have := zF_pos E; have : (0 : ℝ) < zetaE E := by exact_mod_cast (zetaE_ok E).1
    positivity
  have := c0_le_eps
  nlinarith

lemma zeta_h2 : (200 * (encE E).κ + 200) * ((encE E).Dlk * dEq (encE E) (recip E) (zetaE E)) ≤
    ((sgOf 6 : ℚ) : ℝ) := by
  rw [dEq_eq]
  have key : (200 * ((encE E).κ : ℝ) + 200) * ((encE E).Dlk * (zF E * (zetaE E : ℝ))) =
      200 * c0 := by
    have hD : (Dz E : ℝ) ≠ 0 := by exact_mod_cast (Dz_pos E).ne'
    have hDz : (Dz E : ℝ) = ((encE E).κ + 1) * (encE E).Dlk * zF E := by
      rw [← zFn_cast]; unfold Dz; push_cast; ring
    rw [zetaE_eq]; push_cast
    calc (200 * ((encE E).κ : ℝ) + 200) * ((encE E).Dlk * (zF E * ((c0 : ℝ) / Dz E)))
        = 200 * (Dz E : ℝ) * ((c0 : ℝ) / Dz E) := by rw [hDz]; ring
      _ = 200 * c0 := by field_simp
  rw [key]; exact c0_le_sg

/-- **End-of-Line reduces to the normalized gap on the full-dimensional polytopes**
(`thm:core`, part 2, soundness and decoding). There is one absolute `ρ > 0` such that, for
every End-of-Line instance `E`, every point of the polytope of `instF E` with normalized gap
at most `ρ` decodes to a solution of `E`. -/
theorem eol_reduction_full : ∃ ρ : ℝ, 0 < ρ ∧ ∀ (E : EndOfLine) (x : Fin (instF E).n → ℝ),
    x ∈ (instF E).polytope → GapLE (instF E).polytope (instF E).M x ρ →
    E.IsSolution (decF E x) := by
  refine ⟨rhoF, rhoF_pos, fun E x hx hgap => ?_⟩
  obtain ⟨v, hv, hend⟩ := quad_soundR (encE E) (recip E) (ζ := zetaE E) (hζ := zetaE_ok E)
    (x := x) hx hgap (zeta_h1 E) (zeta_h2 E)
  unfold decF
  split
  · rename_i w hw
    have : w = v := Option.some.inj (hw.symm.trans hv)
    subst this
    exact lem_graph E w hend
  · rename_i hw
    exact absurd (hw.symm.trans hv) (by simp)

/-- The size: `n ≤ C3 · K · m`. -/
theorem instF_card :
    ((instF E).n : ℝ) ≤ C3 * (Kc (encE E) (progA (encE E).m) (recip E) * (encE E).m) :=
  full_card_le (encE E) (recip E) (zetaE E) (zetaE_ok E)

/-- The class (2) structure: sets of size at most three, every coordinate in at most three
sets, and the supplied strict point with slack `ζ/4`. -/
theorem instF_class2 :
    (∀ S ∈ (instF E).sets, S.card ≤ 3) ∧
      (∀ i, ((instF E).sets.filter fun S => i ∈ S).length ≤ 3) ∧ 0 < (instF E).ζ ∧
      (∀ i, (instF E).ζ / 4 ≤ (instF E).x0 i ∧ (instF E).x0 i ≤ 1 - (instF E).ζ / 4) ∧
      ∀ S ∈ (instF E).sets, |∑ i ∈ S, (instF E).x0 i - 1| ≤ (instF E).ζ - (instF E).ζ / 4 :=
  ⟨(instF E).card_le, (instF E).occ_le, (instF E).ζ_pos, (instF E).strict_box,
    (instF E).strict_rows⟩

end Lemmata.PolyhedralPPAD.Asm
