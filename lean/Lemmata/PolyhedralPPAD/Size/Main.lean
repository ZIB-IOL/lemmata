module

public import Lemmata.PolyhedralPPAD.Size.Poly
public import Lemmata.PolyhedralPPAD.Size.Tables
public import Lemmata.PolyhedralPPAD.Size.KBound
public import Lemmata.PolyhedralPPAD.Assembly.MainR

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Polynomial size of the two constructions and inverse-polynomial `ζ`

All bounds are of the form
`f(E) ≤ C · sz(E)^d` with `C`, `d` independent of `E` (`PolyB`, `PolyN`).

* `m`: `m(E) ≤ 2^18 (15 sz)^16` (`mE_le`).
* `|LkV|`, `|LkE|`, `|X|`, the row system `|O|`, `|V|`, the replication `K`, the port units, the
  ports `N = |O'|`: polynomial (`poly_LkV` … `poly_ports`).
* **`poly_nE`, `poly_nF`**: the numbers of coordinates of `instE E` (class (1)) and of
  `instF E` (class (2)) are polynomial in `sz E`.
* **`poly_Dz`** and **`zetaE_inv_poly`**: `ζ(E) = c₀/Dz(E) ≥ c₀ / (C · sz(E)^d)`; `ζ` is
  inverse polynomial.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Size

open Lookup Coding LG Logical Compiler Asm
open _root_.Lemmata.PolyhedralPPAD.Field

/-- A natural-valued function bounded by a polynomial in `sz`. -/
def PolyN (f : EndOfLine → ℕ) : Prop := PolyB fun E => (f E : ℝ)

namespace PolyN

lemma const (c : ℕ) : PolyN fun _ => c := PolyB.const _

lemma sz : PolyN Size.sz := PolyB.sz

lemma mono {f g : EndOfLine → ℕ} (hg : PolyN g) (h : ∀ E, f E ≤ g E) : PolyN f :=
  PolyB.mono hg fun E => by exact_mod_cast h E

lemma add {f g : EndOfLine → ℕ} (hf : PolyN f) (hg : PolyN g) : PolyN fun E => f E + g E := by
  have := PolyB.add hf hg
  exact PolyB.mono this fun E => by push_cast; exact le_rfl

lemma mul {f g : EndOfLine → ℕ} (hf : PolyN f) (hg : PolyN g) : PolyN fun E => f E * g E := by
  have := PolyB.mul hf hg (fun E => Nat.cast_nonneg _) (fun E => Nat.cast_nonneg _)
  exact PolyB.mono this fun E => by push_cast; exact le_rfl

lemma pow {f : EndOfLine → ℕ} (hf : PolyN f) (k : ℕ) : PolyN fun E => f E ^ k := by
  have := PolyB.pow hf (fun E => Nat.cast_nonneg _) k
  exact PolyB.mono this fun E => by push_cast; exact le_rfl

end PolyN

/-- Closes goals `PolyN (fun E => …)` built from `+`, `*`, constants and hypotheses. -/
macro "polyN" : tactic => `(tactic| repeat (first
  | with_reducible assumption | with_reducible exact PolyN.const _
  | with_reducible exact PolyN.sz
  | with_reducible refine PolyN.add ?_ ?_ | with_reducible refine PolyN.mul ?_ ?_))

/-! ### The field program has a uniform number of free slots -/

lemma prog3_nF {m nIn nSc : ℕ} (N : ℕ) (e : Fin 3 → Calc nIn nSc) :
    (prog3 (m := m) N e).nF = (compile3 (m := m) N e).1.length := rfl

lemma prog3_nF_uniform {m m' nIn nSc : ℕ} (N : ℕ) (e : Fin 3 → Calc nIn nSc) :
    (prog3 (m := m) N e).nF = (prog3 (m := m') N e).nF := by
  rw [prog3_nF, prog3_nF]
  have := congrArg List.length (compile3_shape (nIn := nIn) N e (m := m) (m' := m')).1
  rw [List.length_map, List.length_map] at this
  exact this

lemma progA_nF {m : ℕ} : (progA m).nF = (progA 1).nF :=
  prog3_nF_uniform (m := m) (m' := 1) logN (fieldOut (sgOf 6) (tauOf 6) (hOf 6))

/-- The absolute number of free slots. -/
noncomputable def nA : ℕ := (progA 1).nF

/-! ### Encoding and lookup sizes -/

theorem mE_le (E : EndOfLine) : (encE E).m ≤ 2 ^ 18 * (15 * Size.sz E) ^ 16 :=
  (m_le (graph E)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_bits_le E) _))

lemma poly_m : PolyN fun E => (encE E).m := by
  refine PolyN.mono (g := fun E => 2 ^ 18 * (15 * Size.sz E) ^ 16) ?_ mE_le
  refine PolyN.mul (PolyN.const _) (PolyN.pow ?_ _)
  polyN

lemma poly_L : PolyN fun E => (graph E).L := PolyN.mono (g := fun E => 10 * Size.sz E)
  (by polyN) graph_L_le

lemma poly_LkV : PolyN fun E => Fintype.card (encE E).LkV := by
  have hm := poly_m; have hL := poly_L
  refine PolyN.mono (g := fun E => 64 * (graph E).L * (1 + (encE E).m * (encE E).m +
    (encE E).m * (encE E).m + 8 * (graph E).L) + 6 * (encE E).m + 5) (by polyN) fun E => ?_
  exact card_LkV_le (encE E) (preds_len_le E)

lemma poly_LkE : PolyN fun E => Fintype.card (encE E).LkE := by
  have hm := poly_m; have hL := poly_L
  refine PolyN.mono (g := fun E => 64 * (graph E).L * ((encE E).m + (encE E).m * (encE E).m *
    (encE E).m + (encE E).m * (encE E).m * (encE E).m + 14 * (graph E).L) + 6 * (encE E).m + 6)
    (by polyN) fun E => ?_
  exact card_LkE_le (encE E) (preds_len_le E)

/-! ### The primary variables and the row system -/

lemma card_XV {Γ : LocalGraph} (𝔈 : Enc Γ) (nF : ℕ) :
    Fintype.card (XV 𝔈 nF) = (𝔈.m + 𝔈.m + 1) + nF * 𝔈.m + Fintype.card 𝔈.LkV +
      Fintype.card 𝔈.LkV + 1 := by
  simp only [XV, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit]
  ring

lemma poly_XV : PolyN fun E => Fintype.card (XV (encE E) (progA (encE E).m).nF) := by
  have hm := poly_m; have hV := poly_LkV
  refine PolyN.mono (g := fun E => ((encE E).m + (encE E).m + 1) + nA * (encE E).m +
    Fintype.card (encE E).LkV + Fintype.card (encE E).LkV + 1) (by polyN) fun E => ?_
  rw [card_XV, progA_nF]; rfl

lemma card_eqsT_E {Γ : LocalGraph} (𝔈 : Enc Γ) (nF : ℕ) :
    Fintype.card (eqsT 𝔈 nF).E = Fintype.card 𝔈.LkE + Fintype.card 𝔈.LkE + 1 := by
  show Fintype.card ((𝔈.LkE ⊕ 𝔈.LkE) ⊕ Unit) = _
  simp [Fintype.card_sum]

/-- The total length of the equations of the assembled system. -/
lemma sumLen_le {Γ : LocalGraph} (𝔈 : Enc Γ) (nF : ℕ) :
    ∑ e, (eqsT 𝔈 nF).toSys.len e ≤
      (Fintype.card 𝔈.LkE + Fintype.card 𝔈.LkE + 1) * Fintype.card (XV 𝔈 nF) := by
  have := EqFam.sum_len_le (eqsT 𝔈 nF)
  rwa [card_eqsT_E] at this

lemma poly_sumLen : PolyN fun E =>
    ∑ e, (eqsT (encE E) (progA (encE E).m).nF).toSys.len e := by
  have hE := poly_LkE; have hX := poly_XV
  refine PolyN.mono (g := fun E => (Fintype.card (encE E).LkE + Fintype.card (encE E).LkE + 1) *
    Fintype.card (XV (encE E) (progA (encE E).m).nF)) (by polyN) fun E => sumLen_le _ _

lemma poly_SysV : PolyN fun E => Fintype.card (Sys (encE E) (progA (encE E).m)).V := by
  have hX := poly_XV; have hs := poly_sumLen
  refine PolyN.mono (g := fun E => Fintype.card (XV (encE E) (progA (encE E).m).nF) +
    2 * ∑ e, (eqsT (encE E) (progA (encE E).m).nF).toSys.len e) (by polyN) fun E => ?_
  exact (EqSys.card_V _).le

lemma poly_SysO : PolyN fun E => Fintype.card (Sys (encE E) (progA (encE E).m)).O := by
  have hE := poly_LkE; have hs := poly_sumLen
  refine PolyN.mono (g := fun E => 3 * (2 * ∑ e, (eqsT (encE E) (progA (encE E).m).nF).toSys.len e
    + (Fintype.card (encE E).LkE + Fintype.card (encE E).LkE + 1))) (by polyN) fun E => ?_
  refine (EqSys.card_O_le _).trans (Nat.mul_le_mul_left _ (le_of_eq ?_))
  rw [EqSys.card_R, sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul, mul_one]
  rw [show Fintype.card (eqsT (encE E) (progA (encE E).m).nF).toSys.E =
    Fintype.card (eqsT (encE E) (progA (encE E).m).nF).E from rfl, card_eqsT_E]

/-! ### The replication factor and the ports -/

/-- **`K(E)` is polynomial.** -/
theorem poly_K : PolyN fun E => Kc (encE E) (progA (encE E).m) (recip E) := by
  have hO := poly_SysO; have hV := poly_SysV; have hm := poly_m
  refine PolyN.mono (g := fun E => (Fintype.card (Sys (encE E) (progA (encE E).m)).O +
    Fintype.card (Sys (encE E) (progA (encE E).m)).V + 1) * (dA * (encE E).m)) (by polyN)
    fun E => KE_le E

lemma poly_units : PolyB fun E => (Ports.units (QE E).k : ℝ) := by
  have hK := poly_K; have hm := poly_m
  have hKm : PolyN fun E => Kc (encE E) (progA (encE E).m) (recip E) * (encE E).m := by polyN
  refine PolyB.mono (PolyB.smul hKm B0 B0_nonneg fun E => Nat.cast_nonneg _) fun E => ?_
  have h := units_le (encE E) (progA (encE E).m) (recip E)
  rw [bnd_eq (encE E).m_pos] at h
  show (Ports.units (kQ (encE E) (progA (encE E).m) (recip E)) : ℝ) ≤ _
  push_cast; linarith

lemma card_O' (S : RowSys) (k : S.V → S.V → ℤ) :
    Fintype.card (Ports.O' S k) = Fintype.card S.O + 2 * Fintype.card S.V + 4 * Ports.units k := by
  simp only [Ports.O', Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Ports.card_unit]
  ring

/-- **The number of ports `N = |O'|` is polynomial.** -/
theorem poly_ports : PolyB fun E => (Fintype.card (Ports.O' (QE E).S (QE E).k) : ℝ) := by
  have hO := poly_SysO; have hV := poly_SysV
  have h1 : PolyN fun E => Fintype.card (Sys (encE E) (progA (encE E).m)).O +
      2 * Fintype.card (Sys (encE E) (progA (encE E).m)).V := by polyN
  refine PolyB.mono (PolyB.add h1 (PolyB.smul poly_units 4 (by norm_num)
    fun E => Nat.cast_nonneg _)) fun E => ?_
  rw [card_O']; push_cast; exact le_rfl

/-! ### The sizes of the two instances -/

lemma poly_Km : PolyB fun E => C3 * ((Kc (encE E) (progA (encE E).m) (recip E) : ℝ) *
    (encE E).m) := by
  have hK := poly_K; have hm := poly_m
  have hKm : PolyN fun E => Kc (encE E) (progA (encE E).m) (recip E) * (encE E).m := by polyN
  refine PolyB.mono (PolyB.smul hKm C3 C3_pos.le fun E => Nat.cast_nonneg _) fun E => ?_
  push_cast; exact le_rfl

/-- **Class (1): the matching instance has polynomially many coordinates.** -/
theorem poly_nE : PolyN fun E => (instE E).H.ne :=
  PolyB.mono poly_Km fun E => instE_card E

/-- **Class (2): the full-dimensional instance has polynomially many coordinates.** -/
theorem poly_nF : PolyN fun E => (instF E).n :=
  PolyB.mono poly_Km fun E => instF_card E

/-! ### `ζ` is inverse polynomial -/

/-- **The denominator `Dz(E)` of `ζ(E)` is polynomial.** -/
theorem poly_Dz : PolyN Dz := by
  have hm := poly_m; have hL := poly_L; have hX := poly_XV
  have hD : ∀ E, (Dz E : ℝ) ≤ ((encE E).m + 1) * (64 * (graph E).L * (encE E).m) *
      (2 * (Fintype.card (XV (encE E) (progA (encE E).m).nF) + 1) *
        (1 + 36 * Fintype.card (Ports.O' (QE E).S (QE E).k))) := by
    intro E
    have hk : (encE E).κ ≤ (encE E).m := kap_le_m _
    have hDl : (encE E).Dlk ≤ 64 * (graph E).L * (encE E).m := by
      unfold Enc.Dlk; rw [card_branch]; exact Nat.mul_le_mul_left _ (card_F_le_m _)
    have : Dz E ≤ ((encE E).m + 1) * (64 * (graph E).L * (encE E).m) * zFn E :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hDl)
    have := (Nat.cast_le (α := ℝ)).2 this
    unfold zFn at this; push_cast at this ⊢; exact this
  have h1 : PolyN fun E => ((encE E).m + 1) * (64 * (graph E).L * (encE E).m) *
      (2 * (Fintype.card (XV (encE E) (progA (encE E).m).nF) + 1)) := by polyN
  have h2 : PolyB fun E => 1 + 36 * (Fintype.card (Ports.O' (QE E).S (QE E).k) : ℝ) :=
    PolyB.add (PolyB.const 1) (PolyB.smul poly_ports 36 (by norm_num) fun E => Nat.cast_nonneg _)
  refine PolyB.mono (PolyB.mul h1 h2 (fun E => Nat.cast_nonneg _) (fun E => by positivity))
    fun E => ?_
  refine (hD E).trans (le_of_eq ?_)
  push_cast; ring

/-- **`ζ` is inverse polynomial**: there are `C > 0` and `d` (independent of `E`) with
`c₀ / (C · sz(E)^d) ≤ ζ(E)`. -/
theorem zetaE_inv_poly : ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ E : EndOfLine,
    (c0 : ℝ) / (C * (Size.sz E : ℝ) ^ d) ≤ zetaE E := by
  obtain ⟨C, hC, d, hd⟩ := poly_Dz
  refine ⟨C + 1, by positivity, d, fun E => ?_⟩
  have hD : (0 : ℝ) < Dz E := by exact_mod_cast Dz_pos E
  have hs : (1 : ℝ) ≤ (Size.sz E : ℝ) ^ d := one_le_pow₀ (one_le_sz_real E)
  have hle : (Dz E : ℝ) ≤ (C + 1) * (Size.sz E : ℝ) ^ d := by
    have := hd E; nlinarith
  have h0 : (0 : ℝ) ≤ c0 := by exact_mod_cast c0_pos.le
  rw [zetaE_eq]; push_cast
  exact div_le_div_of_nonneg_left h0 hD hle

end Lemmata.PolyhedralPPAD.Size
