module

public import Lemmata.PolyhedralPPAD.Size.Main
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The encoded size of the two instances

Besides the number of coordinates (`poly_nE`,
`poly_nF`), an instance consists of:

* class (1): the hypergraph (`nv` vertices, `ne` edges of three vertices each), a partial
  matching on the edges, and a Boolean perfect matching. `nv_le`: `2·nv ≤ 3·ne` (double
  counting with degrees `≥ 2`). **`poly_nvE`**.
* class (2): the list of sets (each of size `≤ 3`), the matching, the rational `ζ` and the
  rational strict point `x0`. `card_VH`: `|VH| = 3|R| + 18|Occ|`; **`poly_setsF`**: the number
  of sets is polynomial. **`zetaE_den_le`**: `den ζ ≤ den c₀ · Dz` and `|num ζ| ≤ den ζ`;
  **`x0_den_dvd`**: `den x0_i ∣ 4·den ζ` and `|num x0_i| ≤ den x0_i`. Hence every rational of
  the instance has polynomially bounded numerator and denominator, i.e. `O(log sz)` bits.
-/

open Finset

namespace Lemmata.PolyhedralPPAD

/-- **Vertices of a class (1) instance**: `2·nv ≤ 3·ne`. -/
theorem MatchingInstance.nv_le (A : MatchingInstance) : 2 * A.H.nv ≤ 3 * A.H.ne := by
  classical
  have hedge : ∀ e, (A.H.edge e).card ≤ 3 := by
    intro e
    rw [card_eq_sum_card_fiberwise (f := A.H.part) (t := univ) (fun _ _ => mem_univ _)]
    have : ∑ c : Fin 3, ((A.H.edge e).filter fun v => A.H.part v = c).card = 3 := by
      rw [sum_congr rfl fun c _ => A.tripartite e c]; simp
    omega
  have h := card_nsmul_le_card_nsmul (s := (univ : Finset (Fin A.H.nv)))
    (t := (univ : Finset (Fin A.H.ne))) (r := fun v e => v ∈ A.H.edge e) (m := 2) (n := 3)
    (fun v _ => by
      have := A.degrees.1 v
      show 2 ≤ (univ.filter fun e => v ∈ A.H.edge e).card
      have : 2 ≤ A.H.deg v := by omega
      exact this)
    (fun e _ => by
      show (univ.filter fun v => v ∈ A.H.edge e).card ≤ 3
      rw [filter_mem_eq_inter, univ_inter]; exact hedge e)
  simpa [card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] using h

namespace Compiler.OccSystem

variable {V R : Type} [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq R] (S : OccSystem V R)

lemma card_VH : Fintype.card S.VH = 3 * Fintype.card R + 18 * Fintype.card S.Occ := by
  simp only [VH, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card]
  ring

end Compiler.OccSystem

namespace Compiler.HG

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (H : HG V E)

lemma sets_length : H.sets.length = Fintype.card V := by
  unfold sets; rw [List.length_map, List.length_finRange]; rfl

end Compiler.HG

namespace Compiler.QuadInput

variable (I : QuadInput) (ζ : ℚ) (hζ : 0 < ζ ∧ ζ ≤ 1)

lemma full_sets_length : (I.full ζ hζ).sets.length =
    3 * Fintype.card (Ports.R' I.S I.k) + 18 * Fintype.card I.TP.Occ := by
  show I.HP.sets.length = _
  rw [HG.sets_length]
  exact OccSystem.card_VH _

lemma full_occ : 19 * Fintype.card I.TP.Occ = (I.full ζ hζ).n := by
  rw [full_n]; exact (OccSystem.card_edges _).symm

/-- The strict point: rationals in `[0, 1]` with denominators dividing `4 · den ζ`. -/
theorem full_x0_den (e : Fin (I.full ζ hζ).n) :
    ((I.full ζ hζ).x0 e).den ∣ 4 * ζ.den ∧ 0 ≤ (I.full ζ hζ).x0 e ∧ (I.full ζ hζ).x0 e ≤ 1 := by
  have hx : ∀ b : ℚ, (b = 0 ∨ b = 1) → Logical.QD (4 * ζ.den) ((1 - ζ / 2) * b + ζ / 4) := by
    rintro b (rfl | rfl)
    · refine ⟨ζ.num, ?_⟩
      push_cast
      rw [show ((1 - ζ / 2) * 0 + ζ / 4) * (4 * (ζ.den : ℚ)) = ζ * ζ.den by ring,
        Rat.mul_den_eq_num]
    · refine ⟨4 * ζ.den - ζ.num, ?_⟩
      push_cast
      rw [show ((1 - ζ / 2) * 1 + ζ / 4) * (4 * (ζ.den : ℚ)) =
        4 * ζ.den - ζ * ζ.den by ring, Rat.mul_den_eq_num]
  have h01 : I.xInt e = 0 ∨ I.xInt e = 1 := by
    unfold xInt; split_ifs <;> simp
  have hb4 := (I.full ζ hζ).strict_box e
  have hz : (I.full ζ hζ).ζ = ζ := rfl
  rw [hz] at hb4
  refine ⟨?_, by linarith [hb4.1, hζ.1], by linarith [hb4.2, hζ.1]⟩
  show ((1 - ζ / 2) * I.xInt e + ζ / 4).den ∣ _
  exact (hx _ h01).den_dvd (by have := ζ.den_pos; omega)

end Compiler.QuadInput

namespace Size

open Lookup Coding LG Logical Compiler Asm

lemma QE_S (E : EndOfLine) : (QE E).S = Sys (encE E) (progA (encE E).m) := rfl

/-- **Class (1): the number of vertices is polynomial.** -/
theorem poly_nvE : PolyN fun E => (instE E).H.nv := by
  have h := poly_nE
  have h3 : PolyN fun E => 3 * (instE E).H.ne := by polyN
  exact PolyN.mono h3 fun E => by have := (instE E).nv_le; omega

lemma setsF_length (E : EndOfLine) :
    (instF E).sets.length = 3 * Fintype.card (Ports.R' (QE E).S (QE E).k) +
      18 * Fintype.card (QE E).TP.Occ :=
  QuadInput.full_sets_length (QE E) (zetaE E) (zetaE_ok E)

lemma card_R' (S : RowSys) (k : S.V → S.V → ℤ) :
    Fintype.card (Ports.R' S k) = Fintype.card S.R + Fintype.card S.V + 2 * Ports.units k := by
  simp only [Ports.R', Fintype.card_sum, Ports.card_unit]; ring

lemma poly_SysR : PolyN fun E => Fintype.card (Sys (encE E) (progA (encE E).m)).R := by
  have hE := poly_LkE; have hs := poly_sumLen
  refine PolyN.mono (g := fun E => 2 * ∑ e, (eqsT (encE E) (progA (encE E).m).nF).toSys.len e
    + (Fintype.card (encE E).LkE + Fintype.card (encE E).LkE + 1)) (by polyN) fun E => ?_
  refine le_of_eq ?_
  rw [EqSys.card_R, sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul, mul_one]
  rw [show Fintype.card (eqsT (encE E) (progA (encE E).m).nF).toSys.E =
    Fintype.card (eqsT (encE E) (progA (encE E).m).nF).E from rfl, card_eqsT_E]

/-- **Class (2): the number of sets is polynomial.** -/
theorem poly_setsF : PolyB fun E => ((instF E).sets.length : ℝ) := by
  have hR : PolyN fun E => Fintype.card (QE E).S.R := poly_SysR
  have hV : PolyN fun E => Fintype.card (QE E).S.V := poly_SysV
  have h1 : PolyN fun E => 3 * (Fintype.card (QE E).S.R + Fintype.card (QE E).S.V) := by polyN
  refine PolyB.mono (PolyB.add (PolyB.add h1 (PolyB.smul poly_units 6 (by norm_num)
    fun E => Nat.cast_nonneg _)) poly_nF) fun E => ?_
  have hn : (instF E).n = 19 * Fintype.card (QE E).TP.Occ :=
    (QuadInput.full_occ (QE E) (zetaE E) (zetaE_ok E)).symm
  rw [setsF_length, card_R']
  have : (18 * Fintype.card (QE E).TP.Occ : ℝ) ≤ (instF E).n := by
    rw [hn]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card (QE E).TP.Occ) : (0:ℝ) ≤ _)]
  beta_reduce
  push_cast
  linarith

/-! ### The rationals of the class (2) instance -/

/-- **The denominator of `ζ`** is at most `den c₀ · Dz(E)`, and `|num ζ| ≤ den ζ`. -/
theorem zetaE_den_le (E : EndOfLine) :
    (zetaE E).den ≤ c0.den * Dz E ∧ (zetaE E).num.natAbs ≤ (zetaE E).den := by
  have hD := Dz_pos E
  have hQD : QD (c0.den * Dz E) (zetaE E) := by
    refine ⟨c0.num, ?_⟩
    have : (Dz E : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    rw [zetaE_eq]; push_cast
    rw [show (c0 : ℚ) / Dz E * (c0.den * Dz E) = c0 * c0.den by field_simp, Rat.mul_den_eq_num]
  refine ⟨Nat.le_of_dvd (Nat.mul_pos c0.den_pos hD) (hQD.den_dvd (Nat.mul_pos c0.den_pos hD)), ?_⟩
  obtain ⟨h0, h1⟩ := zetaE_ok E
  have hn : 0 ≤ (zetaE E).num := Rat.num_nonneg.2 h0.le
  have : (zetaE E).num ≤ (zetaE E).den := by
    have e : ((zetaE E).num : ℚ) = zetaE E * (zetaE E).den := (Rat.mul_den_eq_num _).symm
    have hd : (0 : ℚ) ≤ (zetaE E).den := Nat.cast_nonneg _
    have : ((zetaE E).num : ℚ) ≤ (zetaE E).den := by rw [e]; nlinarith
    exact_mod_cast this
  omega

/-- The denominator of `ζ` is polynomial. -/
theorem poly_zeta_den : PolyN fun E => (zetaE E).den :=
  PolyN.mono (g := fun E => c0.den * Dz E) (PolyN.mul (PolyN.const _) poly_Dz)
    fun E => (zetaE_den_le E).1

/-- **The strict point**: every coordinate is a rational in `[0, 1]` whose denominator divides
`4 · den ζ`. -/
theorem x0_den_dvd (E : EndOfLine) (i : Fin (instF E).n) :
    ((instF E).x0 i).den ∣ 4 * (zetaE E).den ∧ 0 ≤ (instF E).x0 i ∧ (instF E).x0 i ≤ 1 :=
  QuadInput.full_x0_den (QE E) (zetaE E) (zetaE_ok E) i

end Size

end Lemmata.PolyhedralPPAD
