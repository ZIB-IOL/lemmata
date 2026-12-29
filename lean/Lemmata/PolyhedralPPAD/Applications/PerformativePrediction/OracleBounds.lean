module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.OracleKernel
public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.OraclePenalty

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Computing a uniform exponent for the projection program

Integer half-spaces are given by signed binary rows with a separate right side.
A polynomial in the actual input size simultaneously bounds the query, projected
point, row norms, multipliers and inverse nonzero slacks on a binary log scale.
-/

namespace Lemmata.PolyhedralPPAD.Performative.Oracle

open Exact Superstring.BitCode Superstring.BitCode.Poly Complexity PDDec
open scoped RealInnerProductSpace
noncomputable section

abbrev Input := Rows × Vec

def budgetBits (d m h : ℕ) :=
  4 + d + m + h + dualBits d h + projectionBits d m h +
    (d * (h + projectionBits d m h + 1) + h + 1)

def exponent (t : Input) := budgetBits t.2.1.length t.1.length (bitSize t)

set_option maxHeartbeats 1300000 in
theorem poly_exponent : Poly exponent := by
  have hb : Poly (fun t : ℕ × ℕ × ℕ => budgetBits t.1 t.2.1 t.2.2) := by
    have hu : Poly (fun t : ℕ × ℕ × ℕ => dualBits t.1 t.2.2) := by
      unfold dualBits detBits; fun_prop
    have hp : Poly (fun t : ℕ × ℕ × ℕ => projectionBits t.1 t.2.1 t.2.2) := by
      unfold projectionBits; fun_prop
    unfold budgetBits; fun_prop
  exact hb.comp (show Poly (fun t : Input => (t.2.1.length, t.1.length, bitSize t)) from by
    exact Poly.pair (by fun_prop) (Poly.pair (by fun_prop) Poly.size))

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable {m d h k : ℕ} {R : Rows} {u : Vec} {x p : W}
variable {b : OrthonormalBasis (Fin d) ℝ W}

lemma word_abs {w : Word} (hw : bitSize w ≤ h) : (val w).natAbs ≤ 2 ^ h := by
  have ha := (width_size w).1.trans hw
  have hp := (Circ.bv_lt w.1).le.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    ((le_max_left _ _).trans ha))
  have hn := (Circ.bv_lt w.2).le.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    ((le_max_right _ _).trans ha))
  unfold val; omega

lemma word_height {w : Word} (hw : bitSize w ≤ h) : RatBits h (val w : ℝ) :=
  ⟨val w, 1, by decide, word_abs hw, Nat.one_le_pow _ _ (by decide), by simp⟩

lemma word_entry {v : List Word} (hv : bitSize v ≤ h) (i : ℕ) :
    (val (vAt v i)).natAbs ≤ 2 ^ h := by
  by_cases hi : i < v.length
  · rw [vAt, List.getD_eq_getElem _ _ hi]
    exact word_abs ((bitSize_mem (List.getElem_mem hi)).trans hv)
  · simp [vAt, hi, zw, val]

lemma rat_le {z : ℝ} (hz : RatBits h z) : |z| ≤ 2 ^ h := by
  obtain ⟨a, e, he, ha, _, rfl⟩ := hz
  have h1 : (1 : ℝ) ≤ |(e : ℝ)| := by exact_mod_cast Int.one_le_abs he
  rw [abs_div]
  refine (div_le_self (abs_nonneg _) h1).trans ?_
  rw [← Int.cast_abs, ← Int.natCast_natAbs]
  exact_mod_cast ha

lemma rat_gap {z : ℝ} (hz : RatBits h z) (hne : z ≠ 0) : 1 / 2 ^ h ≤ |z| := by
  obtain ⟨a, e, he, _, hd, rfl⟩ := hz
  have ha : a ≠ 0 := by intro h; simp [h] at hne
  rw [abs_div]
  refine div_le_div₀ (by positivity) (by exact_mod_cast Int.one_le_abs ha)
    (by exact_mod_cast abs_pos.mpr he) ?_
  rw [← Int.cast_abs, ← Int.natCast_natAbs]
  exact_mod_cast hd

lemma coords_le {y : W} (hy : ∀ i, RatBits h (coords b y i)) (hk : d + h ≤ k) :
    ‖y‖ ≤ 2 ^ k := by
  calc ‖y‖ = ‖∑ i, ⟪b i, y⟫ • b i‖ := by rw [b.sum_repr']
    _ ≤ ∑ _i : Fin d, (2 : ℝ) ^ h := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs]
      exact rat_le (hy i)
    _ = d * (2 : ℝ) ^ h := by simp
    _ ≤ 2 ^ d * (2 : ℝ) ^ h := by
      gcongr; exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
    _ ≤ _ := by rw [← pow_add]; gcongr; norm_num

def normals (b : OrthonormalBasis (Fin d) ℝ W) (R : Rows) (j : Fin m) :=
  ∑ i, normal R j i • b i

lemma slack_eq (b : OrthonormalBasis (Fin d) ℝ W) (R : Rows) (y : W) (j : Fin m) :
    slack (normals b R) (bound R) y j = normal R j ⬝ᵥ coords b y - bound R j := by
  rw [slack, ← coords_inner b, normals, coords_sum]

def Description (b : OrthonormalBasis (Fin d) ℝ W) (R : Rows) (X : Set W) :=
  Describes b X (normal (m := R.length) R) (bound R)

theorem input_bounds {X : Set W} {P : W → W} (hr : Description b R X)
    (hp : ∀ x, P x ∈ X ∧ ∀ w ∈ X, ⟪x - P x, w - P x⟫ ≤ 0)
    (hu : Represents b u x) :
    Bounds (normals (m := R.length) b R) (bound R) x (P x) (2 ^ exponent (R, u)) ∧
    ∀ f : ℕ → Bool, (∀ j : Fin R.length, f j = true ↔
      slack (normals b R) (bound R) (P x) j = 0) → Represents b (recover R u f) (P x) := by
  let m := R.length
  let h := bitSize (R, u)
  let k := budgetBits d m h
  have ek : exponent (R, u) = k := by simp [k, h, m, exponent, hu.len]
  have hw (j : Fin m) : bitSize (row R j) + bitSize (rhs R j) ≤ h := by
    have hj : j.val < R.length := j.isLt
    have e : (row R j, rhs R j) = R[j.val] := by simp [row, rhs, hj]
    rw [← bitSize_prod, e]
    exact (bitSize_mem (List.getElem_mem hj)).trans (by simp [h])
  have ha (j : Fin m) (i : Fin d) : RatBits h (normal R j i) :=
    ⟨_, 1, by decide, word_entry ((Nat.le_add_right _ _).trans (hw j)) i, Nat.one_le_pow _ _ (by decide), by simp [normal]⟩
  have hb (j : Fin m) : RatBits h (bound R j) :=
    word_height ((Nat.le_add_left _ _).trans (hw j))
  have hsz : bitSize u.1 + bitSize u.2 ≤ h := by
    rw [← bitSize_prod, Prod.eta]; simp [h]
  have hq (i : Fin d) : RatBits h (coords b x i) := by
    have he := (length_le_bitSize u.2)
    refine ⟨val (vAt u.1 i), bv u.2, by exact_mod_cast hu.pos.ne', word_entry (by omega) i,
      ?_, by simpa [coords] using hu.coord i⟩
    rw [Int.natAbs_natCast]
    exact (Circ.bv_lt u.2).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨hy, c, hc, hcb, hcq⟩ := projection_chart hr hp ha hb hq
  change ∀ i, RatBits (projectionBits d m h) (coords b (P x) i) at hy
  rw [ek]
  refine ⟨?_, fun f hf => recover_rep hu rfl (fun j => by
    simpa [slack_eq, sub_eq_zero] using hf j) hcq⟩
  have hk : 4 + d + m + h + projectionBits d m h ≤ k := by unfold k budgetBits; omega
  have hk' : dualBits d h ≤ k := by unfold k budgetBits; omega
  constructor
  · have hh : 16 ≤ (2 : ℕ) ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ k)
    exact_mod_cast hh
  · change (m : ℝ) ≤ _
    exact_mod_cast (Nat.lt_two_pow_self (n := m)).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega : m ≤ k))
  · exact coords_le hq (by omega)
  · exact coords_le hy (by omega)
  · intro j
    apply coords_le (b := b) (h := h) _ (by omega)
    rw [normals, coords_sum]; exact ha j
  · intro j
    rw [slack_eq]; exact sub_nonpos.mpr ((hr _).mp (hp x).1 j)
  · intro j hn
    rw [slack_eq] at hn ⊢
    have hh := (RatBits.univSum fun i => (ha j i).mul (hy i)).sub (hb j)
    rw [Fintype.card_fin] at hh
    exact rat_gap (hh.mono (by unfold k budgetBits; omega)) hn
  · refine ⟨c, fun j => ⟨hc j, (le_abs_self _).trans (rat_le ((hcb j).mono hk'))⟩, ?_⟩
    have he : x - P x = ∑ i, (coords b x - coords b (P x)) i • b i := by
      rw [← coords_sub]; exact (b.sum_repr' _).symm
    rw [he, hcq]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : normal R j ⬝ᵥ coords b (P x) = bound R j <;>
      simp [active, slack_eq, sub_eq_zero, hj, normals, Finset.smul_sum, mul_smul]

end
end Lemmata.PolyhedralPPAD.Performative.Oracle
