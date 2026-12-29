module

public import Lemmata.SparseEquilibria.FinSize

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# From a low-rank CCE of the rational game to an End-of-Line solution

For fixed rank bound `T > 0`, choose the horizon, string length and accuracy exponent
before the input. Apply the class (2) sign rule to every history's candidate, then
check the resulting bit strings directly against the two End-of-Line circuits.

This proves soundness for the mathematical game and decoder. They use classical
numberings and real arithmetic, so this does not assert a polynomial-time implementation.
-/

open Real Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax
open Asm Size

variable (H lam : ℕ) (E : EndOfLine)

/-- One candidate bit string per address, date and pair of sign histories. -/
def finOutputs (q : SparseVI.Actions (finN (instF E) H lam)) : List (Fin E.n → Bool) :=
  (univ : Finset (Addr (instF E).n H × Fin H × Signs H × Signs H)).toList.map
    fun p => decFs E (finCandidate (instF_pos E) q p.1 p.2.1 p.2.2.1 p.2.2.2)

lemma finOutputs_length (q : SparseVI.Actions (finN (instF E) H lam)) :
    (finOutputs H lam E q).length = (instF E).n ^ H * (H * 4 ^ H) := by
  rw [finOutputs, List.length_map, length_toList, card_univ, Fintype.card_prod,
    Fintype.card_prod, card_signs2]
  simp only [Addr, Fintype.card_fun, Fintype.card_fin]

theorem poly_finOutputs_length (q : ∀ E, SparseVI.Actions (finN (instF E) H lam)) :
    PolyN fun E => (finOutputs H lam E (q E)).length := by
  simp only [finOutputs_length]
  exact (poly_nF.pow H).mul (PolyN.const _)

/-- Test the candidate bit strings, returning the first solution, with zero as a
default on inputs that have no valid candidate. -/
def finResult (q : SparseVI.Actions (finN (instF E) H lam)) : Fin E.n → Bool :=
  ((finOutputs H lam E q).find? fun v => decide (E.IsSolution v)).getD (fun _ => false)

lemma finResult_of_mem {q : SparseVI.Actions (finN (instF E) H lam)}
    {v : Fin E.n → Bool} (hv : v ∈ finOutputs H lam E q) (hs : E.IsSolution v) :
    E.IsSolution (finResult H lam E q) := by
  unfold finResult
  cases h : (finOutputs H lam E q).find? (fun x => decide (E.IsSolution x)) with
  | none => exact False.elim (List.find?_eq_none.mp h v hv (decide_eq_true hs))
  | some x =>
    have hx : decide (E.IsSolution x) = true := List.find?_some (p := fun v => decide (E.IsSolution v)) h
    exact of_decide_eq_true hx

variable {H lam E} {T : ℕ}

/-- The soundness property uses the actual encoded game's length in its CCE threshold. -/
def FinSound (T H lam c : ℕ) : Prop :=
  ∀ E : EndOfLine,
    SparseVI.GameOK (finGame H lam (instF_pos E)) (finQA H lam (instF_pos E))
      (finQB H lam (instF_pos E)) ∧
    ∀ w : SparseVI.Law (finN (instF E) H lam),
      SparseVI.CCE (finQA H lam (instF_pos E)) (finQB H lam (instF_pos E)) w
        (SparseVI.target c (finGame H lam (instF_pos E))) →
      w.rank ≤ T → E.IsSolution (finResult H lam E (SparseVI.colMarg w))

/-- **Soundness in `thm:cce`** for the rational game. Positive `H, λ, c` depend on the
rank bound alone. The number of actions is polynomial in the End-of-Line input size. -/
theorem fin_eol_sound (hT : 0 < T) :
    ∃ H lam c : ℕ, 0 < H ∧ 0 < lam ∧ 0 < c ∧
      (PolyN fun E => finN (instF E) H lam) ∧ FinSound T H lam c := by
  obtain ⟨ρ, hρ, hs⟩ := eol_reduction_full_sign
  let L := log T
  let D := 9 * (6 * ((2 * L + 1 + 2 * eta0) / cS) + 18 * 128 * L)
  obtain ⟨H, hH⟩ := exists_nat_gt (max 0 (D / ρ ^ 2))
  have hH0 : 0 < H := by exact_mod_cast (max_lt_iff.mp hH).1
  have hD : D < H * ρ ^ 2 := (div_lt_iff₀ (by positivity)).mp (max_lt_iff.mp hH).2
  obtain ⟨lam, hl⟩ := exists_nat_gt (max 0 (4 * (16 * capB H) ^ 4 * (T : ℝ) ^ 2))
  have hl0 : 0 < lam := by exact_mod_cast (max_lt_iff.mp hl).1
  obtain ⟨c, hc, htol⟩ := fin_target_le hH0 hl0
  refine ⟨H, lam, c, hH0, hl0, hc, poly_finN H lam, fun E =>
    ⟨finGame_ok (instF_pos E) hl0, fun w hw hr => ?_⟩⟩
  obtain ⟨ι, k, s, o, hx, hg⟩ := fin_cce_rat (instF_pos E) hl0 hw (htol E) hT hr
    (max_lt_iff.mp hl).2.le hρ (L := L) le_rfl hD
  have hv := hs E _ hx (hg.mono (by linarith))
  refine finResult_of_mem H lam E ?_ hv
  exact List.mem_map.mpr ⟨(ι, k, s, o), mem_toList.mpr (mem_univ _), rfl⟩

/-- The same decoder also handles correlated equilibria with the nonnegative-rank promise. -/
theorem FinSound.ce_nonneg {c : ℕ} (h : FinSound T H lam c)
    {w : SparseVI.Law (finN (instF E) H lam)}
    (hw : SparseVI.CE (finQA H lam (instF_pos E)) (finQB H lam (instF_pos E)) w
      (SparseVI.target c (finGame H lam (instF_pos E)))) (hr : SparseVI.NonnegRankLE w T) :
    E.IsSolution (finResult H lam E (SparseVI.colMarg w)) :=
  (h E).2 w (SparseVI.ce_cce hw) (SparseVI.rank_of_nonneg hr)

end Lemmata.SparseEquilibria.Exchange
