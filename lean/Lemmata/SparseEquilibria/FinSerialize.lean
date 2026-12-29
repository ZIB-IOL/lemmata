module

public import Lemmata.SparseEquilibria.FinCodes

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Dense serialization and the tolerance for arbitrary entries

The table writer takes a program on two structural action codes. Its correctness
interface permits unreduced binary fractions. For the threshold it suffices to
lower-bound the length of any serialization by its unary action count.
-/

open Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD Lemmata.PolyhedralPPAD.Exact
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax
open Asm Size
open Superstring.BitCode Superstring.BitCode.Poly Ranked Enum NumE
open Complexity PaperMembership

abbrev PayInput := List Bool × List ℕ × List ℕ

variable (H lam : ℕ)

def writePay (f : PayInput → QEnt) (l : List Bool) : List QEnt :=
  SparseVI.bytes2 (actionCount H lam l) (actionCount H lam l)
    fun i j => f (l, actionAt H lam (l, i), actionAt H lam (l, j))

def writeGame (a b : PayInput → QEnt) (l : List Bool) : SparseVI.Game :=
  (actionCount H lam l, writePay H lam a l, writePay H lam b l)

theorem poly_writePay {f : PayInput → QEnt} (hf : Poly f) : Poly (writePay H lam f) := by
  unfold writePay
  apply SparseVI.poly_bytes2 (poly_actionCount H lam) (poly_actionCount H lam)
  have hc := poly_actionAt H lam
  exact hf.comp ((fst.comp fst).pair ((hc.comp fst).pair (hc.comp ((fst.comp fst).pair snd))))

theorem poly_writeGame {a b : PayInput → QEnt} (ha : Poly a) (hb : Poly b) :
    Poly (writeGame H lam a b) := by
  unfold writeGame
  exact (poly_actionCount H lam).pair ((poly_writePay H lam ha).pair (poly_writePay H lam hb))

variable {H lam} (E : FullInput)

/-- One valid fraction per pair of structural codes. -/
def EntrySpec (f : PayInput → QEnt) (P : FStr (fullA E) H lam → FStr (fullA E) H lam → ℝ) :=
  ∀ s t, let q := f (E.encode, actionCode H lam E s, actionCode H lam E t)
         0 < bv q.2 ∧ (qval q : ℝ) = P s t

theorem writePay_ok {f : PayInput → QEnt}
    {P : FStr (fullA E) H lam → FStr (fullA E) H lam → ℝ}
    (hP : ∀ i j, P i j ∈ ratS) (hf : EntrySpec E f P) :
    QTable (writePay H lam f E.encode) (ratPay (actionIndex H lam E) hP) := by
  rw [writePay, actionCount_eq]
  apply SparseVI.table_of_bytes
  intro i j
  rw [actionAt_eq, actionAt_eq]
  obtain ⟨hp, he⟩ := hf ((actionIndex H lam E).symm i) ((actionIndex H lam E).symm j)
  refine ⟨hp, ?_⟩
  rw [← ratPay_cast (actionIndex H lam E) hP] at he
  exact_mod_cast he

theorem writeGame_ok {a b : PayInput → QEnt} (hl : 0 < lam)
    (ha : EntrySpec E a (finA01 (fullA E) H lam))
    (hb : EntrySpec E b (finB01 (fullA E) H lam)) :
    SparseVI.GameOK (writeGame H lam a b E.encode)
      (numberedA (actionIndex H lam E) (fullPos E))
      (numberedB (actionIndex H lam E) (fullPos E)) :=
  ⟨actionCount_eq H lam E, writePay_ok _ _ ha, writePay_ok _ _ hb,
    (numberedGame_ok (actionIndex H lam E) (fullPos E) hl).2.2.2⟩

/-- Uniformly compare the membership tolerance of any encoding of this dimension
to the one for the original reduced tables. -/
theorem target_of_count (hH : 0 < H) (hl : 0 < lam) {c : ℕ} (hc : 0 < c) :
    ∃ d : ℕ, 0 < d ∧ ∀ E : EndOfLine, ∀ g : SparseVI.Game, g.1 = finN (instF E) H lam →
      SparseVI.target d g ≤ SparseVI.target c (finGame H lam (instF_pos E)) := by
  obtain ⟨C, -, b, hb⟩ := poly_finGame_size H lam
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  refine ⟨(k + 1 + b) * c, by positivity, fun E g hg => ?_⟩
  let n := bitSize g
  have hn : g.1 < n := by
    rcases g with ⟨m, t⟩
    simp only [n, bitSize_prod, bitSize_nat]
    omega
  have hs : sz E < n :=
    ((sz_le_instF E).trans (n_le_finN _ hH hl)).trans_lt (hg ▸ hn)
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n from (one_le_sz E).trans_lt hs)
  have h0 : (0 : ℝ) < n := by linarith
  have hk' : C ≤ (n : ℝ) ^ (k + 1) :=
    hk.le.trans ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ k)).trans
      (pow_le_pow_left₀ (by norm_num) h2 _))
  have hg' : 0 < bitSize (finGame H lam (instF_pos E)) :=
    (finN_pos _ _ _).trans (finN_lt_game_size _ _ (instF_pos E))
  unfold SparseVI.target
  rw [pow_mul, pow_add]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity)
    ((hb E).trans (mul_le_mul hk' (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hs.le) _)
      (by positivity) (by positivity))) c)

/-- Soundness at the true bit length for every structurally numbered game, including
tables represented by unreduced fractions. -/
theorem numbered_sound {T : ℕ} (hT : 0 < T) :
    ∃ H lam c : ℕ, 0 < H ∧ 0 < lam ∧ 0 < c ∧ ∀ E : EndOfLine, ∀ g : SparseVI.Game,
      g.1 = finN (instF E) H lam → ∀ w : SparseVI.Law (finN (instF E) H lam),
      SparseVI.CCE (numberedA (actionIndex H lam E) (instF_pos E))
        (numberedB (actionIndex H lam E) (instF_pos E)) w (SparseVI.target c g) →
      w.rank ≤ T → E.IsSolution
        (orderedResult (actionIndex H lam E) (historyList H E) (SparseVI.colMarg w)) := by
  obtain ⟨H, lam, c, hH, hl, hc, -, hs⟩ := fin_eol_sound hT
  obtain ⟨d, hd, ht⟩ := target_of_count hH hl hc
  refine ⟨H, lam, d, hH, hl, hd, fun E g hg w hw hr =>
    hs.ordered hl _ _ (historyList_mem H E) w ?_ hr⟩
  rw [cce_iff_regLE] at hw ⊢
  apply hw.mono
  unfold SparseVI.target
  rw [numberedGame_size]
  exact ht E g hg

end Lemmata.SparseEquilibria.Exchange
