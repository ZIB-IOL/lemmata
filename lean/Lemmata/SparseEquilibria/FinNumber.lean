module

public import Lemmata.SparseEquilibria.DecodeBits

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Numbering the game by any string equivalence

Changing the order preserves the length of both dense tables and thus the exact
membership tolerance. The decoder may likewise test histories in any complete
order. Its formula uses only the column marginal and the direct repaired mean.
-/

open Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD Lemmata.PolyhedralPPAD.Exact
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax
open Asm Size
open Superstring.BitCode PaperMembership

variable {A : FullInstance} {H lam : ℕ}

abbrev StringIndex (A : FullInstance) (H lam : ℕ) := FStr A H lam ≃ Fin (finN A H lam)
abbrev History (A : FullInstance) (H : ℕ) := Addr A.n H × Fin H × Signs H × Signs H

variable (e : StringIndex A H lam)

def numberedA (hn : 0 < A.n) := ratPay e (finA01_rat hn)
def numberedB (hn : 0 < A.n) := ratPay e (finB01_rat hn)

def numberedGame (hn : 0 < A.n) : SparseVI.Game :=
  (finN A H lam, tableQ (numberedA e hn), tableQ (numberedB e hn))

theorem numberedGame_ok (hn : 0 < A.n) (hl : 0 < lam) :
    SparseVI.GameOK (numberedGame e hn) (numberedA e hn) (numberedB e hn) :=
  ⟨rfl, tableQ_ok _, tableQ_ok _, finN_pos A H lam, ratPay_mem _ _ (finA01_mem hn hl),
    ratPay_mem _ _ (finB01_mem hn hl)⟩

lemma bitSize_sum {α : Type} [Coded α] (l : List α) :
    bitSize l = (l.map fun a => 1 + bitSize a).sum + 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [bitSize_cons, List.map_cons, List.sum_cons, ih, add_assoc]

/-- Row-major serialization counts each entry exactly once. -/
lemma bitSize_tableQ {n : ℕ} (M : SparseVI.Pay n) :
    bitSize (tableQ M) = (∑ i, ∑ j, (1 + bitSize (binaryRat (M i j)))) + 1 := by
  rw [tableQ, bitSize_sum, List.map_ofFn, List.sum_ofFn, ← Fintype.sum_prod_type'
    (fun i j => 1 + bitSize (binaryRat (M i j)))]
  exact congrArg (· + 1) (finProdFinEquiv.symm.sum_comp
    (fun p : Fin n × Fin n => 1 + bitSize (binaryRat (M p.1 p.2))))

lemma ratPay_size {ι : Type} {n : ℕ} (u v : ι ≃ Fin n) {P : ι → ι → ℝ}
    (hP : ∀ i j, P i j ∈ ratS) :
    bitSize (tableQ (ratPay u hP)) = bitSize (tableQ (ratPay v hP)) := by
  rw [bitSize_tableQ, bitSize_tableQ]
  congr 1
  let p := u.symm.trans v
  refine Eq.trans ?_ (sum2_reindex_nat p (fun i j => 1 + bitSize (binaryRat (ratPay v hP i j))))
  simp only [p, Equiv.trans_apply, ratPay, Matrix.of_apply, Equiv.symm_apply_apply]
where
  sum2_reindex_nat (p : Fin n ≃ Fin n) (f : Fin n → Fin n → ℕ) :
      ∑ i, ∑ j, f (p i) (p j) = ∑ i, ∑ j, f i j :=
    (sum_congr rfl fun i _ => p.sum_comp (f (p i))).trans (p.sum_comp fun i => ∑ j, f i j)

theorem numberedGame_size (hn : 0 < A.n) :
    bitSize (numberedGame e hn) = bitSize (finGame H lam hn) := by
  simp only [numberedGame, finGame, numberedA, numberedB, finQA, finQB, bitSize_prod]
  rw [ratPay_size e (finIndex A H lam), ratPay_size e (finIndex A H lam)]

/-- Pull a law back to the original action order. -/
def oldLaw (w : SparseVI.Law (finN A H lam)) : SparseVI.Law (finN A H lam) :=
  Matrix.reindex (e.symm.trans (finIndex A H lam)) (e.symm.trans (finIndex A H lam)) w

lemma oldLaw_rank (w : SparseVI.Law (finN A H lam)) : (oldLaw e w).rank = w.rank :=
  Matrix.rank_reindex _ _ w

lemma oldLaw_col (w : SparseVI.Law (finN A H lam)) :
    SparseVI.colMarg (oldLaw e w) ∘ finIndex A H lam = SparseVI.colMarg w ∘ e := by
  change colM (oldLaw e w) ∘ finIndex A H lam = colM w ∘ e
  rw [show colM (oldLaw e w) = colM w ∘ ((finIndex A H lam).symm.trans e) from
    colM_reindex _ w]
  funext t
  simp

/-- Exact regret transport for every individual tolerance. -/
theorem numbered_cce_iff (hn : 0 < A.n) (w : SparseVI.Law (finN A H lam)) (ε : ℝ) :
    SparseVI.CCE (numberedA e hn) (numberedB e hn) w ε ↔
      SparseVI.CCE (finQA H lam hn) (finQB H lam hn) (oldLaw e w) ε := by
  rw [fin_cce_iff, cce_iff_regLE, ← regLE_reindex_iff e]
  have he : finLaw (oldLaw e w) = fun i j => w (e i) (e j) := by
    funext i j
    simp [finLaw, oldLaw]
  simp only [numberedA, numberedB, ratPay_cast, Equiv.symm_apply_apply, he]

def numberedCandidate (q : SparseVI.Actions (finN A H lam)) (h : History A H) :=
  jinv A.M (readField (directMean (q ∘ e)) h.1 h.2.1 h.2.2.2 h.2.2.1)

theorem numberedCandidate_eq (hn : 0 < A.n) (hl : 0 < lam)
    (w : SparseVI.Law (finN A H lam)) (h : History A H) :
    numberedCandidate e (SparseVI.colMarg w) h =
      finCandidate hn (SparseVI.colMarg (oldLaw e w)) h.1 h.2.1 h.2.2.1 h.2.2.2 := by
  rw [finCandidate, finColMean_direct hn hl, oldLaw_col]
  rfl

variable {E : EndOfLine}

def orderedResult (u : StringIndex (instF E) H lam) (hs : List (History (instF E) H))
    (q : SparseVI.Actions (finN (instF E) H lam)) : Fin E.n → Bool :=
  ((hs.map fun h => decFs E (numberedCandidate u q h)).find?
    fun v => decide (E.IsSolution v)).getD (fun _ => false)

/-- A successful search has a successful history, since zero is never a solution. -/
lemma finResult_witness (q : SparseVI.Actions (finN (instF E) H lam))
    (h : E.IsSolution (finResult H lam E q)) :
    ∃ p : History (instF E) H, E.IsSolution (decFs E
      (finCandidate (instF_pos E) q p.1 p.2.1 p.2.2.1 p.2.2.2)) := by
  unfold finResult at h
  cases he : (finOutputs H lam E q).find? (fun v => decide (E.IsSolution v)) with
  | none => rw [he] at h; exact (h.1 rfl).elim
  | some v =>
    rw [he] at h
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some he)
    exact ⟨p, h⟩

variable {T c : ℕ}

theorem FinSound.ordered (h : FinSound T H lam c) (hl : 0 < lam)
    (u : StringIndex (instF E) H lam) (hs : List (History (instF E) H)) (hc : ∀ p, p ∈ hs)
    (w : SparseVI.Law (finN (instF E) H lam))
    (hw : SparseVI.CCE (numberedA u (instF_pos E)) (numberedB u (instF_pos E)) w
      (SparseVI.target c (numberedGame u (instF_pos E)))) (hr : w.rank ≤ T) :
    E.IsSolution (orderedResult u hs (SparseVI.colMarg w)) := by
  rw [numbered_cce_iff, SparseVI.target, numberedGame_size] at hw
  obtain ⟨p, hp⟩ := finResult_witness _ ((h E).2 _ hw ((oldLaw_rank u w).le.trans hr))
  rw [← numberedCandidate_eq u (instF_pos E) hl] at hp
  unfold orderedResult
  generalize he : List.find? _ _ = ans
  cases ans with
  | none =>
    exact (List.find?_eq_none.mp he _ (List.mem_map.mpr ⟨p, hc p, rfl⟩)
      (decide_eq_true hp)).elim
  | some v => exact of_decide_eq_true (List.find?_some (p := fun v => decide (E.IsSolution v)) he)

end Lemmata.SparseEquilibria.Exchange
