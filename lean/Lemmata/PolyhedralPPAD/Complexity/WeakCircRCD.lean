module

public import Lemmata.PolyhedralPPAD.Complexity.WeakCircRCC

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Relocatable codes of the door circuit: the moves

Every move gadget `Gad (FI n N) (FI n N)` is represented with field bit `z` numbered
`posE n N z` on both sides (`eF n N`), so that the results of all candidates share one numbering.

* `rep_fieldG`: three field words with codes of lengths `|n|`, `n |N|` assemble to `posE`.
* `wireP`, `rep_wireP`: wires indexed by pairs, numbered `i c + t`.
* `cycInv`, `val_cycleRange_symm`; `swapN`, `val_swap`.
* Codes `swpGR`, `bwdQR`, `bwdGR`, `topGR`, `fwdER`, `fwdQR`, `fwdPR`, `fwdGR`, **`RGR`**
  (`rep_RG`).
-/

namespace Lemmata.PolyhedralPPAD
namespace Circ

open WeakBits

variable {ι : Type}

@[simp] lemma length_famR_2 {K : ℕ} (R : Fin K → RC) : (famR R).2.length = K := by
  simp [famR, Function.comp_def]

lemma length_decR_2 : ∀ w, (decR w).2.length = w
  | 0 => rfl
  | w + 1 => by simp [decR, ripS, wireR]

/-- Wires indexed by pairs `(i, t)`, `t < c`, numbered `i c + t`. -/
def wireP (K c : ℕ) (g : ℕ → ℕ → ℕ) : RC :=
  wireR (List.ofFn fun j : Fin (K * c) => g (j.val / c) (j.val % c))

@[simp] lemma length_wireP_2 (K c : ℕ) (g : ℕ → ℕ → ℕ) : (wireP K c g).2.length = K * c := by
  simp [wireP, wireR]

lemma pair_div_mod {K c : ℕ} (p : Fin K × Fin c) :
    p.1.val * c + p.2.val < K * c ∧ (p.1.val * c + p.2.val) / c = p.1.val ∧
      (p.1.val * c + p.2.val) % c = p.2.val := by
  have hc : 0 < c := Fin.pos p.2
  refine ⟨?_, ?_, ?_⟩
  · calc p.1.val * c + p.2.val < p.1.val * c + c := by omega
      _ = (p.1.val + 1) * c := by ring
      _ ≤ K * c := Nat.mul_le_mul_right _ p.1.isLt
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hc, Nat.div_eq_of_lt p.2.isLt, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]

theorem rep_wireP {K c : ℕ} {r : Fin K × Fin c → ι} {ei : ι → ℕ} {g : ℕ → ℕ → ℕ}
    (hg : ∀ p, ei (r p) = g p.1.val p.2.val) :
    Rep (wire r) ei (fun p => p.1.val * c + p.2.val) (wireP K c g) :=
  Rep.wire fun p => by
    obtain ⟨h1, h2, h3⟩ := pair_div_mod p
    simp [h1, h2, h3, hg]

theorem rep_wireL {w : ℕ} (a : Fin w → ι) (ei : ι → ℕ) :
    Rep (wire a) ei Fin.val (wireR (List.ofFn (ei ∘ a))) :=
  Rep.wire fun t => by simp

/-- `(cycleRange c)⁻¹` on indices. -/
def cycInv (c i : ℕ) : ℕ := if i = 0 then c else if i ≤ c then i - 1 else i

lemma val_cycleRange_symm {n : ℕ} (c p : Fin n) :
    ((Fin.cycleRange c).symm p).val = cycInv c.val p.val := by
  have : NeZero n := NeZero.of_pos (Fin.pos c)
  obtain ⟨q, hq⟩ : ∃ q, (Fin.cycleRange c).symm p = q := ⟨_, rfl⟩
  rw [hq]
  have hp : Fin.cycleRange c q = p := by rw [← hq, Equiv.apply_symm_apply]
  rcases lt_trichotomy q c with h | h | h
  · have e := Fin.coe_cycleRange_of_lt h
    rw [hp] at e
    have h' : q.val < c.val := h
    rw [cycInv, ite_eq_right (by omega), ite_eq_left (by omega)]; omega
  · have e := Fin.cycleRange_of_eq h
    rw [hp] at e
    subst e
    unfold cycInv; simp [h]
  · have e := Fin.cycleRange_of_gt h
    rw [hp] at e
    have h' : c.val < q.val := h
    subst e
    unfold cycInv; split_ifs <;> omega

/-- The transposition `(a b)` on indices. -/
def swapN (a b i : ℕ) : ℕ := if i = a then b else if i = b then a else i

lemma val_swap {n : ℕ} (a b p : Fin n) : (Equiv.swap a b p).val = swapN a.val b.val p.val := by
  rw [Equiv.swap_apply_def, swapN]
  by_cases h1 : p = a
  · simp [h1]
  · by_cases h2 : p = b
    · have hba : b ≠ a := fun e => h1 (h2.trans e)
      simp [h2, hba, show ¬ b.val = a.val from fun e => hba (Fin.ext e)]
    · simp [h1, h2, show ¬ p.val = a.val from fun e => h1 (Fin.ext e),
        show ¬ p.val = b.val from fun e => h2 (Fin.ext e)]

end Circ

namespace WeakCirc

open WeakEOL WeakBits Circ

variable {n N : ℕ}

/-- Field bit `z` numbered by its position in the word. -/
def eF (n N : ℕ) : FI n N → ℕ := fun z => (posE n N z).val

/-- The numbering `eF` as an `Nb` (no colour wires). -/
def nbF (n N : ℕ) : Nb where
  M := width n N
  eE := fun t => t
  eQ := eQW n N
  eP := ePW n N
  eC := fun _ _ => 0

lemma eF_lt (z : FI n N) : eF n N z < (nbF n N).M := (posE n N z).isLt

lemma lE_F : List.ofFn (eF n N ∘ fun t => (iE t : FI n N)) = lE n (nbF n N) := rfl
lemma lQ_F (i : Fin n) : List.ofFn (eF n N ∘ fun t => (iQ i t : FI n N)) = lQ N (nbF n N) i := rfl
lemma lP_F (i : Fin n) : List.ofFn (eF n N ∘ fun t => (iP i t : FI n N)) = lP n (nbF n N) i := rfl

theorem rep_fieldG {ι : Type} {ei : ι → ℕ} {fa : (ι → Bool) → Fin (Nat.size n) → Bool}
    {fb : (ι → Bool) → Fin n × Fin (Nat.size N) → Bool}
    {fc : (ι → Bool) → Fin n × Fin (Nat.size n) → Bool}
    {A : Gad ι _ fa} {B : Gad ι _ fb} {C : Gad ι _ fc} {RA RB RC' : RC}
    (hA : Circ.Rep A ei Fin.val RA) (hB : Circ.Rep B ei (fun p => p.1.val * Nat.size N + p.2.val) RB)
    (hC : Circ.Rep C ei (fun p => p.1.val * Nat.size n + p.2.val) RC')
    (lA : RA.2.length = Nat.size n) (lB : RB.2.length = n * Nat.size N) :
    Circ.Rep (fieldG (N := N) A B C) ei (eF n N) (parR RA (parR RB RC')) := by
  unfold fieldG; apply Rep.cast
  refine (hA.par (hB.par hC)).congr ?_ rfl
  funext z
  rcases z with t | ⟨i, t⟩ | ⟨i, t⟩
  · rfl
  · simp only [Sum.elim_inl, Sum.elim_inr, lA]
    change _ = eQW n N i t; unfold eQW; ring
  · simp only [Sum.elim_inr, lA, lB]
    change _ = ePW n N i t; unfold ePW; ring

/-! ### Swap -/

def swpGR (n N k : ℕ) : RC :=
  parR (wireR (List.range (Nat.size n)))
    (parR (wireP n (Nat.size N) (eQW n N)) (wireP n (Nat.size n) (fun i t => ePW n N (swapN (k - 1) k i) t)))

theorem rep_swpG (k : ℕ) (h : 0 < k ∧ k < n) :
    Circ.Rep (swpG (N := N) k h) (eF n N) (eF n N) (swpGR n N k) := by
  unfold swpG swpGR
  refine rep_fieldG (Rep.wire fun t => by simp; rfl)
    (rep_wireP fun p => posE_iQ p.1 p.2) (rep_wireP fun p => ?_) (by simp [wireR]) (by simp)
  show (posE n N (iP _ p.2)).val = _
  rw [posE_iP, val_swap]

/-! ### Backward -/

def bwdQR (n N k i : ℕ) : RC :=
  seqR (parR (trim1 (andBR (eqK (width n N) (Nat.size n) (lP n (nbF n N) (k - 1)) i)
      (gtK (width n N) (Nat.size N) (lQ N (nbF n N) i) 0))) (wireR (lQ N (nbF n N) i)))
    (decR (Nat.size N))

@[simp] lemma length_bwdQR_2 (n N k i : ℕ) : (bwdQR n N k i).2.length = Nat.size N := by
  simp [bwdQR, length_decR_2]

theorem rep_bwdQ (k : ℕ) (h : 0 < k ∧ k ≤ n) (i : Fin n) :
    Circ.Rep (bwdQ (N := N) k h i) (eF n N) Fin.val (bwdQR n N k i) := by
  unfold bwdQ bwdQR; apply Rep.cast
  have hw : Circ.Rep (wire (fun t => (iQ i t : FI n N))) (eF n N) Fin.val
      (wireR (lQ N (nbF n N) i)) := by
    have := rep_wireL (fun t => (iQ i t : FI n N)) (eF n N); rw [lQ_F] at this; exact this
  have hp : Circ.Rep _ (eF n N) (incI (Nat.size N)) _ :=
    (((rep_andB (rep_eqK eF_lt (lP_F ⟨k - 1, by omega⟩) i.val)
      (rep_gtK eF_lt (lQ_F i) 0)).trim1).par hw).congr
      (by funext z; rcases z with _ | t <;> simp [incI, Nat.add_comm]) rfl
  exact hp.seq (rep_decG _)

def bwdGR (n N k : ℕ) : RC :=
  parR (constWR (bitsL (Nat.size n) k) (Nat.size n))
    (parR (parL (List.ofFn fun i : Fin n => bwdQR n N k i))
      (wireP n (Nat.size n) (fun i t => ePW n N (cycInv (k - 1) i) t)))

theorem rep_bwdG (k : ℕ) (h : 0 < k ∧ k ≤ n) :
    Circ.Rep (bwdG (N := N) k h) (eF n N) (eF n N) (bwdGR n N k) := by
  unfold bwdG bwdGR; apply Rep.cast
  refine rep_fieldG (rep_constW' (bitsL_getD _ k) _)
    (Rep.vec (Nat.size N) n _ _ (fun i => rep_bwdQ k h i) (fun _ => length_bwdQR_2 ..))
    (rep_wireP fun p => ?_) (by simp [constWR]) (by simp [Function.comp_def])
  show (posE n N (iP _ p.2)).val = _
  rw [posE_iP, val_cycleRange_symm]

/-! ### Forward -/

/-- `∃ i, f i` of a family. -/
def anyVR (K : ℕ) (R : Fin K → RC) : RC := seqR (famR R) (foldR (gateR 1 0 1) (constR false) K)

def topGR (n N : ℕ) : RC :=
  anyVR n fun i => andBR (eqK (width n N) (Nat.size n) (lP n (nbF n N) 0) i)
    (eqK (width n N) (Nat.size N) (lQ N (nbF n N) i) (N - 1))

section Fwd
variable (hn : 0 < n)

theorem rep_topG : Circ.Rep (topG (N := N) hn) (eF n N) (fun _ => 0) (topGR n N) := by
  unfold topG topGR anyVR
  exact rep_anyV fun i => rep_andB (rep_eqK eF_lt (lP_F ⟨0, hn⟩) i.val) (rep_eqK eF_lt (lQ_F i) _)

def fwdER (n N : ℕ) : RC :=
  seqR (parR (trim1 (topGR n N)) (wireR (lE n (nbF n N)))) (decR (Nat.size n))

theorem rep_fwdE : Circ.Rep (fwdE (N := N) hn) (eF n N) Fin.val (fwdER n N) := by
  unfold fwdE fwdER; apply Rep.cast
  have hp : Circ.Rep _ (eF n N) (incI (Nat.size n)) _ :=
    (((rep_topG hn).trim1).par (rep_wireL (fun t => (iE t : FI n N)) (eF n N))).congr
      (by funext z; rcases z with _ | t <;> simp [incI, Nat.add_comm]) rfl
  exact hp.seq (rep_decG _)

def fwdQR (n N i : ℕ) : RC :=
  seqR (parR (trim1 (eqK (width n N) (Nat.size n) (lP n (nbF n N) 0) i)) (wireR (lQ N (nbF n N) i)))
    (incR (Nat.size N))

theorem rep_fwdQ (i : Fin n) : Circ.Rep (fwdQ (N := N) hn i) (eF n N) Fin.val (fwdQR n N i) := by
  unfold fwdQ fwdQR; apply Rep.cast
  have hw : Circ.Rep (wire (fun t => (iQ i t : FI n N))) (eF n N) Fin.val
      (wireR (lQ N (nbF n N) i)) := by
    have := rep_wireL (fun t => (iQ i t : FI n N)) (eF n N); rw [lQ_F] at this; exact this
  have hp : Circ.Rep _ (eF n N) (incI (Nat.size N)) _ :=
    (((rep_eqK eF_lt (lP_F ⟨0, hn⟩) i.val).trim1).par hw).congr
      (by funext z; rcases z with _ | t <;> simp [incI, Nat.add_comm]) rfl
  exact hp.seq (rep_incG _)

def fwdPR (n N p : ℕ) : RC :=
  iteWR (Nat.size n) (gtK (width n N) (Nat.size n) (lE n (nbF n N)) (p + 1))
    (if p + 1 < n then wireR (lP n (nbF n N) (p + 1)) else constWR (bitsL (Nat.size n) 0) (Nat.size n))
    (iteWR (Nat.size n) (eqK (width n N) (Nat.size n) (lE n (nbF n N)) (p + 1))
      (wireR (lP n (nbF n N) 0)) (wireR (lP n (nbF n N) p)))

theorem rep_fwdP (p : Fin n) : Circ.Rep (fwdP (N := N) hn p) (eF n N) Fin.val (fwdPR n N p) := by
  unfold fwdP fwdPR; apply Rep.cast
  have hw : ∀ i : Fin n, Circ.Rep (wire (fun t => (iP i t : FI n N))) (eF n N) Fin.val
      (wireR (lP n (nbF n N) i)) := fun i => by
    have := rep_wireL (fun t => (iP i t : FI n N)) (eF n N); rw [lP_F] at this; exact this
  exact rep_iteW (rep_gtK eF_lt lE_F _)
    (rep_gDite _ (fun h => hw ⟨p.val + 1, h⟩) (rep_constW' (bitsL_getD _ 0) _))
    (rep_iteW (rep_eqK eF_lt lE_F _) (hw ⟨0, hn⟩) (hw p))

def fwdGR (n N : ℕ) : RC :=
  parR (fwdER n N) (parR (parL (List.ofFn fun i : Fin n => fwdQR n N i))
    (parL (List.ofFn fun p : Fin n => fwdPR n N p)))

theorem rep_fwdG : Circ.Rep (fwdG (N := N) hn) (eF n N) (eF n N) (fwdGR n N) := by
  unfold fwdG fwdGR; apply Rep.cast
  exact rep_fieldG (rep_fwdE hn)
    (Rep.vec (Nat.size N) n _ _ (fun i => rep_fwdQ hn i) (fun _ => by simp [fwdQR, length_incR_2]))
    (Rep.vec (Nat.size n) n _ _ (fun p => rep_fwdP hn p) (fun _ => by simp [fwdPR, iteWR]))
    (by simp [fwdER, length_decR_2]) (by simp [fwdQR, length_incR_2, Function.comp_def])

end Fwd

/-! ### The result of a candidate -/

/-- A word multiplexer over the field positions: select `a + t` or `a + (b + t)`. -/
def muxWR (W a b : ℕ) : RC := famR fun t : Fin W => muxR 0 (a + t.val) (a + (b + t.val))

lemma muxER_posE (RS RA : RC) :
    muxER (posE n N) (eF n N) (eF n N) RS RA = muxWR (width n N) RS.2.length RA.2.length := by
  simp [muxER, muxWR, eF]

/-- **The code of the result of candidate `k`.** -/
def RGR (n N k : ℕ) : RC :=
  if k = 0 ∧ 0 < n then fwdGR n N else
  if 0 < k ∧ k < n then
    seqR (parR (gtK (width n N) (Nat.size n) (lE n (nbF n N)) k) (parR (swpGR n N k) (bwdGR n N k)))
      (muxWR (width n N) (gtK (width n N) (Nat.size n) (lE n (nbF n N)) k).2.length
        (swpGR n N k).2.length) else
  if 0 < k ∧ k ≤ n then bwdGR n N k else wireR (List.range (width n N))

theorem rep_RG (k : ℕ) : Circ.Rep (RG (N := N) k) (eF n N) (eF n N) (RGR n N k) := by
  unfold RG RGR
  refine rep_gDite _ (fun h => rep_fwdG h.2) (rep_gDite _ (fun h => ?_)
    (rep_gDite _ (fun h => rep_bwdG k h) (Rep.wire fun z => ?_)))
  · rw [← muxER_posE]
    exact rep_muxE (posE n N) (rep_gtK eF_lt lE_F k) (rep_swpG k h) (rep_bwdG k ⟨h.1, h.2.le⟩)
  · simp [eF]

end WeakCirc
end Lemmata.PolyhedralPPAD
