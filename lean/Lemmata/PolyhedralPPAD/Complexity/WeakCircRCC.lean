module

public import Lemmata.PolyhedralPPAD.Complexity.WeakCircRCB

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Relocatable codes of the door circuit: candidates and acceptance

Field and colour wires enter through a numbering `b : Nb` (natural-number functions `eE`, `eQ`,
`eP`, `eC` and a bound `M`), checked against the wire map by `NbOK F Cw ei b`. Constants enter as
`bitsL w v` with flag `decide (v < 2^w)`.

* Codes `EWR`, `leKR`, `dWR`, `jleR`, `labWR`, `injGR`, `labParR`, `piParR`, `oddER`, `dOddR`,
  `inRGR`, `dOKR`, `sgnBR`, **`candGR`** (`rep_candG`), **`accGR`** (`rep_accG`).
-/

namespace Lemmata.PolyhedralPPAD
namespace WeakCirc

open WeakEOL WeakBits Circ

/-- A numbering of the field and colour wires. -/
structure Nb where
  M : ℕ
  eE : ℕ → ℕ
  eQ : ℕ → ℕ → ℕ
  eP : ℕ → ℕ → ℕ
  eC : ℕ → ℕ → ℕ

variable {n N : ℕ} {ι : Type} {F : FI n N → ι} {Cw : Fin (n + 1) → Fin (Nat.size n + 1) → ι}
  {ei : ι → ℕ} {b : Nb}

/-- `b` numbers the field wires `F` and colour wires `Cw` as `ei` does. -/
structure NbOK (F : FI n N → ι) (Cw : Fin (n + 1) → Fin (Nat.size n + 1) → ι) (ei : ι → ℕ)
    (b : Nb) : Prop where
  hM : ∀ x, ei x < b.M
  hE : ∀ t, ei (F (iE t)) = b.eE t.val
  hQ : ∀ i t, ei (F (iQ i t)) = b.eQ i.val t.val
  hP : ∀ i t, ei (F (iP i t)) = b.eP i.val t.val
  hC : ∀ j t, ei (Cw j t) = b.eC j.val t.val

/-- The numbers of the bits of `e`, `q i`, `p i`, colour `j`. -/
def lE (n : ℕ) (b : Nb) : List ℕ := List.ofFn fun t : Fin (Nat.size n) => b.eE t.val
def lQ (N : ℕ) (b : Nb) (i : ℕ) : List ℕ := List.ofFn fun t : Fin (Nat.size N) => b.eQ i t.val
def lP (n : ℕ) (b : Nb) (i : ℕ) : List ℕ := List.ofFn fun t : Fin (Nat.size n) => b.eP i t.val
def lC (n : ℕ) (b : Nb) (j : ℕ) : List ℕ := List.ofFn fun t : Fin (Nat.size n + 1) => b.eC j t.val

lemma NbOK.lE (h : NbOK F Cw ei b) : List.ofFn (ei ∘ fun t => F (iE t)) = WeakCirc.lE n b := by
  unfold WeakCirc.lE; congr 1; funext t; exact h.hE t
lemma NbOK.lQ (h : NbOK F Cw ei b) (i : Fin n) :
    List.ofFn (ei ∘ fun t => F (iQ i t)) = WeakCirc.lQ N b i := by
  unfold WeakCirc.lQ; congr 1; funext t; exact h.hQ i t
lemma NbOK.lP (h : NbOK F Cw ei b) (i : Fin n) :
    List.ofFn (ei ∘ fun t => F (iP i t)) = WeakCirc.lP n b i := by
  unfold WeakCirc.lP; congr 1; funext t; exact h.hP i t
lemma NbOK.lC (h : NbOK F Cw ei b) (j : Fin (n + 1)) :
    List.ofFn (ei ∘ Cw j) = WeakCirc.lC n b j := by
  unfold WeakCirc.lC; congr 1; funext t; exact h.hC j t

/-! ### Constant comparators -/

def ltK (M w : ℕ) (la : List ℕ) (v : ℕ) : RC := ltCGR M w la (bitsL w v) (decide (v < 2 ^ w))
def eqK (M w : ℕ) (la : List ℕ) (v : ℕ) : RC := eqCGR M w la (bitsL w v) (decide (v < 2 ^ w))
def gtK (M w : ℕ) (la : List ℕ) (v : ℕ) : RC := gtCGR M w la (bitsL w v) (decide (v < 2 ^ w))

section
variable {w M : ℕ} {a : Fin w → ι} {la : List ℕ}

theorem rep_ltK (hM : ∀ x, ei x < M) (hl : List.ofFn (ei ∘ a) = la) (v : ℕ) :
    Circ.Rep (ltCG w a v) ei (fun _ => 0) (ltK M w la v) := by
  have := rep_ltCG (a := a) hM (bitsL_getD w v) rfl; rw [hl] at this; exact this
theorem rep_eqK (hM : ∀ x, ei x < M) (hl : List.ofFn (ei ∘ a) = la) (v : ℕ) :
    Circ.Rep (eqCG w a v) ei (fun _ => 0) (eqK M w la v) := by
  have := rep_eqCG (a := a) hM (bitsL_getD w v) rfl; rw [hl] at this; exact this
theorem rep_gtK (hM : ∀ x, ei x < M) (hl : List.ofFn (ei ∘ a) = la) (v : ℕ) :
    Circ.Rep (gtCG w a v) ei (fun _ => 0) (gtK M w la v) := by
  have := rep_gtCG (a := a) hM (bitsL_getD w v) rfl; rw [hl] at this; exact this
end

/-- All of a family. -/
def allVR (K : ℕ) (R : Fin K → RC) : RC := seqR (famR R) (foldR (gateR 0 0 1) (constR true) K)
/-- Parity of a family. -/
def parVR (K : ℕ) (R : Fin K → RC) : RC := seqR (famR R) (foldR (xorR 0 1) (constR false) K)

/-! ### Candidate gadgets -/

def EWR (n : ℕ) (b : Nb) : RC :=
  famR fun t : Fin (Nat.size n + 1) => if t.val < Nat.size n then wireR [b.eE t.val] else constR false

theorem rep_EW (h : NbOK F Cw ei b) : Circ.Rep (EW F) ei Fin.val (EWR n b) := by
  unfold EW EWR; apply Rep.cast
  refine rep_wordV fun t => rep_gDite _ (fun ht => ?_) (rep_constG false ei)
  exact (rep_inG _ ei).congr rfl (by rw [h.hE])

def leKR (n : ℕ) (b : Nb) (k : ℕ) : RC := notBR (ltK b.M (Nat.size n) (lE n b) k)

theorem rep_leK (h : NbOK F Cw ei b) (k : ℕ) : Circ.Rep (leK F k) ei (fun _ => 0) (leKR n b k) := by
  unfold leK leKR; apply Rep.cast; exact rep_notB (rep_ltK h.hM h.lE k)

def dWR (n : ℕ) (b : Nb) (k : ℕ) : RC :=
  iteWR (Nat.size n + 1) (leKR n b k) (EWR n b) (constWR (bitsL (Nat.size n + 1) k) (Nat.size n + 1))

theorem rep_dW (h : NbOK F Cw ei b) (k : ℕ) : Circ.Rep (dW F k) ei Fin.val (dWR n b k) := by
  unfold dW dWR; apply Rep.cast
  exact rep_iteV (rep_leK h k) (rep_EW h) (rep_constW' (bitsL_getD _ k) ei)

def jleR (n : ℕ) (b : Nb) (k j : ℕ) : RC :=
  iteBR (leKR n b k) (notBR (ltK b.M (Nat.size n) (lE n b) j)) (constR (decide (j ≤ k)))

theorem rep_jle (h : NbOK F Cw ei b) (k j : ℕ) :
    Circ.Rep (jle F k j) ei (fun _ => 0) (jleR n b k j) := by
  unfold jle jleR; apply Rep.cast
  exact rep_iteB (rep_leK h k) (rep_notB (rep_ltK h.hM h.lE j)) (rep_constG _ ei)

def labWR (n : ℕ) (b : Nb) (k j : ℕ) : RC :=
  if j = k then dWR n b k else
    iteWR (Nat.size n + 1) (jleR n b k j) (wireR (lC n b j))
      (constWR (bitsL (Nat.size n + 1) j) (Nat.size n + 1))

theorem rep_labW (h : NbOK F Cw ei b) (k : ℕ) (j : Fin (n + 1)) :
    Circ.Rep (labW F Cw k j) ei Fin.val (labWR n b k j.val) := by
  unfold labW labWR; apply Rep.cast
  refine rep_gIte _ (rep_dW h k) (rep_iteV (rep_jle h k j.val) ?_ (rep_constW' (bitsL_getD _ _) ei))
  have := rep_inV (Cw j) ei; rw [h.lC] at this; exact this

def injGR (n : ℕ) (b : Nb) (k : ℕ) : RC :=
  allVR (n + 1) fun j => allVR (n + 1) fun j' => if j.val < j'.val then
    notBR (eqWR (Nat.size n + 1) (labWR n b k j.val) (labWR n b k j'.val)) else constR true

theorem rep_injG (h : NbOK F Cw ei b) (k : ℕ) :
    Circ.Rep (injG F Cw k) ei (fun _ => 0) (injGR n b k) := by
  unfold injG injGR allVR; apply Rep.cast
  exact rep_allV fun j => rep_allV fun j' =>
    rep_gIte (j < j') (rep_notB (rep_eqV (rep_labW h k j) (rep_labW h k j'))) (rep_constG true ei)

lemma pr_fst_val {m : ℕ} (t : Fin (m * m)) : (pr t).1.val = t.val / m := rfl
lemma pr_snd_val {m : ℕ} (t : Fin (m * m)) : (pr t).2.val = t.val % m := rfl

def labParR (n : ℕ) (b : Nb) (k : ℕ) : RC :=
  parVR ((n + 1) * (n + 1)) fun t => if t.val % (n + 1) < t.val / (n + 1) then
    notBR (ltWR (Nat.size n + 1) (labWR n b k (t.val % (n + 1))) (labWR n b k (t.val / (n + 1))))
    else constR false

theorem rep_labPar (h : NbOK F Cw ei b) (k : ℕ) :
    Circ.Rep (labPar F Cw k) ei (fun _ => 0) (labParR n b k) := by
  unfold labPar labParR parVR; apply Rep.cast
  exact rep_parV fun t =>
    rep_gIte ((pr t).2 < (pr t).1) (rep_notB (rep_ltV (rep_labW h k _) (rep_labW h k _)))
      (rep_constG false ei)

def piParR (n : ℕ) (b : Nb) : RC :=
  parVR (n * n) fun t => if t.val % n < t.val / n then
    notBR (ltR (Nat.size n) (lP n b (t.val % n)) (lP n b (t.val / n))) else constR false

theorem rep_piPar (h : NbOK F Cw ei b) : Circ.Rep (piPar F) ei (fun _ => 0) (piParR n b) := by
  unfold piPar piParR parVR; apply Rep.cast
  refine rep_parV fun t => rep_gIte ((pr t).2 < (pr t).1) (rep_notB ?_) (rep_constG false ei)
  have := rep_ltG (Nat.size n) (fun s => F (iP (pr t).2 s)) (fun s => F (iP (pr t).1 s)) ei
  rw [h.lP, h.lP] at this; exact this

def oddER (n : ℕ) (b : Nb) : RC := if 0 < Nat.size n then wireR [b.eE 0] else constR false

theorem rep_oddE (h : NbOK F Cw ei b) : Circ.Rep (oddE F) ei (fun _ => 0) (oddER n b) := by
  unfold oddE oddER; apply Rep.cast
  exact rep_gDite _ (fun hs => (rep_inG _ ei).congr rfl (by rw [h.hE])) (rep_constG false ei)

def dOddR (n : ℕ) (b : Nb) (k : ℕ) : RC :=
  iteBR (leKR n b k) (oddER n b) (constR (decide (Odd k)))

theorem rep_dOdd (h : NbOK F Cw ei b) (k : ℕ) :
    Circ.Rep (dOdd F k) ei (fun _ => 0) (dOddR n b k) := by
  unfold dOdd dOddR; apply Rep.cast
  exact rep_iteB (rep_leK h k) (rep_oddE h) (rep_constG _ ei)

def inRGR (n : ℕ) (b : Nb) (k : ℕ) : RC :=
  orBR (leKR n b k) (if 1 ≤ k then eqK b.M (Nat.size n) (lE n b) (k - 1) else constR false)

theorem rep_inRG (h : NbOK F Cw ei b) (k : ℕ) :
    Circ.Rep (inRG F k) ei (fun _ => 0) (inRGR n b k) := by
  unfold inRG inRGR; apply Rep.cast
  exact rep_orB (rep_leK h k) (rep_gIte _ (rep_eqK h.hM h.lE _) (rep_constG false ei))

def dOKR (n : ℕ) (b : Nb) (k : ℕ) : RC :=
  iteBR (leKR n b k) (andBR (gtK b.M (Nat.size n) (lE n b) 0)
    (notBR (gtK b.M (Nat.size n) (lE n b) n))) (constR (decide (1 ≤ k ∧ k ≤ n)))

theorem rep_dOK (h : NbOK F Cw ei b) (k : ℕ) :
    Circ.Rep (dOK F k) ei (fun _ => 0) (dOKR n b k) := by
  unfold dOK dOKR; apply Rep.cast
  exact rep_iteB (rep_leK h k) (rep_andB (rep_gtK h.hM h.lE 0) (rep_notB (rep_gtK h.hM h.lE n)))
    (rep_constG _ ei)

/-- The sign test, `sb = decide (s = -1)`. -/
def sgnBR (n : ℕ) (b : Nb) (sb : Bool) (k : ℕ) : RC :=
  if sb then xorBR (xorBR (dOddR n b k) (piParR n b)) (labParR n b k)
  else notBR (xorBR (xorBR (dOddR n b k) (piParR n b)) (labParR n b k))

theorem rep_sgnB (h : NbOK F Cw ei b) (s : ℤˣ) (k : ℕ) :
    Circ.Rep (sgnB F Cw s k) ei (fun _ => 0) (sgnBR n b (decide (s = -1)) k) := by
  unfold sgnB; apply Rep.cast
  have hx := rep_xorB (rep_xorB (rep_dOdd h k) (rep_piPar h)) (rep_labPar h k)
  refine (rep_gIte (s = -1) hx (rep_notB hx)).congr rfl ?_
  unfold sgnBR; by_cases hs : s = -1 <;> simp [hs]

/-- **The code of the candidate bit** `k` for sign `s` (`sb = decide (s = -1)`). -/
def candGR (n : ℕ) (b : Nb) (sb : Bool) (k : ℕ) : RC :=
  andBR (andBR (inRGR n b k) (dOKR n b k)) (andBR (injGR n b k) (sgnBR n b sb k))

theorem rep_candG (h : NbOK F Cw ei b) (s : ℤˣ) (k : ℕ) :
    Circ.Rep (candG F Cw s k) ei (fun _ => 0) (candGR n b (decide (s = -1)) k) := by
  unfold candG candGR; apply Rep.cast
  exact rep_andB (rep_andB (rep_inRG h k) (rep_dOK h k)) (rep_andB (rep_injG h k) (rep_sgnB h s k))

/-! ### Acceptance -/

def pairR (n : ℕ) (b : Nb) (i j : ℕ) : RC :=
  if i < j then notBR (eqR (Nat.size n) (lP n b i) (lP n b j)) else constR true

theorem rep_pairG (h : NbOK F Cw ei b) (i j : Fin n) :
    Circ.Rep (pairG F i j) ei (fun _ => 0) (pairR n b i j) := by
  unfold pairG pairR
  by_cases hij : i < j
  · rw [dite_eq_left hij, ite_eq_left (show i.val < j.val from hij)]
    apply Rep.cast
    have := rep_eqG (Nat.size n) (fun t => F (iP i t)) (fun t => F (iP j t)) ei
    rw [h.lP, h.lP] at this; exact rep_notB this
  · rw [dite_eq_right hij, ite_eq_right (show ¬ i.val < j.val from hij)]
    exact (rep_constG true ei).cast _

/-- **The code of the acceptance gadget.** -/
def accGR (n N : ℕ) (b : Nb) : RC :=
  andBR (andBR (andBR
    (allVR n fun i => ltK b.M (Nat.size n) (lP n b i) n)
    (allVR n fun i => allVR n fun j => pairR n b i j))
    (notBR (gtK b.M (Nat.size n) (lE n b) n)))
    (allVR n fun i => andBR
      (orBR (notBR (gtK b.M (Nat.size n) (lE n b) i)) (ltK b.M (Nat.size N) (lQ N b i) N))
      (orBR (gtK b.M (Nat.size n) (lE n b) i)
        (andBR (eqK b.M (Nat.size N) (lQ N b i) N) (eqK b.M (Nat.size n) (lP n b i) i))))

theorem rep_accG (h : NbOK F Cw ei b) : Circ.Rep (accG F) ei (fun _ => 0) (accGR n N b) := by
  unfold accG accGR allVR; apply Rep.cast
  exact rep_andB (rep_andB (rep_andB
    (rep_allV fun i => rep_ltK h.hM (h.lP i) n)
    (rep_allV fun i => rep_allV fun j => rep_pairG h i j))
    (rep_notB (rep_gtK h.hM h.lE n)))
    (rep_allV fun i => rep_andB
      (rep_orB (rep_notB (rep_gtK h.hM h.lE i)) (rep_ltK h.hM (h.lQ i) N))
      (rep_orB (rep_gtK h.hM h.lE i)
        (rep_andB (rep_eqK h.hM (h.lQ i) N) (rep_eqK h.hM (h.lP i) i))))

/-! ### The candidate stage -/

/-- Number of wires after the colour stage. -/
def M1 (n N : ℕ) : ℕ := width n N + (n + 1) * (Nat.size n + 1)

/-- The numbering of the field and colour wires after the colour stage. -/
def nbW1 (n N : ℕ) : Nb where
  M := M1 n N
  eE := fun t => t
  eQ := eQW n N
  eP := ePW n N
  eC := fun j t => width n N + (j * (Nat.size n + 1) + t)

lemma eW1_lt (z : W1 n N) : eW1 n N z < M1 n N := by
  rcases z with z | ⟨j, t⟩
  · have := (posE n N z).isLt; simp only [eW1, Sum.elim_inl, M1]; omega
  · simp only [eW1, Sum.elim_inr, M1]
    have hj := j.isLt; have ht := t.isLt
    have : j.val * (Nat.size n + 1) + t.val < (n + 1) * (Nat.size n + 1) := by
      calc j.val * (Nat.size n + 1) + t.val < j.val * (Nat.size n + 1) + (Nat.size n + 1) := by omega
        _ = (j.val + 1) * (Nat.size n + 1) := by ring
        _ ≤ (n + 1) * (Nat.size n + 1) := Nat.mul_le_mul_right _ hj
    omega

theorem nbOK_W1 : NbOK (wF1 (n := n) (N := N)) wC1 (eW1 n N) (nbW1 n N) where
  hM := eW1_lt
  hE _ := rfl
  hQ := posE_iQ
  hP := posE_iP
  hC _ _ := rfl

/-- The code of the candidate stage (`sb = decide (s = -1)`). -/
def candStageR (n N : ℕ) (sb : Bool) : RC :=
  parR (wireR (List.range (M1 n N)))
    (parR (parL (List.ofFn fun k : Fin (n + 2) => trim1 (candGR n (nbW1 n N) sb k.val)))
      (accGR n N (nbW1 n N)))

/-- Output numbering of the candidate stage. -/
def eW2 (n N : ℕ) : W2 n N → ℕ :=
  Sum.elim (eW1 n N) (Sum.elim (fun p => M1 n N + p.1.val) (fun _ => M1 n N + (n + 2)))

/-- **The candidate stage is `candStageR`.** -/
theorem rep_candStage (s : ℤˣ) :
    Circ.Rep (candStage (n := n) (N := N) s) (eW1 n N) (eW2 n N)
      (candStageR n N (decide (s = -1))) := by
  unfold candStage candStageR
  have hv := Rep.vec 1 (n + 2) _ _ (fun k => (rep_candG (nbOK_W1 (n := n) (N := N)) s k.val).trim1) (fun _ => rfl)
  refine (rep_keep (hv.par (rep_accG (nbOK_W1 (n := n) (N := N)))) (M1 n N) eW1_lt).congr ?_ rfl
  funext z
  rcases z with z | z | z
  · rfl
  · simp [eW2]
  · simp only [eW2, Sum.elim_inr, length_parL_2, List.map_ofFn]
    simp [Function.comp_def]; omega

end WeakCirc
end Lemmata.PolyhedralPPAD
