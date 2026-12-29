module

public import Lemmata.PolyhedralPPAD.Complexity.GadgetRCSum
public import Lemmata.PolyhedralPPAD.Complexity.WeakCircPB

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The sign colouring circuit, generic part

Inputs: `D` words of `wb` bits (`Fin D × Fin wb`, numbered `wpos`), `top : Fin wb` the most
significant bit. For each coordinate `c` two lists of terms `L c`, `R c` and a width `W c`.

* **Bad bit** `badG`: `v_c = 0 ∨ (top bit of v_c clear ∧ ∑ R c < ∑ L c)` (`badF`), one
  comparator of two adder chains (`GadgetRCSum`), each computed once.
* **First-index selection** `selG D K`: from bits `b : Fin D → Bool` the binary word of the
  first `c` with `b c` plus one, or `0` (`selF`): **`ofBits_selF_zero`**, **`ofBits_selF_succ`**.
* **`colG`**: the bad bits computed once (a word), then the selection (`seq`).
* Codes `firstR`, `selR`, `badR`, `colR` with **`rep_selG`**, **`rep_badG`**, **`rep_colG`**,
  and `poly_firstR`, `poly_selR`.
* Meaning of the tests: `ofBits_eq_zero_iff`, `lt_top_iff`, `ofBits_sumF_all`.
-/

namespace Lemmata.PolyhedralPPAD
namespace Circ

open WeakBits
open Superstring.BitCode Superstring.BitCode.Poly

/-! ### Meaning of the bit tests -/

lemma ofBits_eq_zero_iff {w : ℕ} (f : Fin w → Bool) : ofBits f = 0 ↔ ∀ t, f t = false := by
  constructor
  · intro h t
    have e : f = toBits w (ofBits f) := (toBits_ofBits f).symm
    rw [e, h, show (0 : ℕ) = ofBits (fun _ : Fin w => false) from (ofBits_const_false w).symm,
      toBits_ofBits]
  · intro h
    rw [show f = fun _ => false from funext h, ofBits_const_false]

/-- **The top bit decides `v < 2^{wb−1}`** for `v ≤ 2^{wb−1}`. -/
lemma lt_top_iff {wb : ℕ} (hwb : 0 < wb) (f : Fin wb → Bool) (h : ofBits f ≤ 2 ^ (wb - 1)) :
    ofBits f < 2 ^ (wb - 1) ↔ f ⟨wb - 1, by omega⟩ = false := by
  obtain ⟨w, rfl⟩ : ∃ w, wb = w + 1 := ⟨wb - 1, by omega⟩
  have e : (⟨w + 1 - 1, by omega⟩ : Fin (w + 1)) = Fin.last w := Fin.ext (by simp)
  rw [e]
  simp only [Nat.add_sub_cancel] at h ⊢
  rw [ofBits_snoc] at h ⊢
  have hl := ofBits_lt (fun i : Fin w => f i.castSucc)
  cases f (Fin.last w) <;> simp at h ⊢ ; omega

/-- The sum of a whole list of fitting terms, without overflow. -/
lemma ofBits_sumF_all {D wb W : ℕ} (x : Fin D × Fin wb → Bool) {ts : List Term} (hw : 1 ≤ wb)
    (hts : ∀ q ∈ ts, q.2 + wb ≤ W) (hlt : (ts.map (tval x)).sum < 2 ^ W) :
    ofBits (sumF W ts x ts.length) = (ts.map (tval x)).sum := by
  rw [ofBits_sumF x hw hts _ le_rfl, List.take_length, Nat.mod_eq_of_lt hlt]

/-! ### First-index selection -/

variable {D : ℕ}

/-- `b c` and no earlier `b`. -/
def firstF (b : Fin D → Bool) (c : Fin D) : Bool :=
  b c && decide (∀ i : Fin c.val, (!b ⟨i.val, lt_trans i.isLt c.isLt⟩) = true)

/-- Bit `t` of the selected colour word. -/
def selF (K : ℕ) (b : Fin D → Bool) (t : Fin K) : Bool :=
  decide (∃ c : Fin D, (if toBits K (c.val + 1) t = true then firstF b c else false) = true)

def firstG (D : ℕ) (c : Fin D) : Gad (Fin D) Unit (fun b _ => firstF b c) :=
  (andB (inG c) (allV c.val (fun i => notB (inG (⟨i.val, lt_trans i.isLt c.isLt⟩ : Fin D))))).cast
    rfl

/-- **The selection gadget.** -/
def selG (D K : ℕ) : Gad (Fin D) (Fin K) (fun b t => selF K b t) :=
  (wordV K (fun t => anyV D (fun c => gIte (toBits K (c.val + 1) t = true) (firstG D c)
    (constG false)))).cast rfl

lemma firstF_unique {b : Fin D → Bool} {c c' : Fin D} (h : firstF b c = true)
    (h' : firstF b c' = true) : c = c' := by
  simp only [firstF, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
    Bool.not_true] at h h'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := h'.2 ⟨c.val, hlt⟩; rw [h.1] at this; exact absurd this (by simp)
  · have := h.2 ⟨c'.val, hlt⟩; rw [h'.1] at this; exact absurd this (by simp)

/-- **No bit set: colour `0`.** -/
theorem ofBits_selF_zero (K : ℕ) {b : Fin D → Bool} (hb : ∀ c, b c = false) :
    ofBits (fun t => selF K b t) = 0 := by
  rw [ofBits_eq_zero_iff]
  intro t
  simp only [selF, decide_eq_false_iff_not, not_exists]
  intro c
  split_ifs <;> simp [firstF, hb c]

/-- **First set bit `c`: colour `c + 1`.** -/
theorem ofBits_selF_succ {K : ℕ} (hK : D < 2 ^ K) {b : Fin D → Bool} {c : Fin D}
    (hc : b c = true) (hlt : ∀ c' : Fin D, c'.val < c.val → b c' = false) :
    ofBits (fun t => selF K b t) = c.val + 1 := by
  have hf : firstF b c = true := by
    simp only [firstF, hc, Bool.true_and, decide_eq_true_eq]
    intro i
    rw [hlt _ i.isLt]; rfl
  have e : (fun t => selF K b t) = toBits K (c.val + 1) := by
    funext t
    simp only [selF]
    by_cases ht : toBits K (c.val + 1) t = true
    · rw [ht, decide_eq_true_iff]
      exact ⟨c, by rw [if_pos ht, hf]⟩
    · rw [Bool.not_eq_true] at ht
      rw [ht, decide_eq_false_iff_not, not_exists]
      intro c'
      by_cases hc' : toBits K (c'.val + 1) t = true
      · rw [if_pos hc']
        intro h'
        rw [firstF_unique h' hf, ht] at hc'
        exact absurd hc' (by simp)
      · rw [if_neg hc']; simp
  rw [e, ofBits_toBits (by omega)]

/-! ### Codes of the selection -/

/-- The code of `firstG D c`. -/
def firstR (c : ℕ) : RC :=
  andBR (wireR [c]) (seqR (famR (fun i : Fin c => notBR (wireR [i.val])))
    (foldR (gateR 0 0 1) (constR true) c))

theorem rep_firstG (c : Fin D) : Rep (firstG D c) Fin.val (fun _ => 0) (firstR c.val) := by
  unfold firstG firstR
  exact (rep_andB (rep_inG c Fin.val) (rep_allV (fun i => rep_notB (rep_inG _ Fin.val)))).cast _

/-- **The code of the selection.** -/
def selR (D K : ℕ) : RC :=
  famR (fun t : Fin K => seqR (famR (fun c : Fin D =>
      if (bitsL K (c.val + 1)).getD t.val false = true then firstR c.val else constR false))
    (foldR (gateR 1 0 1) (constR false) D))

theorem rep_selG (D K : ℕ) : Rep (selG D K) Fin.val Fin.val (selR D K) := by
  unfold selG selR
  apply Rep.cast
  refine rep_wordV (fun t => ?_)
  refine rep_anyV (fun c => ?_)
  rw [bitsL_getD]
  exact rep_gIte _ (rep_firstG c) (rep_constG false _)

theorem poly_firstR : Poly firstR := by
  have h1 : Poly (fun c : ℕ => famR (fun i : Fin c => notBR (wireR [i.val]))) :=
    famRFn (g := fun _ j => notBR (wireR [j])) (K := fun c => c) (by fun_prop) Poly.id
  unfold firstR andBR
  simp only [length_wireR_2, List.length_singleton]
  fun_prop

theorem poly_selR : Poly (fun p : ℕ × ℕ => selR p.1 p.2) := by
  unfold selR
  have hf := poly_firstR
  have hin : Poly (fun q : (ℕ × ℕ) × ℕ => famR (fun c : Fin q.1.1 =>
      if (bitsL q.1.2 (c.val + 1)).getD q.2 false = true then firstR c.val else constR false)) :=
    famRFn (g := fun (q : (ℕ × ℕ) × ℕ) (j : ℕ) => if (bitsL q.1.2 (j + 1)).getD q.2 false = true
      then firstR j else constR false) (K := fun q => q.1.1) (by fun_prop) (by fun_prop)
  exact famRFn (g := fun (p : ℕ × ℕ) (t : ℕ) => seqR (famR (fun c : Fin p.1 =>
      if (bitsL p.2 (c.val + 1)).getD t false = true then firstR c.val else constR false))
    (foldR (gateR 1 0 1) (constR false) p.1)) (K := fun p => p.2) (by fun_prop) (by fun_prop)

/-! ### The bad bit -/

variable {wb : ℕ}

/-- **The bad bit of coordinate `c`.** -/
def badF (W : ℕ) (L R : List Term) (top : Fin wb) (x : Fin D × Fin wb → Bool) (c : Fin D) :
    Bool :=
  (!decide (∃ t : Fin wb, x (c, t) = true)) ||
    (!x (c, top) && decide (ofBits (sumF W R x R.length) < ofBits (sumF W L x L.length)))

def badG (D wb W : ℕ) (L R : List Term) (top : Fin wb) (c : Fin D) :
    Gad (Fin D × Fin wb) Unit (fun x _ => badF W L R top x c) :=
  (orB (notB (anyV wb (fun t => inG (c, t))))
    (andB (notB (inG (c, top))) (ltW (sumG D wb W R R.length) (sumG D wb W L L.length)))).cast rfl

/-- The code of the bad bit. -/
def badR (D wb W : ℕ) (L R : List Term) (top c : ℕ) : RC :=
  orBR (notBR (seqR (famR (fun t : Fin wb => wireR [c * wb + t.val]))
      (foldR (gateR 1 0 1) (constR false) wb)))
    (andBR (notBR (wireR [c * wb + top]))
      (ltWR W (sumR D wb W R R.length) (sumR D wb W L L.length)))

theorem rep_badG (D wb W : ℕ) (L R : List Term) (top : Fin wb) (c : Fin D) :
    Rep (badG D wb W L R top c) (wpos wb) (fun _ => 0) (badR D wb W L R top.val c.val) := by
  unfold badG badR
  apply Rep.cast
  exact rep_orB (rep_notB (rep_anyV (fun t => rep_inG _ _)))
    (rep_andB (rep_notB (rep_inG _ _)) (rep_ltW (rep_sumG D wb W R _) (rep_sumG D wb W L _)))

/-! ### The colour circuit -/

/-- The colour word of the generic sign circuit. -/
def colF (K : ℕ) (W : ℕ → ℕ) (L R : ℕ → List Term) (top : Fin wb) (x : Fin D × Fin wb → Bool) :
    Fin K → Bool :=
  fun t => selF K (fun c => badF (W c.val) (L c.val) (R c.val) top x c) t

/-- **The generic sign colouring circuit**: bad bits once, then the selection. -/
def colG (D wb K : ℕ) (W : ℕ → ℕ) (L R : ℕ → List Term) (top : Fin wb) :
    Gad (Fin D × Fin wb) (Fin K) (colF K W L R top) :=
  ((wordV D (fun c => badG D wb (W c.val) (L c.val) (R c.val) top c)).seq (selG D K)).cast rfl

/-- The code of `colG`. -/
def colR (D wb K : ℕ) (W : ℕ → ℕ) (L R : ℕ → List Term) (top : ℕ) : RC :=
  seqR (famR (fun c : Fin D => badR D wb (W c.val) (L c.val) (R c.val) top c.val)) (selR D K)

theorem rep_colG (D wb K : ℕ) (W : ℕ → ℕ) (L R : ℕ → List Term) (top : Fin wb) :
    Rep (colG D wb K W L R top) (wpos wb) Fin.val (colR D wb K W L R top.val) := by
  unfold colG colR
  apply Rep.cast
  exact (rep_wordV (fun c => rep_badG D wb _ _ _ top c)).seq (rep_selG D K)

end Circ
end Lemmata.PolyhedralPPAD
