module

public import Lemmata.PolyhedralPPAD.Complexity.GadgetRCBool

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Relocatable codes of the word gadgets

* `poly_ripR`: a ripple family `F (w + 1) = ripS (A w) w (F w)` with a `Poly` first stage of
  constant size is `Poly` (unary `w`).
* `decR` (**`rep_decG`**, `poly_decR`), `ltcR` (**`rep_ltcG`**, `poly_ltcR`), inputs numbered
  `incI w` resp. `ltcI w` (carry `0`, `a_i` at `i + 1`, `b_i` at `w + 1 + i`).
* `ltR w la lb`, `eqR w la lb` with the word positions `la = ofFn (ei ∘ a)`: **`rep_ltG`**,
  **`rep_eqG`**; `Poly` in `(w, la, lb)`.
* `rep_muxW`, `rep_constW` (member codes side by side).
-/

namespace Lemmata.PolyhedralPPAD
namespace Circ

open Superstring.BitCode Superstring.BitCode.Poly WeakBits

variable {ι : Type}

/-! ### Ripple families -/

lemma length_ripS_1 (A : RC) (w : ℕ) (R : RC) :
    (ripS A w R).1.length = A.1.length + R.1.length := by
  simp [ripS, wireR]

lemma length_ripS_2 (A : RC) (w : ℕ) (R : RC) : (ripS A w R).2.length = w + 1 := by
  simp [ripS, wireR]

/-- **Ripple families are `Poly`.** -/
theorem poly_ripR {A : ℕ → RC} (hA : Poly A) (a : ℕ) (hlen : ∀ w, (A w).1.length = a)
    (hB : ∀ w, RCB (w + a + 6) (A w)) {F : ℕ → RC} (h0 : F 0 = ([], []))
    (hF : ∀ w, F (w + 1) = ripS (A w) w (F w)) : Poly F := by
  have hl1 : ∀ w, (F w).1.length = a * w := by
    intro w; induction w with
    | zero => simp [h0]
    | succ w ih => rw [hF, length_ripS_1, hlen, ih]; ring
  have hl2 : ∀ w, (F w).2.length = w := by
    intro w; cases w with
    | zero => simp [h0]
    | succ w => rw [hF, length_ripS_2]
  have hR : ∀ w, RCB ((a + 8) * (w + 1)) (F w) := by
    intro w; induction w with
    | zero => rw [h0]; exact RCB.nil _
    | succ w ih =>
      have hm : RCB (w + 1) (wireR ((List.range (w + 1)).map (· + 1))) :=
        RCB.wireR fun x hx => by simp only [List.mem_map, List.mem_range] at hx; omega
      have h0' : RCB 0 (wireR [0]) := RCB.wireR fun x hx => by simp at hx; omega
      have hr : RCB w (wireR (List.range (w + 1))) :=
        RCB.wireR fun x hx => by simp only [List.mem_range] at hx; omega
      rw [hF]
      refine (((hB w).seqR (h0'.parR (hm.seqR ih))).seqR hr).mono ?_
      simp only [length_seqR_1, length_parR_1, hlen, wireR, List.length_nil, hl1]
      have : (a + 8) * (w + 1) + a ≤ (a + 8) * (w + 1 + 1) := by nlinarith
      have : a + a * w + w ≤ (a + 8) * (w + 1 + 1) := by nlinarith
      have : w + a + 6 ≤ (a + 8) * (w + 1 + 1) := by nlinarith
      have : w + 1 ≤ (a + 8) * (w + 1) := by nlinarith
      omega
  refine poly_of_iterRC (s := fun p => ripS (A p.1) p.1 p.2) ?_ hF (a + 8) hR fun j => ?_
  · unfold ripS
    have := (poly_rangeMap 1).comp (succ.comp (fst (α := ℕ) (β := RC)))
    have := Poly.range.comp (succ.comp (fst (α := ℕ) (β := RC)))
    have := hA.comp (fst (α := ℕ) (β := RC))
    fun_prop
  · rw [hl1, hl2]; nlinarith

/-! ### The decrementer -/

/-- The first stage of a borrow step: difference bit, borrow, the remaining bits. -/
def decA (w : ℕ) : RC :=
  parR (xorR 1 0) (parR (seqR (parR (gateR 2 1 1) (wireR [0])) (gateR 0 0 1))
    (wireR ((List.range w).map (· + 2))))

/-- The relocatable code of `decG w`. -/
def decR : ℕ → RC
  | 0 => ([], [])
  | w + 1 => ripS (decA w) w (decR w)

/-- **`decG w` is `decR w`.** -/
theorem rep_decG : ∀ w, Rep (decG w) (incI w) Fin.val (decR w)
  | 0 => rep_nilG _ _ _ _
  | w + 1 => by
    have hA : Rep _ (incI (w + 1)) (incE1 w) (decA w) := ((rep_xorG (Sum.inr 0) (Sum.inl ())
      (incI (w + 1))).par
      ((((rep_notG (Sum.inr 0) (incI (w + 1))).par (Rep.wire (eκ := fun _ : Unit => 0)
        (r := fun _ : Unit => (Sum.inl () : Unit ⊕ Fin (w + 1))) (m := [0]) (fun _ => rfl))).seq
          (rep_andG (Sum.inl ()) (Sum.inr ()) _)).par
        (Rep.wire (eκ := Fin.val) (r := fun i : Fin w => (Sum.inr i.succ : Unit ⊕ Fin (w + 1)))
          (m := (List.range w).map (· + 2)) (fun i => by simp [incI])))).congr
      (by funext j; rcases j with _ | _ | i <;> simp [incE1, xorR, seqR, gateR, parR, wireR]; omega)
      rfl
    have hB : Rep _ (incE1 w) _ _ := (Rep.wire (eκ := fun _ : Unit => 0)
        (r := fun _ : Unit => (Sum.inl () : Unit ⊕ (Unit ⊕ Fin w))) (m := [0]) (fun _ => rfl)).par
      ((rep_decG w).pre (r := fun z : Unit ⊕ Fin w => (Sum.inr z : Unit ⊕ (Unit ⊕ Fin w)))
        (m := (List.range (w + 1)).map (· + 1)) (fun k => by
          rcases k with _ | i
          · simp [incI, incE1]
          · simp [incI, incE1]))
    rw [decG]
    apply Rep.cast
    exact (hA.seq hB).map (m := List.range (w + 1)) (fun i => by
      cases i using Fin.cases with
      | zero => simp
      | succ j => simp [wireR]; omega)

theorem poly_decR : Poly decR := by
  refine poly_ripR (A := decA) ?_ 6 (fun w => by simp [decA, xorR, seqR, parR, gateR, wireR])
    (fun w => ?_) rfl (fun _ => rfl)
  · unfold decA
    have := poly_rangeMap 2
    fun_prop
  · have hx : RCB 4 (xorR 1 0) := RCB_xorR
    have hi : RCB 2 (seqR (parR (gateR 2 1 1) (wireR [0])) (gateR 0 0 1)) := by
      unfold RCB gateB refB; decide
    have hm : RCB (w + 1) (wireR ((List.range w).map (· + 2))) :=
      RCB.wireR fun x hx => by simp only [List.mem_map, List.mem_range] at hx; omega
    refine (hx.parR (hi.parR hm)).mono ?_
    simp [xorR, seqR, parR, gateR, wireR]; omega

/-! ### The comparator with carry -/

/-- Input numbering of `ltcG w`: carry `0`, `a_i` at `i + 1`, `b_i` at `w + 1 + i`. -/
def ltcI (w : ℕ) : Unit ⊕ (Fin w ⊕ Fin w) → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun i => i.val + 1) (fun i => w + 1 + i.val))

/-- The new carry from the top bits. -/
def ltcA (w : ℕ) : RC :=
  seqR (parR (parR (gateR 0 (w + 2) 0) (gateR 1 (w + 2) 0)) (wireR [1])) (muxR 2 0 1)

/-- The remaining bits. -/
def ltcW (w : ℕ) : RC := wireR ((List.range w).map (· + 2) ++ (List.range w).map (· + (w + 3)))

/-- The relocatable code of `ltcG w`. -/
def ltcR : ℕ → RC
  | 0 => wireR [0]
  | w + 1 => seqR (parR (ltcA w) (ltcW w)) (ltcR w)

lemma length_ltcA_2 (w : ℕ) : (ltcA w).2.length = 1 := by simp [ltcA, seqR, muxR, gateR]

/-- **`ltcG w` is `ltcR w`.** -/
theorem rep_ltcG : ∀ w, Rep (ltcG w) (ltcI w) (fun _ => 0) (ltcR w)
  | 0 => by
    unfold ltcG
    exact (Rep.wire (ei := ltcI 0) (eκ := fun _ : Unit => 0)
      (r := fun _ : Unit => (Sum.inl () : Unit ⊕ (Fin 0 ⊕ Fin 0))) (m := [0]) (fun _ => rfl)).cast _
  | w + 1 => by
    have hA : Rep _ (ltcI (w + 1)) (fun _ => 0) (ltcA w) :=
      (((rep_andG (Sum.inr (Sum.inr 0)) (Sum.inl ()) (ltcI (w + 1))).par
        (rep_orG (Sum.inr (Sum.inr 0)) (Sum.inl ()) (ltcI (w + 1)))).par
        (Rep.wire (eκ := fun _ : Unit => 0)
          (r := fun _ : Unit => (Sum.inr (Sum.inl 0) : Unit ⊕ (Fin (w + 1) ⊕ Fin (w + 1))))
          (m := [1]) (fun _ => rfl))).seq
        (rep_muxG (Sum.inr ()) (Sum.inl (Sum.inl ())) (Sum.inl (Sum.inr ())) _)
    have hW : Rep (wire (fun z : Fin w ⊕ Fin w => (Sum.elim (fun i => Sum.inr (Sum.inl i.succ))
        (fun i => Sum.inr (Sum.inr i.succ)) z : Unit ⊕ (Fin (w + 1) ⊕ Fin (w + 1)))))
        (ltcI (w + 1)) (Sum.elim Fin.val (fun i => w + i.val)) (ltcW w) :=
      Rep.wire fun z => by
        rcases z with i | i
        · simp [ltcI, List.getElem?_append_left (by simp : i.val < ((List.range w).map (· + 2)).length)]
        · simp [ltcI]; omega
    have hP := (hA.par hW).congr (eo' := ltcI w) (by
      funext z; rcases z with _ | i | i <;> simp [ltcI, length_ltcA_2] <;> omega) rfl
    rw [ltcG]
    apply Rep.cast
    exact hP.seq (rep_ltcG w)

lemma length_ltcR_1 (w : ℕ) : (ltcR w).1.length = 6 * w := by
  rw [← (rep_ltcG w).size, size_ltcG]

lemma length_ltcR_2 : ∀ w, (ltcR w).2.length = 1
  | 0 => rfl
  | w + 1 => by simp [ltcR, length_ltcR_2 w]

theorem poly_ltcR : Poly ltcR := by
  have hR : ∀ w, RCB (20 * (w + 1)) (ltcR w) := by
    intro w; induction w with
    | zero => exact RCB.wireR fun x hx => by simp at hx; omega
    | succ w ih =>
      have hA : RCB (w + 8) (ltcA w) := by
        have hg : RCB (w + 3) (parR (gateR 0 (w + 2) 0) (gateR 1 (w + 2) 0)) :=
          ((RCB.gateR (by omega) le_rfl (by omega)).parR
            (RCB.gateR (B := w + 2) (by omega) le_rfl (by omega))).mono (by simp [gateR]; omega)
        have hw : RCB 1 (wireR [1]) := RCB.wireR fun x hx => by simp at hx; omega
        have hm : RCB 4 (muxR 2 0 1) := by unfold RCB gateB refB; decide
        refine ((hg.parR hw).seqR hm).mono ?_
        simp [gateR, wireR]
      have hW : RCB (2 * w + 3) (ltcW w) := RCB.wireR fun x hx => by
        simp only [List.mem_append, List.mem_map, List.mem_range] at hx; omega
      have hl : (ltcA w).1.length = 6 := by simp [ltcA, seqR, parR, gateR, wireR, muxR]
      refine ((hA.parR hW).seqR ih).mono ?_
      simp only [length_parR_1, hl, ltcW, wireR, List.length_nil]
      omega
  refine poly_of_iterRC (s := fun p => seqR (parR (ltcA p.1) (ltcW p.1)) p.2) ?_ (fun _ => rfl) 20
    hR fun j => by rw [length_ltcR_1, length_ltcR_2]; omega
  unfold ltcA ltcW
  have h1 := poly_muxR.comp (const (2, 0, 1) : Poly (fun _ : ℕ × RC => ((2 : ℕ), (0 : ℕ), (1 : ℕ))))
  have h2 : Poly (fun p : ℕ × RC => p.1 + 2) := by fun_prop
  have h3 : ∀ t : ℕ, Poly (fun p : ℕ × RC => gateR t (p.1 + 2) 0) := fun t =>
    poly_gateR.comp ((const t).pair (h2.pair (const 0)))
  have h4 := (poly_rangeMap 2).comp (fst (α := ℕ) (β := RC))
  have h5 : Poly (fun p : ℕ × RC => (List.range p.1).map (· + (p.1 + 3))) :=
    mapFn (f := fun q : (ℕ × RC) × ℕ => q.2 + (q.1.1 + 3)) (by fun_prop) (Poly.range.comp fst)
  have := h3 0
  have := h3 1
  fun_prop

/-! ### Comparison and equality of words -/

/-- The code of `ltG w a b`, with word positions `la`, `lb`. -/
def ltR (w : ℕ) (la lb : List ℕ) : RC := seqR (parR (constR false) (wireR (la ++ lb))) (ltcR w)

/-- **`ltG w a b` is `ltR w (ofFn (ei ∘ a)) (ofFn (ei ∘ b))`.** -/
theorem rep_ltG (w : ℕ) (a b : Fin w → ι) (ei : ι → ℕ) :
    Rep (ltG w a b) ei (fun _ => 0) (ltR w (List.ofFn (ei ∘ a)) (List.ofFn (ei ∘ b))) := by
  unfold ltG
  apply Rep.cast
  have hW : Rep (wire (Sum.elim a b)) ei (Sum.elim Fin.val (fun i => w + i.val))
      (wireR (List.ofFn (ei ∘ a) ++ List.ofFn (ei ∘ b))) := Rep.wire fun z => by
    rcases z with i | i
    · simp [List.getElem?_append_left (by simp : i.val < (List.ofFn (ei ∘ a)).length)]
    · simp
  exact (((rep_constG false ei).par hW).congr (eo' := ltcI w) (by
    funext z; rcases z with _ | i | i <;> simp [ltcI, constR, falseR] <;> omega) rfl).seq
    (rep_ltcG w)

/-- The code of `eqG w a b`. -/
def eqR (w : ℕ) (la lb : List ℕ) : RC :=
  seqR (parR (ltR w la lb) (ltR w lb la)) (seqR (gateR 1 0 (ltR w la lb).2.length) (gateR 2 0 0))

/-- **`eqG w a b` is `eqR w (ofFn (ei ∘ a)) (ofFn (ei ∘ b))`.** -/
theorem rep_eqG (w : ℕ) (a b : Fin w → ι) (ei : ι → ℕ) :
    Rep (eqG w a b) ei (fun _ => 0) (eqR w (List.ofFn (ei ∘ a)) (List.ofFn (ei ∘ b))) := by
  unfold eqG
  apply Rep.cast
  exact ((rep_ltG w a b ei).par (rep_ltG w b a ei)).seq
    ((rep_orG (Sum.inl ()) (Sum.inr ()) _).seq (rep_notG () _))

theorem poly_ltR : Poly (fun p : ℕ × List ℕ × List ℕ => ltR p.1 p.2.1 p.2.2) := by
  unfold ltR
  have := poly_ltcR.comp (fst (α := ℕ) (β := List ℕ × List ℕ))
  fun_prop

theorem poly_eqR : Poly (fun p : ℕ × List ℕ × List ℕ => eqR p.1 p.2.1 p.2.2) := by
  unfold eqR
  have h1 := poly_ltR
  have h2 := poly_ltR.comp (fst.pair ((snd.comp snd).pair (fst.comp snd)) :
    Poly (fun p : ℕ × List ℕ × List ℕ => (p.1, p.2.2, p.2.1)))
  have h3 := poly_gateR.comp ((const 1).pair ((const 0).pair (Poly.length.comp (snd.comp h1))) :
    Poly (fun p : ℕ × List ℕ × List ℕ => (1, 0, (ltR p.1 p.2.1 p.2.2).2.length)))
  fun_prop

/-! ### Word multiplexer and constants -/

theorem rep_muxW (w : ℕ) (s : ι) (a b : Fin w → ι) (ei : ι → ℕ) :
    Rep (muxW w s a b) ei Fin.val (famR fun i => muxR (ei s) (ei (a i)) (ei (b i))) := by
  unfold muxW
  exact (rep_vec1 fun i => rep_muxG s (a i) (b i) ei).cast _

theorem rep_constW (w v : ℕ) (ei : ι → ℕ) :
    Rep (constW (ι := ι) w v) ei Fin.val (famR fun i => constR (toBits w v i)) := by
  unfold constW
  exact (rep_vec1 fun i => rep_constG _ ei).cast _

theorem poly_muxWR : Poly (fun p : (ℕ × ℕ) × List ℕ × List ℕ =>
    famR fun i : Fin p.1.1 => muxR p.1.2 (p.2.1.getD i 0) (p.2.2.getD i 0)) := by
  refine poly_famR (g := fun q : ((ℕ × ℕ) × List ℕ × List ℕ) × ℕ =>
    muxR q.1.1.2 (q.1.2.1.getD q.2 0) (q.1.2.2.getD q.2 0)) ?_ (by fun_prop)
  have h1 := (poly_getD 0).comp ((fst.comp (snd.comp fst)).pair snd :
    Poly (fun q : ((ℕ × ℕ) × List ℕ × List ℕ) × ℕ => (q.1.2.1, q.2)))
  have h2 := (poly_getD 0).comp ((snd.comp (snd.comp fst)).pair snd :
    Poly (fun q : ((ℕ × ℕ) × List ℕ × List ℕ) × ℕ => (q.1.2.2, q.2)))
  exact poly_muxR.comp ((snd.comp (fst.comp fst)).pair (h1.pair h2))

end Circ
end Lemmata.PolyhedralPPAD
