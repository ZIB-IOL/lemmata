module

public import Lemmata.PolyhedralPPAD.Complexity.WeakCircE

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The door-graph circuit: total gate count

Explicit gate-count bounds for every stage of `doorG` (part E), in `n`, `|n| = Nat.size n`,
`|N| = Nat.size N` and the size of the colour circuit `C.G`:
* `size_colStage_le`: `(n + 1) · (n (n (15|n| + 11) + n + 3 + 5|N|)) + (n + 1) · size C.G`;
* `size_accG_le`, `size_candG_le`, `size_candStage_le`;
* **`size_doorG_le`**: `size (doorG C s) ≤ doorB n N (size C.G)` with
  `doorB n N g = (n + 1) g + qB n |n| |N|`;
* **`size_doorG_poly`**: `size (doorG C s) ≤ (n + 1) · size C.G + K (n + |N| + 1)^4`;
* the same for the gate counts of the two circuits, `doorCirc_succ_gates`, `doorCirc_pred_gates`.

These are statements about the size of the explicit generators; uniform (polynomial-time)
generation of the gate list is a separate statement.
-/

namespace Lemmata.PolyhedralPPAD
namespace WeakCirc

open WeakEOL WeakBits Circ Function

variable {n N : ℕ} {col : (Fin n → ℕ) → ℕ}

/-! ### The colour stage -/

section Colour

variable {ι : Type} (F : FI n N → ι)

lemma size_tG_le (j : ℕ) (i : Fin n) : (tG F j i).size ≤ n * (15 * Nat.size n + 11) + n + 3 := by
  have e : (tG F j i).size = (anyV n (fun p => gIte (p.val < j)
      (eqCG (Nat.size n) (fun t => F (iP p t)) i.val) (constG false))).size := rfl
  have h1 : ∀ p : Fin n, (gIte (p.val < j) (eqCG (Nat.size n) (fun t => F (iP p t)) i.val)
      (constG false)).size ≤ 15 * Nat.size n + 11 := fun p => by
    have := size_gIte_le (p.val < j) (eqCG (Nat.size n) (fun t => F (iP p t)) i.val)
      (constG (ι := ι) false)
    have := size_eqCG_le (Nat.size n) (fun t => F (iP p t)) i.val
    have := size_constG_le (ι := ι) false
    omega
  have h2 := sum_le_mul _ h1
  have h3 := size_anyV_le (fun p : Fin n => gIte (p.val < j)
      (eqCG (Nat.size n) (fun t => F (iP p t)) i.val) (constG (ι := ι) false))
  omega

lemma size_vertW_le (j : ℕ) (i : Fin n) :
    (vertW F j i).size ≤ n * (15 * Nat.size n + 11) + n + 3 + 5 * Nat.size N := by
  have e : (vertW F j i).size = (tG F j i).size + 0 + (incG (Nat.size N)).size := rfl
  rw [e, size_incG]
  have := size_tG_le F j i
  omega

lemma size_colW_le (C : ColCirc n N col) (j : ℕ) :
    (colW F C j).size ≤ n * (n * (15 * Nat.size n + 11) + n + 3 + 5 * Nat.size N) + C.G.size := by
  have e : (colW F C j).size = (vec n (fun i => vertW F j i)).size + C.G.size := rfl
  rw [e, size_vec]
  have := sum_le_mul _ (size_vertW_le F j)
  omega

end Colour

/-- **The colour stage**: `n + 1` copies of the colour circuit and the vertex coordinates. -/
lemma size_colStage_le (C : ColCirc n N col) :
    (colStage C).size ≤ (n + 1) * (n * (n * (15 * Nat.size n + 11) + n + 3 + 5 * Nat.size N)) +
      (n + 1) * C.G.size := by
  have e : (colStage C).size = ∑ j : Fin (n + 1), (colW (id : FI n N → FI n N) C j.val).size := by
    simp only [colStage, size_keep, size_vec]
  rw [e, ← Nat.mul_add]
  exact sum_le_mul _ fun j => size_colW_le id C j.val

/-! ### Acceptance -/

section Accept

variable {ι : Type} (F : FI n N → ι)

lemma size_pairG_le (i j : Fin n) : (pairG F i j).size ≤ 12 * Nat.size n + 9 := by
  unfold pairG
  split
  · have := size_eqG_le (Nat.size n) (fun t => F (iP i t)) (fun t => F (iP j t))
    simp only [Gad.size_cast, size_notB]; omega
  · have := size_constG_le (ι := ι) true
    simp only [Gad.size_cast]; omega

/-- The acceptance bound. -/
def accB (n N : ℕ) : ℕ :=
  (n * (9 * Nat.size n + 3) + n + 3) + (n * (n * (12 * Nat.size n + 9) + n + 3) + n + 3) +
    (9 * Nat.size n + 4) + (n * (33 * Nat.size n + 24 * Nat.size N + 30) + n + 3) + 3

lemma size_accG_le : (accG F).size ≤ accB n N := by
  have h1 := size_allV_le (fun i : Fin n => ltCG (Nat.size n) (fun t => F (iP i t)) n)
  have h1' := sum_le_mul _ (fun i : Fin n => size_ltCG_le (Nat.size n) (fun t => F (iP i t)) n)
  have h2 := size_allV_le (fun i : Fin n => allV n (fun j => pairG F i j))
  have h2' := sum_le_mul (B := n * (12 * Nat.size n + 9) + n + 3) _ (fun i : Fin n =>
    (size_allV_le (fun j => pairG F i j)).trans (by
      have := sum_le_mul _ (fun j => size_pairG_le F i j); omega))
  have h3 := size_gtCG_le (Nat.size n) (fun t => F (iE t)) n
  have h4 := size_allV_le (fun i : Fin n => andB
      (orB (notB (gtCG (Nat.size n) (fun t => F (iE t)) i.val))
        (ltCG (Nat.size N) (fun t => F (iQ i t)) N))
      (orB (gtCG (Nat.size n) (fun t => F (iE t)) i.val)
        (andB (eqCG (Nat.size N) (fun t => F (iQ i t)) N)
          (eqCG (Nat.size n) (fun t => F (iP i t)) i.val))))
  have h4i : ∀ i : Fin n, (andB
      (orB (notB (gtCG (Nat.size n) (fun t => F (iE t)) i.val))
        (ltCG (Nat.size N) (fun t => F (iQ i t)) N))
      (orB (gtCG (Nat.size n) (fun t => F (iE t)) i.val)
        (andB (eqCG (Nat.size N) (fun t => F (iQ i t)) N)
          (eqCG (Nat.size n) (fun t => F (iP i t)) i.val)))).size ≤
        33 * Nat.size n + 24 * Nat.size N + 30 := fun i => by
    have := size_gtCG_le (Nat.size n) (fun t => F (iE t)) i.val
    have := size_ltCG_le (Nat.size N) (fun t => F (iQ i t)) N
    have := size_eqCG_le (Nat.size N) (fun t => F (iQ i t)) N
    have := size_eqCG_le (Nat.size n) (fun t => F (iP i t)) i.val
    simp only [size_andB, size_orB, size_notB]; omega
  have h4' := sum_le_mul _ h4i
  have e : (accG F).size =
      (allV n (fun i => ltCG (Nat.size n) (fun t => F (iP i t)) n)).size +
      (allV n (fun i => allV n (fun j => pairG F i j))).size + 1 +
      ((gtCG (Nat.size n) (fun t => F (iE t)) n).size + 1) + 1 +
      (allV n (fun i => andB
        (orB (notB (gtCG (Nat.size n) (fun t => F (iE t)) i.val))
          (ltCG (Nat.size N) (fun t => F (iQ i t)) N))
        (orB (gtCG (Nat.size n) (fun t => F (iE t)) i.val)
          (andB (eqCG (Nat.size N) (fun t => F (iQ i t)) N)
            (eqCG (Nat.size n) (fun t => F (iP i t)) i.val))))).size + 1 := rfl
  rw [e]
  unfold accB
  omega

end Accept

/-! ### Candidates -/

section Cand

variable {ι : Type} {w : ℕ}

lemma size_iteV {fs : (ι → Bool) → Unit → Bool} {va vb : (ι → Bool) → ℕ} (S : Gad ι Unit fs)
    (A : Gad ι (Fin w) (fun x => toBits w (va x))) (B : Gad ι (Fin w) (fun x => toBits w (vb x))) :
    (iteV S A B).size = S.size + (A.size + B.size) + 4 * w := size_iteW S A B

lemma size_eqV {va vb : (ι → Bool) → ℕ} (A : Gad ι (Fin w) (fun x => toBits w (va x)))
    (B : Gad ι (Fin w) (fun x => toBits w (vb x))) : (eqV A B).size ≤ A.size + B.size + 12 * w + 8 := by
  have e : (eqV A B).size = A.size + B.size +
      (eqG w (fun t => (.inl t : Fin w ⊕ Fin w)) (fun t => .inr t)).size := rfl
  have := size_eqG_le w (fun t => (.inl t : Fin w ⊕ Fin w)) (fun t => .inr t)
  omega

lemma size_ltV {va vb : (ι → Bool) → ℕ} (A : Gad ι (Fin w) (fun x => toBits w (va x)))
    (B : Gad ι (Fin w) (fun x => toBits w (vb x))) : (ltV A B).size ≤ A.size + B.size + 6 * w + 3 := by
  have e : (ltV A B).size = A.size + B.size +
      (ltG w (fun t => (.inl t : Fin w ⊕ Fin w)) (fun t => .inr t)).size := rfl
  have := size_ltG_le w (fun t => (.inl t : Fin w ⊕ Fin w)) (fun t => .inr t)
  omega

variable (F : FI n N → ι) (Cw : Fin (n + 1) → Fin (Nat.size n + 1) → ι)

lemma size_leK_le (k : ℕ) : (leK F k).size ≤ 9 * Nat.size n + 4 := by
  have e : (leK F k).size = (ltCG _ (fun t => F (iE t)) k).size + 1 := rfl
  have := size_ltCG_le (Nat.size n) (fun t => F (iE t)) k
  omega

lemma size_EW_le : (EW F).size ≤ 3 * (Nat.size n + 1) := by
  have e : (EW F).size = (wordV _ (fun t : Fin (Nat.size n + 1) => gDite (t.val < Nat.size n)
      (fun h => inG (F (iE ⟨t.val, h⟩))) (constG false))).size := rfl
  rw [e, size_wordV]
  refine (sum_le_mul (B := 3) _ fun t => ?_).trans (by rw [Nat.mul_comm])
  rw [size_gDite]
  split
  · simp
  · exact size_constG_le _

lemma size_dW_le (k : ℕ) : (dW F k).size ≤ 19 * Nat.size n + 14 := by
  have e : (dW F k).size = (iteV (leK F k) (EW F) (constW _ k)).size := rfl
  rw [e, size_iteV]
  have := size_leK_le F k
  have := size_EW_le F
  have := size_constW_le (ι := ι) (Nat.size n + 1) k
  omega

lemma size_jle_le (k j : ℕ) : (jle F k j).size ≤ 18 * Nat.size n + 15 := by
  have e : (jle F k j).size = (leK F k).size + ((ltCG _ (fun t => F (iE t)) j).size + 1 +
      (constG (ι := ι) (decide (j ≤ k))).size) + 4 := rfl
  have := size_leK_le F k
  have := size_ltCG_le (Nat.size n) (fun t => F (iE t)) j
  have := size_constG_le (ι := ι) (decide (j ≤ k))
  omega

lemma size_labW_le (k : ℕ) (j : Fin (n + 1)) : (labW F Cw k j).size ≤ 44 * Nat.size n + 36 := by
  have e : (labW F Cw k j).size = (gIte (j.val = k) (dW F k)
      (iteV (jle F k j.val) (inV (Cw j)) (constW _ j.val))).size := rfl
  rw [e]
  refine (size_gIte_le _ _ _).trans ?_
  rw [size_iteV]
  have := size_dW_le F k
  have := size_jle_le F k j.val
  have := size_constW_le (ι := ι) (Nat.size n + 1) j.val
  have e2 : (inV (Cw j)).size = 0 := rfl
  omega

/-- The bound for the pairwise-distinctness test. -/
def injB (n : ℕ) : ℕ := (n + 1) * ((n + 1) * (100 * Nat.size n + 96) + (n + 1) + 3) + (n + 1) + 3

lemma size_injG_le (k : ℕ) : (injG F Cw k).size ≤ injB n := by
  have hI : ∀ j j' : Fin (n + 1), (gIte (j < j') (notB (eqV (labW F Cw k j) (labW F Cw k j')))
      (constG true)).size ≤ 100 * Nat.size n + 96 := fun j j' => by
    refine (size_gIte_le _ _ _).trans ?_
    have := size_eqV (labW F Cw k j) (labW F Cw k j')
    have := size_labW_le F Cw k j
    have := size_labW_le F Cw k j'
    have := size_constG_le (ι := ι) true
    simp only [size_notB]; omega
  have hJ : ∀ j : Fin (n + 1), (allV _ (fun j' => gIte (j < j')
      (notB (eqV (labW F Cw k j) (labW F Cw k j'))) (constG true))).size ≤
        (n + 1) * (100 * Nat.size n + 96) + (n + 1) + 3 := fun j =>
    (size_allV_le _).trans (by have := sum_le_mul _ (hI j); omega)
  have e : (injG F Cw k).size = (allV _ (fun j => allV _ (fun j' => gIte (j < j')
      (notB (eqV (labW F Cw k j) (labW F Cw k j'))) (constG true)))).size := rfl
  rw [e]
  refine (size_allV_le _).trans ?_
  have := sum_le_mul _ hJ
  unfold injB; omega

/-- The bound for the label inversion parity. -/
def labParB (n : ℕ) : ℕ := (n + 1) * (n + 1) * (94 * Nat.size n + 85) + 4 * ((n + 1) * (n + 1)) + 3

lemma size_labPar_le (k : ℕ) : (labPar F Cw k).size ≤ labParB n := by
  have hI : ∀ t : Fin ((n + 1) * (n + 1)), (gIte ((pr t).2 < (pr t).1)
      (notB (ltV (labW F Cw k (pr t).2) (labW F Cw k (pr t).1))) (constG false)).size ≤
        94 * Nat.size n + 85 := fun t => by
    refine (size_gIte_le _ _ _).trans ?_
    have := size_ltV (labW F Cw k (pr t).2) (labW F Cw k (pr t).1)
    have := size_labW_le F Cw k (pr t).2
    have := size_labW_le F Cw k (pr t).1
    have := size_constG_le (ι := ι) false
    simp only [size_notB]; omega
  have e : (labPar F Cw k).size = (parV _ (fun t => gIte ((pr t).2 < (pr t).1)
      (notB (ltV (labW F Cw k (pr t).2) (labW F Cw k (pr t).1))) (constG false))).size := rfl
  rw [e]
  refine (size_parV_le _).trans ?_
  have := sum_le_mul _ hI
  unfold labParB; omega

/-- The bound for the inversion parity of `π`. -/
def piParB (n : ℕ) : ℕ := n * n * (6 * Nat.size n + 7) + 4 * (n * n) + 3

lemma size_piPar_le : (piPar F).size ≤ piParB n := by
  have hI : ∀ t : Fin (n * n), (gIte ((pr t).2 < (pr t).1)
      (notB (ltG _ (fun s => F (iP (pr t).2 s)) (fun s => F (iP (pr t).1 s)))) (constG false)).size ≤
        6 * Nat.size n + 7 := fun t => by
    refine (size_gIte_le _ _ _).trans ?_
    have := size_ltG_le (Nat.size n) (fun s => F (iP (pr t).2 s)) (fun s => F (iP (pr t).1 s))
    have := size_constG_le (ι := ι) false
    simp only [size_notB]; omega
  have e : (piPar F).size = (parV _ (fun t : Fin (n * n) => gIte ((pr t).2 < (pr t).1)
      (notB (ltG _ (fun s => F (iP (pr t).2 s)) (fun s => F (iP (pr t).1 s))))
      (constG false))).size := rfl
  rw [e]
  refine (size_parV_le _).trans ?_
  have := sum_le_mul _ hI
  unfold piParB; omega

lemma size_dOdd_le (k : ℕ) : (dOdd F k).size ≤ 9 * Nat.size n + 14 := by
  have e1 : (oddE F).size = (gDite (0 < Nat.size n) (fun h => inG (F (iE ⟨0, h⟩)))
      (constG false)).size := rfl
  have h1 : (oddE F).size ≤ 3 := by
    rw [e1, size_gDite]; split
    · simp
    · exact size_constG_le _
  have e : (dOdd F k).size = (leK F k).size + ((oddE F).size +
      (constG (ι := ι) (decide (Odd k))).size) + 4 := rfl
  have := size_leK_le F k
  have := size_constG_le (ι := ι) (decide (Odd k))
  omega

lemma size_inRG_le (k : ℕ) : (inRG F k).size ≤ 24 * Nat.size n + 16 := by
  have e : (inRG F k).size = (leK F k).size + (gIte (1 ≤ k) (eqCG _ (fun t => F (iE t)) (k - 1))
      (constG false)).size + 1 := rfl
  have := size_gIte_le (1 ≤ k) (eqCG _ (fun t => F (iE t)) (k - 1)) (constG (ι := ι) false)
  have := size_eqCG_le (Nat.size n) (fun t => F (iE t)) (k - 1)
  have := size_constG_le (ι := ι) false
  have := size_leK_le F k
  omega

lemma size_dOK_le (k : ℕ) : (dOK F k).size ≤ 27 * Nat.size n + 27 := by
  have e : (dOK F k).size = (leK F k).size + (((gtCG _ (fun t => F (iE t)) 0).size +
      ((gtCG _ (fun t => F (iE t)) n).size + 1) + 1) +
      (constG (ι := ι) (decide (1 ≤ k ∧ k ≤ n))).size) + 4 := rfl
  have := size_gtCG_le (Nat.size n) (fun t => F (iE t)) 0
  have := size_gtCG_le (Nat.size n) (fun t => F (iE t)) n
  have := size_constG_le (ι := ι) (decide (1 ≤ k ∧ k ≤ n))
  have := size_leK_le F k
  omega

/-- The bound for the sign test. -/
def sgnBd (n : ℕ) : ℕ := 2 * ((9 * Nat.size n + 14) + piParB n + 4 + labParB n + 4) + 1

lemma size_sgnB_le (s : ℤˣ) (k : ℕ) : (sgnB F Cw s k).size ≤ sgnBd n := by
  have e : (sgnB F Cw s k).size = (gIte (s = -1) (xorB (xorB (dOdd F k) (piPar F)) (labPar F Cw k))
      (notB (xorB (xorB (dOdd F k) (piPar F)) (labPar F Cw k)))).size := rfl
  rw [e]
  refine (size_gIte_le _ _ _).trans ?_
  have := size_dOdd_le F k
  have := size_piPar_le F
  have := size_labPar_le F Cw k
  simp only [size_xorB, size_notB]
  unfold sgnBd; omega

/-- The bound for one candidate bit. -/
def candB (n : ℕ) : ℕ :=
  (24 * Nat.size n + 16) + (27 * Nat.size n + 27) + 1 + (injB n + sgnBd n + 1) + 1

lemma size_candG_le (s : ℤˣ) (k : ℕ) : (candG F Cw s k).size ≤ candB n := by
  have e : (candG F Cw s k).size = (inRG F k).size + (dOK F k).size + 1 +
      ((injG F Cw k).size + (sgnB F Cw s k).size + 1) + 1 := rfl
  have := size_inRG_le F k
  have := size_dOK_le F k
  have := size_injG_le F Cw k
  have := size_sgnB_le F Cw s k
  unfold candB; omega

end Cand

/-- **The candidate stage**: `n + 2` candidate bits and the acceptance bit. -/
lemma size_candStage_le (s : ℤˣ) :
    (candStage (n := n) (N := N) s).size ≤ (n + 2) * candB n + accB n N := by
  have e : (candStage (n := n) (N := N) s).size =
      ∑ k : Fin (n + 2), (candG (wF1 (n := n) (N := N)) wC1 s k.val).size +
        (accG (wF1 (n := n) (N := N))).size := by
    simp only [candStage, size_keep, Gad.size_par, size_vec]
  rw [e]
  have := sum_le_mul _ fun k : Fin (n + 2) => size_candG_le (wF1 (n := n) (N := N)) wC1 s k.val
  have := size_accG_le (wF1 (n := n) (N := N))
  omega

/-! ### The whole circuit -/

/-- The colour-stage bound without the colour circuits. -/
def colQ (n N : ℕ) : ℕ := (n + 1) * (n * (n * (15 * Nat.size n + 11) + n + 3 + 5 * Nat.size N))

/-- The gate count of the door circuit apart from the `n + 1` colour circuits. -/
def doorQ (n N : ℕ) : ℕ := width n N + colQ n N + ((n + 2) * candB n + accB n N) +
  ((n + 2) * (rBound n N + 4 * width n N) + 4 * width n N) + width n N

/-- The gate-count bound of the door circuit, for a colour circuit of `g` gates. -/
def doorB (n N g : ℕ) : ℕ := (n + 1) * g + doorQ n N

/-- **Total gate count of the door gadget.** -/
theorem size_doorG_le (C : ColCirc n N col) (s : ℤˣ) :
    (doorG C s).size ≤ doorB n N C.G.size := by
  rw [size_doorG]
  have := size_unshG_le (n := n) (N := N)
  have := size_colStage_le C
  have := size_candStage_le (n := n) (N := N) s
  have := size_selStage_le (n := n) (N := N)
  have := size_outStage_le (n := n) (N := N)
  unfold doorB doorQ colQ
  omega

lemma doorQ_eq : doorQ n N = (Nat.size n + (n * Nat.size N + n * Nat.size n)) + ((n + 1) * (n * (n * (15 * Nat.size n + 11) + n + 3 + 5 * Nat.size N))) + ((n + 2) * ((24 * Nat.size n + 16) + (27 * Nat.size n + 27) + 1 + (((n + 1) * ((n + 1) * (100 * Nat.size n + 96) + (n + 1) + 3) + (n + 1) + 3) + (2 * ((9 * Nat.size n + 14) + (n * n * (6 * Nat.size n + 7) + 4 * (n * n) + 3) + 4 + ((n + 1) * (n + 1) * (94 * Nat.size n + 85) + 4 * ((n + 1) * (n + 1)) + 3) + 4) + 1) + 1) + 1) + ((n * (9 * Nat.size n + 3) + n + 3) + (n * (n * (12 * Nat.size n + 9) + n + 3) + n + 3) + (9 * Nat.size n + 4) + (n * (33 * Nat.size n + 24 * Nat.size N + 30) + n + 3) + 3)) + ((n + 2) * (((n * (15 * Nat.size n + 15 * Nat.size N + 17) + n + 3 + 6 * Nat.size n + n * (15 * Nat.size n + 5 * Nat.size N + 8) + n * (35 * Nat.size n + 11)) + (9 * Nat.size n + 3 + 4 * (Nat.size n + (n * Nat.size N + n * Nat.size n))) + 2 * (3 * Nat.size n + n * (15 * Nat.size n + 15 * Nat.size N + 12))) + 4 * (Nat.size n + (n * Nat.size N + n * Nat.size n))) + 4 * (Nat.size n + (n * Nat.size N + n * Nat.size n))) +
    (Nat.size n + (n * Nat.size N + n * Nat.size n)) := rfl

/-- **The bound is polynomial**: `doorQ n N ≤ 1300 (n + |N| + 2)^4`. -/
theorem doorQ_le : doorQ n N ≤ 1300 * (n + Nat.size N + 2) ^ 4 := by
  set m := n + Nat.size N + 2 with hm
  have ha : Nat.size n ≤ m := by
    have : Nat.size n ≤ n := Nat.size_le.2 (Nat.lt_two_pow_self)
    omega
  have hb : Nat.size N ≤ m := by omega
  have hn : n ≤ m := by omega
  have hn1 : n + 1 ≤ m := by omega
  have hn2 : n + 2 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have hp1 : 1 ≤ m ^ 4 := Nat.one_le_pow _ _ hm1
  have hp2 : m ≤ m ^ 4 := by
    calc m = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ 4 := Nat.pow_le_pow_right hm1 (by norm_num)
  have hp3 : m ^ 2 ≤ m ^ 4 := Nat.pow_le_pow_right hm1 (by norm_num)
  have hp4 : m ^ 3 ≤ m ^ 4 := Nat.pow_le_pow_right hm1 (by norm_num)
  have hW : Nat.size n + (n * Nat.size N + n * Nat.size n) ≤ 3 * m ^ 4 := by
    calc Nat.size n + (n * Nat.size N + n * Nat.size n) ≤ m + (m * m + m * m) := by gcongr
      _ ≤ 3 * m ^ 4 := by ring_nf; nlinarith [hp1, hp2, hp3, hp4]
  have hcol : (n + 1) * (n * (n * (15 * Nat.size n + 11) + n + 3 + 5 * Nat.size N)) ≤ 35 * m ^ 4 := by
    calc (n + 1) * (n * (n * (15 * Nat.size n + 11) + n + 3 + 5 * Nat.size N)) ≤ m * (m * (m * (15 * m + 11) + m + 3 + 5 * m)) := by gcongr
      _ ≤ 35 * m ^ 4 := by ring_nf; nlinarith [hp1, hp2, hp3, hp4]
  have hcand : (n + 2) * ((24 * Nat.size n + 16) + (27 * Nat.size n + 27) + 1 + (((n + 1) * ((n + 1) * (100 * Nat.size n + 96) + (n + 1) + 3) + (n + 1) + 3) + (2 * ((9 * Nat.size n + 14) + (n * n * (6 * Nat.size n + 7) + 4 * (n * n) + 3) + 4 + ((n + 1) * (n + 1) * (94 * Nat.size n + 85) + 4 * ((n + 1) * (n + 1)) + 3) + 4) + 1) + 1) + 1) + ((n * (9 * Nat.size n + 3) + n + 3) + (n * (n * (12 * Nat.size n + 9) + n + 3) + n + 3) + (9 * Nat.size n + 4) + (n * (33 * Nat.size n + 24 * Nat.size N + 30) + n + 3) + 3) ≤ 928 * m ^ 4 := by
    calc (n + 2) * ((24 * Nat.size n + 16) + (27 * Nat.size n + 27) + 1 + (((n + 1) * ((n + 1) * (100 * Nat.size n + 96) + (n + 1) + 3) + (n + 1) + 3) + (2 * ((9 * Nat.size n + 14) + (n * n * (6 * Nat.size n + 7) + 4 * (n * n) + 3) + 4 + ((n + 1) * (n + 1) * (94 * Nat.size n + 85) + 4 * ((n + 1) * (n + 1)) + 3) + 4) + 1) + 1) + 1) + ((n * (9 * Nat.size n + 3) + n + 3) + (n * (n * (12 * Nat.size n + 9) + n + 3) + n + 3) + (9 * Nat.size n + 4) + (n * (33 * Nat.size n + 24 * Nat.size N + 30) + n + 3) + 3) ≤ m * ((24 * m + 16) + (27 * m + 27) + 1 + ((m * (m * (100 * m + 96) + m + 3) + m + 3) + (2 * ((9 * m + 14) + (m * m * (6 * m + 7) + 4 * (m * m) + 3) + 4 + (m * m * (94 * m + 85) + 4 * (m * m) + 3) + 4) + 1) + 1) + 1) + ((m * (9 * m + 3) + m + 3) + (m * (m * (12 * m + 9) + m + 3) + m + 3) + (9 * m + 4) + (m * (33 * m + 24 * m + 30) + m + 3) + 3) := by gcongr
      _ ≤ 928 * m ^ 4 := by ring_nf; nlinarith [hp1, hp2, hp3, hp4]
  have hsel : (n + 2) * (((n * (15 * Nat.size n + 15 * Nat.size N + 17) + n + 3 + 6 * Nat.size n + n * (15 * Nat.size n + 5 * Nat.size N + 8) + n * (35 * Nat.size n + 11)) + (9 * Nat.size n + 3 + 4 * (Nat.size n + (n * Nat.size N + n * Nat.size n))) + 2 * (3 * Nat.size n + n * (15 * Nat.size n + 15 * Nat.size N + 12))) + 4 * (Nat.size n + (n * Nat.size N + n * Nat.size n))) + 4 * (Nat.size n + (n * Nat.size N + n * Nat.size n)) ≤ 269 * m ^ 4 := by
    calc (n + 2) * (((n * (15 * Nat.size n + 15 * Nat.size N + 17) + n + 3 + 6 * Nat.size n + n * (15 * Nat.size n + 5 * Nat.size N + 8) + n * (35 * Nat.size n + 11)) + (9 * Nat.size n + 3 + 4 * (Nat.size n + (n * Nat.size N + n * Nat.size n))) + 2 * (3 * Nat.size n + n * (15 * Nat.size n + 15 * Nat.size N + 12))) + 4 * (Nat.size n + (n * Nat.size N + n * Nat.size n))) + 4 * (Nat.size n + (n * Nat.size N + n * Nat.size n)) ≤ m * (((m * (15 * m + 15 * m + 17) + m + 3 + 6 * m + m * (15 * m + 5 * m + 8) + m * (35 * m + 11)) + (9 * m + 3 + 4 * (m + (m * m + m * m))) + 2 * (3 * m + m * (15 * m + 15 * m + 12))) + 4 * (m + (m * m + m * m))) + 4 * (m + (m * m + m * m)) := by gcongr
      _ ≤ 269 * m ^ 4 := by ring_nf; nlinarith [hp1, hp2, hp3, hp4]
  rw [doorQ_eq]
  omega

/-- **The door gadget has `(n + 1) · size C.G + O((n + |N|)^4)` gates.** -/
theorem size_doorG_poly (C : ColCirc n N col) (s : ℤˣ) :
    (doorG C s).size ≤ (n + 1) * C.G.size + 1300 * (n + Nat.size N + 2) ^ 4 := by
  have h1 := size_doorG_le C s
  have h2 := doorQ_le (n := n) (N := N)
  unfold doorB at h1
  omega

/-- Gate count of the door circuit for sign `s`. -/
theorem doorCirc_gates (hn : 0 < n) (C : ColCirc n N col) (s : ℤˣ) :
    (doorCirc hn C s).gateCount ≤ (n + 1) * C.G.size + 1300 * (n + Nat.size N + 2) ^ 4 := by
  rw [doorCirc, gateCount_toCircuit]
  exact size_doorG_poly C s

/-- **Gate count of the successor circuit.** -/
theorem doorCirc_succ_gates (hn : 0 < n) (C : ColCirc n N col) :
    (doorCirc hn C (-1)).gateCount ≤ (n + 1) * C.G.size + 1300 * (n + Nat.size N + 2) ^ 4 :=
  doorCirc_gates hn C _

/-- **Gate count of the predecessor circuit.** -/
theorem doorCirc_pred_gates (hn : 0 < n) (C : ColCirc n N col) :
    (doorCirc hn C 1).gateCount ≤ (n + 1) * C.G.size + 1300 * (n + Nat.size N + 2) ^ 4 :=
  doorCirc_gates hn C _

/-- The exact bound for both circuits. -/
theorem doorCirc_gates_le (hn : 0 < n) (C : ColCirc n N col) (s : ℤˣ) :
    (doorCirc hn C s).gateCount ≤ doorB n N C.G.size := by
  rw [doorCirc, gateCount_toCircuit]
  exact size_doorG_le C s

end WeakCirc
end Lemmata.PolyhedralPPAD
