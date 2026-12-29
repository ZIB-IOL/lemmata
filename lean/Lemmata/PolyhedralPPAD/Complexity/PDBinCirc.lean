module

public import Lemmata.PolyhedralPPAD.Complexity.PDUniform

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Binary data, part 1: the universal affine sign circuit

Comparison terms from binary words: `digitTerms` (one shifted word per set bit, source `0` the
constant one; `digitTerms_sum`, `digitTerms_fit`), the two sides of a signed word (`terms`,
`terms_sum`, `cmp`, **`sum_exact`**: no overflow). For a matrix `A` of signed binary words and an
exponent `e`, `Signs A e G` says that the sign forms of `A` decide the colour tests of the field
`G` on `{0..2^e}^d`; **`aff_col_ok`**, the colour circuit **`affCirc`** (`ColCirc d (2^e)
(sCol G (2^e))`), its relocatable code `affCode d e A` (**`rep_aff`**) and **`poly_affCode`**.
Coefficients are binary (one shifted word per set bit), not repeated in unary.
-/

namespace Lemmata.PolyhedralPPAD.PDBin

open Superstring.BitCode Superstring.BitCode.Poly PDDec WeakBits WeakEOL WeakCirc Circ
open Complexity (bv QEnt qval)
open PDColour PDRepair Repair PDScales
open PDCirc (blk sum_blk mem_blk tval_lt sum_lt_pow wval_eq lsum_fin blkFn)

variable {α : Type} [Coded α] {d w n m : ℕ}



/-! Each set bit contributes a single shifted word. Source zero is the constant one. -/

def digitTerms (source : ℕ) (bits : List Bool) : List Term :=
  blk bits.length (fun k => if bits[k]?.getD false then [(source,k)] else [])

lemma weighted (u : ℕ) (bits : List Bool) :
    (∑ k ∈ Finset.range bits.length, if bits[k]?.getD false then u * 2 ^ k else 0) =
      u * bv bits := by
  induction bits with
  | nil => simp
  | cons b bs ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      pow_zero, mul_one, Complexity.bv_cons, pow_succ]
    have he (k : ℕ) :
        (if bs[k]?.getD false then u * (2 ^ k * 2) else 0) =
          (if bs[k]?.getD false then u * 2 ^ k else 0) * 2 := by
      split <;> simp [mul_assoc]
    simp_rw [he]
    rw [← Finset.sum_mul, ih]
    cases b <;> simp <;> ring

lemma digitTerms_sum (x : Fin d × Fin w → Bool) (source : ℕ) (bs : List Bool) :
    ((digitTerms source bs).map (tval x)).sum =
      (if source = 0 then 1 else wval x (source-1)) * bv bs := by
  rw [digitTerms, sum_blk, ← weighted]
  refine Finset.sum_congr rfl fun k _ => ?_
  split <;> simp [tval]

lemma digitTerms_fit {source : ℕ} {bs : List Bool} {q : Term} (hq : q ∈ digitTerms source bs) :
    q.2 < bs.length := by
  obtain ⟨k,hk,h⟩ := mem_blk hq
  split at h
  · have eq := List.mem_singleton.mp h
    rw [eq]; exact hk
  · contradiction

@[fun_prop] theorem poly_digits {i : α → ℕ} {bs : α → List Bool} (hi : Poly i) (hb : Poly bs) :
    Poly (fun q => digitTerms (i q) (bs q)) := by
  refine blkFn (g := fun a k => if (bs a)[k]?.getD false then [(i a,k)] else []) ?_
    (Poly.length.comp hb)
  fun_prop

def side (x : PDDec.Word) (b : Bool) : List Bool := if b then x.1 else x.2
def terms (d : ℕ) (A : Mat) (b : Bool) (i : ℕ) : List Term :=
  blk d (fun j => digitTerms (j+1) (side (entry A i j) b)) ++
    digitTerms 0 (side (entry A i d) b)
def room (d w : ℕ) (A : Mat) (i : ℕ) : ℕ :=
  (terms d A true i).length + (terms d A false i).length + (w + bitSize A)

def form (A : Mat) (v : Fin d → ℕ) (i : Fin d) : ℤ :=
  (∑ j : Fin d, (v j : ℤ) * PDDec.val (entry A i.val j.val)) + PDDec.val (entry A i.val d)

lemma terms_sum (x : Fin d × Fin w → Bool) (A : Mat) (b : Bool) (i : Fin d) :
    ((terms d A b i.val).map (tval x)).sum =
      (∑ j : Fin d, ofBits (fun t => x (j,t)) * bv (side (entry A i.val j.val) b)) +
        bv (side (entry A i.val d) b) := by
  rw [terms, List.map_append, List.sum_append, sum_blk, lsum_fin, digitTerms_sum]
  simp only [ite_true, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [digitTerms_sum]
  simp [wval_eq]

lemma cmp (x : Fin d × Fin w → Bool) (A : Mat) (i : Fin d) :
    ((terms d A false i.val).map (tval x)).sum < ((terms d A true i.val).map (tval x)).sum ↔
      0 < form A (fun j => ofBits (fun t => x (j,t))) i := by
  rw [terms_sum, terms_sum]
  rw [← Int.ofNat_lt]
  simp only [form, PDDec.val, side, Bool.false_eq_true, ↓reduceIte, mul_sub, Finset.sum_sub_distrib]
  push_cast
  omega

lemma shift_le {A : Mat} {i : ℕ} {b : Bool} {q : Term} (hq : q ∈ terms d A b i) :
    q.2 ≤ bitSize A := by
  have he (j : ℕ) : (side (entry A i j) b).length ≤ bitSize A := by
    have := fits_size A i j
    unfold PDDec.width at this
    unfold side
    split <;> omega
  rcases List.mem_append.mp hq with h | h
  · obtain ⟨k,_,hk⟩ := mem_blk h
    exact (digitTerms_fit hk).le.trans (he k)
  · exact (digitTerms_fit h).le.trans (he d)

theorem sum_exact (x : Fin d × Fin w → Bool) (A : Mat) (i : ℕ) (b : Bool) (hw : 1 ≤ w) :
    ofBits (sumF (room d w A i) (terms d A b i) x (terms d A b i).length) =
      ((terms d A b i).map (tval x)).sum := by
  apply ofBits_sumF_all _ hw
  · intro q hq
    have := shift_le hq
    unfold room; omega
  · refine lt_of_lt_of_le (sum_lt_pow (tval x) (E := w + bitSize A) _ fun q hq => ?_)
      (Nat.pow_le_pow_right (by omega) (by unfold room; cases b <;> omega))
    exact (tval_lt x hw q).trans_le (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_left (shift_le hq) _))


/-! Universal affine sign circuit. -/

variable {G : (Fin d → ℝ) → Fin d → ℝ} {e : ℕ} {A : Mat}

def Signs (A : Mat) (e : ℕ) (G : (Fin d → ℝ) → Fin d → ℝ) : Prop :=
  ∀ (v : Fin d → ℕ) (i : Fin d), 0 < form A v i ↔ 0 < G (sc (2^e) v) i

lemma bad_iff (hs : Signs A e G) (hw : w = e+1)
    (x : Fin d × Fin w → Bool) (hx : ∀ i, ofBits (fun t => x (i,t)) ≤ 2 ^ e) (j : Fin d) :
    badF (room d w A j.val) (terms d A true j.val) (terms d A false j.val)
        ⟨w - 1, by omega⟩ x j = true ↔
      SBad G (2^e) (fun i => ofBits (fun t => x (i,t))) j := by
  have hw1 : 1 ≤ w := by omega
  have hz : (¬ ∃ t : Fin w, x (j,t) = true) ↔ ofBits (fun t => x (j,t)) = 0 := by
    rw [ofBits_eq_zero_iff]; simp
  have ht : x (j, ⟨w-1, by omega⟩) = false ↔ ofBits (fun t => x (j,t)) < 2 ^ e := by
    have he : w-1 = e := by omega
    have := lt_top_iff (by omega : 0 < w) (fun t => x (j,t)) (by rw [he]; exact hx j)
    rw [this.symm.trans (by rw [he])]
  rw [SBad, ← hs, ← cmp x A j, ← sum_exact x A j.val false hw1, ← sum_exact x A j.val true hw1,
    ← hz, ← ht]
  simp [badF]

theorem aff_col_ok (hs : Signs A e G) (K : ℕ) (hw : w = e+1) (hK : d < 2 ^ K)
    (x : Fin d × Fin w → Bool) (hx : ∀ i, ofBits (fun t => x (i,t)) ≤ 2 ^ e) :
    ofBits (colF K (room d w A) (terms d A true) (terms d A false) ⟨w-1,by omega⟩ x) =
      sCol G (2 ^ e) (fun j => ofBits (fun t => x (j,t))) := by
  have hN : 0 < 2 ^ e := by positivity
  have hb := bad_iff hs hw x hx
  unfold colF
  by_cases hex : ∃ j, SBad G (2 ^ e)
      (fun j => ofBits (fun t => x (j, t))) j
  · classical
    let F := Finset.univ.filter fun j => SBad G (2 ^ e) (fun j => ofBits (fun t => x (j, t))) j
    have hne : F.Nonempty := by
      obtain ⟨j, hj⟩ := hex; exact ⟨j, by simp [F, hj]⟩
    set j0 := F.min' hne with hj0
    have hP : SBad G (2 ^ e)
        (fun j => ofBits (fun t => x (j, t))) j0 := by
      have := F.min'_mem hne; simpa [F] using this
    have hmin : ∀ j' < j0, ¬ SBad G
        (2 ^ e) (fun j => ofBits (fun t => x (j, t))) j' := by
      intro j' hj' hP'
      have := F.min'_le j' (by simp [F, hP'])
      exact absurd hj' (not_lt.mpr this)
    rw [(sCol_eq_succ_iff hN _ j0).mpr ⟨hP, hmin⟩]
    refine ofBits_selF_succ hK ((hb j0).mpr hP) fun c' hc' => ?_
    rw [Bool.eq_false_iff]
    intro hc''
    exact hmin c' (Fin.lt_def.mpr hc') ((hb c').mp hc'')
  · simp only [not_exists] at hex
    rw [(sCol_eq_zero_iff hN _).mpr hex]
    refine ofBits_selF_zero K fun j => ?_
    rw [Bool.eq_false_iff]
    intro hj
    exact hex j ((hb j).mp hj)

def affCirc (hs : Signs A e G) : ColCirc d (2^e) (sCol G (2^e)) where
  g := colF (PDCirc.colK d) (room d (Nat.size (2^e)) A) (terms d A true) (terms d A false)
    ⟨Nat.size (2^e)-1, by have := PDCirc.size_pow_pos e; omega⟩
  G := colG _ _ _ _ _ _ _
  spec x hx := aff_col_ok hs (PDCirc.colK d) Nat.size_pow (PDCirc.lt_colK _) x hx

def affCode (d e : ℕ) (A : Mat) : RC :=
  colR d (e+1) (PDCirc.colK d) (room d (e+1) A) (terms d A true) (terms d A false) e

theorem rep_aff (hs : Signs A e G) :
    Circ.Rep (affCirc hs).G (fun p => p.1.val * Nat.size (2^e) + p.2.val) Fin.val
      (affCode d e A) := by
  have hr := rep_colG d (Nat.size (2^e)) (PDCirc.colK d) (room d (Nat.size (2^e)) A)
    (terms d A true) (terms d A false) ⟨Nat.size (2^e)-1, by have := PDCirc.size_pow_pos e; omega⟩
  refine hr.congr rfl ?_
  simp only [affCode, Nat.size_pow, Nat.add_sub_cancel]


@[fun_prop] theorem poly_side {x : α → PDDec.Word} {b : α → Bool}
    (hx : Poly x) (hb : Poly b) : Poly (fun q => side (x q) (b q)) := by
  unfold side; fun_prop

@[fun_prop] theorem poly_terms {d i : α → ℕ} {A : α → Mat} {b : α → Bool}
    (hd : Poly d) (hA : Poly A) (hb : Poly b) (hi : Poly i) :
    Poly (fun q => terms (d q) (A q) (b q) (i q)) := by
  have hc := blkFn (K := d) (g := fun a j => digitTerms (j+1) (side (entry (A a) (i a) j) (b a)))
    (by fun_prop) hd
  exact Poly.append.comp (hc.pair (poly_digits (const 0) (poly_side (poly_entry hA hi hd) hb)))

@[fun_prop] theorem poly_room {d w i : α → ℕ} {A : α → Mat}
    (hd : Poly d) (hw : Poly w) (hA : Poly A) (hi : Poly i) :
    Poly (fun q => room (d q) (w q) (A q) (i q)) := by
  have hh : Poly (fun q => bitSize (A q)) := Poly.size.comp hA
  unfold room
  fun_prop


theorem poly_family {d w k t : α → ℕ} {W : α → ℕ → ℕ} {L R : α → ℕ → List Term}
    (hd : Poly d) (hk : Poly k)
    (hi : Poly (fun q : α × ℕ => (((d q.1, w q.1, W q.1 q.2),
      (L q.1 q.2, R q.1 q.2)), t q.1, q.2))) :
    Poly (fun q => colR (d q) (w q) (k q) (W q) (L q) (R q) (t q)) := by
  have hb := PDCirc.poly_badR.comp hi
  simp only [Function.comp_def] at hb
  have hf := famRFn (K := d)
    (g := fun q j => badR (d q) (w q) (W q j) (L q j) (R q j) (t q) j) hb hd
  have hs := poly_selR.comp (hd.pair hk)
  simp only [Function.comp_def] at hs
  exact poly_seqR.comp (hf.pair hs)

theorem poly_item : Poly (fun q : (ℕ × ℕ × Mat) × ℕ =>
    (((q.1.1, q.1.2.1+1, room q.1.1 (q.1.2.1+1) q.1.2.2 q.2),
      (terms q.1.1 q.1.2.2 true q.2, terms q.1.1 q.1.2.2 false q.2)), q.1.2.1, q.2)) := by
  fun_prop

set_option maxHeartbeats 1600000 in
theorem poly_affCode : Poly (fun q : ℕ × ℕ × Mat => affCode q.1 q.2.1 q.2.2) := by
  have hd : Poly (fun q : ℕ × ℕ × Mat => q.1) := fst
  have hk : Poly (fun q : ℕ × ℕ × Mat => PDCirc.colK q.1) :=
    Poly.succ.comp (Circ.poly_size.comp hd)
  unfold affCode
  exact poly_family (d := fun q : ℕ × ℕ × Mat => q.1) (k := fun q => PDCirc.colK q.1) (w := fun q => q.2.1+1) (t := fun q => q.2.1)
    (W := fun q => room q.1 (q.2.1+1) q.2.2)
    (L := fun q => terms q.1 q.2.2 true) (R := fun q => terms q.1 q.2.2 false) hd hk poly_item

@[fun_prop] theorem poly_aff {d e : α → ℕ} {A : α → Mat}
    (hd : Poly d) (he : Poly e) (hA : Poly A) :
    Poly (fun q => affCode (d q) (e q) (A q)) := poly_affCode.comp (hd.pair (he.pair hA))

end Lemmata.PolyhedralPPAD.PDBin
