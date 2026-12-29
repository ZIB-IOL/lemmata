module

public import Lemmata.SparseEquilibria.LetterCode
public import Lemmata.SparseEquilibria.FinCodes

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Tensor forcing entries on action codes

Read the two word codes in parallel. Each factor is indexed by the position
of its structural letter in the uniform listing. Keep a single denominator
raised to the fixed string length and subtract the tensor entry from the
corresponding identity entry.
-/

open Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD Lemmata.PolyhedralPPAD.Exact
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax
open Asm Size
open Superstring.BitCode Superstring.BitCode.Poly Ranked Enum NumE
open PDDec AllowE PaperMembership Complexity

def restRanks (s : List ℕ) := (s.drop 1).drop (s[0]?.getD 0)

lemma restRanks_prepend (a b : List ℕ) : restRanks (prependRank a b) = b := by
  simp [restRanks, prependRank]

lemma pfst_prepend (a b : List ℕ) : pfst (prependRank a b) = a := by
  simp [pfst, prependRank]

lemma poly_restRanks : Poly restRanks :=
  Poly.drop.comp ((getDFn 0 Poly.id (const 0)).pair (Poly.drop.comp ((const 1).pair Poly.id)))

def wordPower (a : Word) : ℕ → Word
  | 0 => natW 1
  | k+1 => wmul a (wordPower a k)

def tensorNum (p : Mat × Word) (l : List (List ℕ)) : ℕ → List ℕ → List ℕ → Word
  | 0, _, _ => natW 1
  | k+1, s, t =>
    wmul (imageEntry p (Number.posOf l (pfst s)) (Number.posOf l (pfst t)))
      (tensorNum p l k (restRanks s) (restRanks t))

def forceCode (p : Mat × Word) (l : List (List ℕ)) (k : ℕ) (s t : List ℕ) : Word × Word :=
  let d := wordPower p.2 k
  (wadd (if decide (s = t) then d else zw) (wneg (tensorNum p l k s t)), d)

section Cost
variable {α : Type} [Coded α] {p : α → Mat × Word} {l : α → List (List ℕ)}
  {s t : α → List ℕ}

theorem poly_wordPower {d : α → Word} (hd : Poly d) (k : ℕ) :
    Poly (fun q => wordPower (d q) k) := by
  induction k with
  | zero => exact const (natW 1)
  | succ k ih => exact PDDec.poly_mul hd ih

theorem poly_tensorNum (hp : Poly p) (hl : Poly l) (k : ℕ) (hs : Poly s) (ht : Poly t) :
    Poly (fun q => tensorNum (p q) (l q) k (s q) (t q)) := by
  induction k generalizing s t with
  | zero => exact const (natW 1)
  | succ k ih =>
    exact PDDec.poly_mul (poly_imageEntry hp
      ((Poly.poly_posOf []).comp (hl.pair (pfstFn hs)))
      ((Poly.poly_posOf []).comp (hl.pair (pfstFn ht))))
      (ih (poly_restRanks.comp hs) (poly_restRanks.comp ht))

theorem poly_forceCode (hp : Poly p) (hl : Poly l) (k : ℕ) (hs : Poly s) (ht : Poly t) :
    Poly (fun q => forceCode (p q) (l q) k (s q) (t q)) := by
  have hd := poly_wordPower (snd.comp hp) k
  exact (PDDec.poly_add (Poly.ite (Poly.eq.comp (hs.pair ht)) hd (const zw))
    (PDDec.poly_neg (poly_tensorNum hp hl k hs ht))).pair hd

end Cost

section Correct
variable {Λ : Type} [Fintype Λ] {c : Λ → List ℕ} {l : List (List ℕ)} {p : Mat × Word}
  {K : Submodule ℝ (Λ → ℝ)} {k : ℕ}

def wordRank (c : Λ → List ℕ) (s : Str Λ k) := listEnc (List.ofFn fun i => c (s i))

omit [Fintype Λ] in
lemma wordRank_inj (hc : Function.Injective c) : Function.Injective (wordRank (k := k) c) := by
  intro s t h
  have he := List.ofFn_injective (listEnc_inj (by simp) h)
  exact funext fun i => hc (congrFun he i)

omit [Fintype Λ] in
lemma wordRank_step (s : Str Λ (k+1)) :
    wordRank c s = prependRank (c (s 0)) (wordRank c (Fin.tail s)) := by
  rw [wordRank, List.ofFn_succ]
  rfl

lemma val_wordPower (a : Word) (k : ℕ) : val (wordPower a k) = val a ^ k := by
  induction k with
  | zero => simp [wordPower]
  | succ k ih => rw [wordPower, val_mul, ih, pow_succ']

lemma val_tensorNum (h : Number.Spec c [] l)
    (hp : ∀ i j, (val (imageEntry p (listingIndex c l h i).val (listingIndex c l h j).val) : ℝ)
      = (val p.2 : ℝ) * projEntry K i j) (s t : Str Λ k) :
    (val (tensorNum p l k (wordRank c s) (wordRank c t)) : ℝ) =
      (val p.2 : ℝ) ^ k * ∏ i, projEntry K (s i) (t i) := by
  induction k with
  | zero => simp [tensorNum]
  | succ k ih =>
    rw [tensorNum, wordRank_step s, wordRank_step t, pfst_prepend, pfst_prepend,
      restRanks_prepend, restRanks_prepend, ← listingIndex_val c l h, ← listingIndex_val c l h,
      val_mul, Int.cast_mul, hp, ih, Fin.prod_univ_succ, pow_succ]
    simp only [Fin.tail]
    ring

theorem forceCode_ok (h : Number.Spec c [] l) (hd : 0 < val p.2)
    (hp : ∀ i j, (val (imageEntry p (listingIndex c l h i).val (listingIndex c l h j).val) : ℝ)
      = (val p.2 : ℝ) * projEntry K i j) (s t : Str Λ k) :
    let q := forceCode p l k (wordRank c s) (wordRank c t)
    0 < val q.2 ∧ (val q.1 : ℝ) = (val q.2 : ℝ) * projΨ (tensPow K k) s t := by
  simp only [forceCode, val_wordPower, val_add, val_neg, Int.cast_add, Int.cast_neg,
    Int.cast_pow, val_tensorNum h hp]
  refine ⟨pow_pos hd _, ?_⟩
  rw [projΨ_eq_single_sub, projP_tensPow_col]
  have he : wordRank c s = wordRank c t ↔ s = t := (wordRank_inj h.inj).eq_iff
  change _ = _ * (_ - ∏ i, projEntry K (s i) (t i))
  have hz : PDDec.val zw = 0 := rfl
  by_cases hs : s = t <;> simp [he, hs, val_wordPower, hz, mul_add, sub_eq_add_neg]

end Correct

/-! ### The concrete alphabet and input interface -/

set_option synthInstance.maxSize 4000

variable (H lam : ℕ) (E : FullInput)

def letterCode (i : FinAlph (fullA E) H) :=
  rk ((canonicalLetter H E).symm i)

lemma letterSpec : Number.Spec (letterCode H E) [] ((enumLetter H).f E.encode) := by
  let e := canonicalLetter H E
  refine ⟨Ranked.inj.comp e.symm.injective, (enumLetter H).nodup E, ?_, List.nodup_nil,
    fun _ h => absurd h List.not_mem_nil⟩
  intro c
  rw [(enumLetter H).mem]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨e i, congrArg rk (e.symm_apply_apply i)⟩
  · rintro ⟨i, rfl⟩
    exact ⟨e.symm i, rfl⟩

abbrev HomCoord (A : FullInstance) (H : ℕ) := Option (FVar A H ⊕ FVar A H)

def homOrder : Equiv.Perm (HomCoord (fullA E) H) :=
  Equiv.optionCongr (Equiv.sumCongr (variableOrder H E) (variableOrder H E))

def homCode (x : HomCoord (fullA E) H) := rk (homOrder H E x)

lemma homSpec : Number.Spec (homCode H E) [] ((enumHomVar H).f E.encode) :=
  order_spec (homOrder H E) ((enumHomVar H).nodup E) ((enumHomVar H).mem E)

def homIndex := listingIndex _ _ (homSpec H E)
def letterIndex := listingIndex _ _ (letterSpec H E)

/-- Inputs are the full input code, row count, two dense tables and two action codes. -/
abbrev ForceInput := (List Bool × ℕ × List QEnt × List QEnt) × List ℕ × List ℕ

def runForce (z : ForceInput) : Word × Word :=
  let l := (enumLetter H).f z.1.1
  let m := ((enumHomVar H).f z.1.1).length
  forceCode (letterProject z.1.2.1 m l.length z.1.2.2.1 z.1.2.2.2) l lam z.2.1 z.2.2

theorem poly_runForce : Poly (runForce H lam) := by
  have hl : Poly (fun p : ForceInput => (enumLetter H).f p.1.1) :=
    (enumLetter H).poly.comp (fst.comp fst)
  have hm : Poly (fun p : ForceInput => ((enumHomVar H).f p.1.1).length) :=
    Poly.length.comp ((enumHomVar H).poly.comp (fst.comp fst))
  exact poly_forceCode (poly_letterProject (fst.comp (snd.comp fst)) hm (Poly.length.comp hl)
    (fst.comp (snd.comp (snd.comp fst))) (snd.comp (snd.comp (snd.comp fst))))
    hl lam (fst.comp snd) (snd.comp snd)

/-- Correctness at the concrete forcing matrix. The two tables are the homogeneous
equations and letter map, in the orders enumerated on the input code. -/
theorem runForce_ok {r : ℕ} {xs ys : List QEnt}
    {L : Matrix (Fin r) (Fin (Fintype.card (HomCoord (fullA E) H))) ℚ}
    {B : Matrix (Fin (Fintype.card (FinAlph (fullA E) H)))
      (Fin (Fintype.card (HomCoord (fullA E) H))) ℚ}
    (hx : QTable xs L) (hy : QTable ys B)
    (ht : LetterTables (finLetter (fullA E) H) (homIndex H E) (letterIndex H E) L B)
    (s t : FStr (fullA E) H lam) :
    let q := runForce H lam ((E.encode, r, xs, ys), actionCode H lam E s, actionCode H lam E t)
    0 < val q.2 ∧ (val q.1 : ℝ) = (val q.2 : ℝ) * finΨ (fullA E) H lam s t := by
  have hp := letterProject_ok _ _ _ hx hy ht (satAll_eqSet (finStrict_mem (H := H) (fullPos E)))
  simp only [runForce, ← (homSpec H E).card, ← (letterSpec H E).card]
  exact forceCode_ok (K := (finLetter (fullA E) H).sliceE) (letterSpec H E) hp.1 hp.2 s t

end Lemmata.SparseEquilibria.Exchange
