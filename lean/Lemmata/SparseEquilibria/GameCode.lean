module

public import Lemmata.SparseEquilibria.PayCode
public import Lemmata.SparseEquilibria.FinSearch

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# From homogeneous data to the serialized finite game

Given the full input code, two dense homogeneous tables and the interaction
scale, the program computes both payoff tables. It outputs ordinary signed
binary fractions. The decoder's final search uses the same fixed history list.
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
open PDDec

/-- Number of equation rows, row and letter tables, and the scalar ε D̄. -/
abbrev LetterData := ℕ × List QEnt × List QEnt × FractionCode

variable (H lam : ℕ) (E : FullInput)

def DataSpec (d : LetterData) : Prop :=
  (∃ (L : Matrix (Fin d.1) (Fin (Fintype.card (HomCoord (fullA E) H))) ℚ)
      (B : Matrix (Fin (Fintype.card (FinAlph (fullA E) H)))
        (Fin (Fintype.card (HomCoord (fullA E) H))) ℚ),
    QTable d.2.1 L ∧ QTable d.2.2.1 B ∧
    LetterTables (finLetter (fullA E) H) (homIndex H E) (letterIndex H E) L B) ∧
  Represents d.2.2.2 (finEps (fullA E) H lam * finDbar (fullA E) H)

def combinePay (col : Bool) (p d q : FractionCode) : FractionCode :=
  codeTimes (codePlus (codePlus (if col then codeMinus p else p)
    (codeMinus (codeTimes d q))) (natW 2, natW 1)) (natW 1, natW 4)

lemma combinePay_ok {p d q : FractionCode} {x y z : ℝ} (col : Bool) (hp : Represents p x)
    (hd : Represents d y) (hq : Represents q z) :
    Represents (combinePay col p d q) (((if col then -x else x) - y*z + 2) / 4) := by
  have ht : Represents (natW 2, natW 1) 2 := by norm_num [Represents]
  have hf : Represents (natW 1, natW 4) (1/4) := by norm_num [Represents]
  have hs : Represents (if col then codeMinus p else p) (if col then -x else x) := by
    split
    · exact hp.neg
    · exact hp
  rw [sub_eq_add_neg, div_eq_mul_one_div]
  exact ((hs.add (hd.mul hq).neg).add ht).mul hf

def payEntry (col : Bool) (d : LetterData) (z : PayInput) : QEnt :=
  let p := runForce H lam ((z.1, d.1, d.2.1, d.2.2.1), z.2)
  let q := (pairCount H lam col z, natW (lam * lam))
  let a := combinePay col p d.2.2.2 q
  fracW a.1 a.2

def gameFrom (z : List Bool × LetterData) : SparseVI.Game :=
  writeGame H lam (payEntry H lam false z.2) (payEntry H lam true z.2) z.1

section Cost
variable {α : Type} [Coded α]

theorem poly_combinePay (col : Bool) {p d q : α → FractionCode} (hp : Poly p)
    (hd : Poly d) (hq : Poly q) : Poly (fun a => combinePay col (p a) (d a) (q a)) := by
  unfold combinePay
  exact poly_codeTimes (poly_codePlus (poly_codePlus (Poly.ite (const col) (poly_codeMinus hp) hp)
    (poly_codeMinus (poly_codeTimes hd hq))) (const _)) (const _)

theorem poly_payEntry (col : Bool) {d : α → LetterData} {z : α → PayInput} (hd : Poly d)
    (hz : Poly z) : Poly (fun a => payEntry H lam col (d a) (z a)) := by
  have hp := (poly_runForce H lam).comp (((fst.comp hz).pair ((fst.comp hd).pair
    ((fst.comp (snd.comp hd)).pair (fst.comp (snd.comp (snd.comp hd)))))).pair (snd.comp hz))
  have hq := ((poly_pairCount H lam col).comp hz).pair (const (natW (lam*lam)))
  have ht := poly_combinePay col hp (snd.comp (snd.comp (snd.comp hd))) hq
  exact poly_fracW (fst.comp ht) (snd.comp ht)

theorem poly_gameFrom : Poly (gameFrom H lam) := by
  have hn : Poly (fun z : List Bool × LetterData => actionCount H lam z.1) :=
    (poly_actionCount H lam).comp fst
  have ht (col : Bool) : Poly (fun z : List Bool × LetterData =>
      writePay H lam (payEntry H lam col z.2) z.1) := by
    unfold writePay
    apply SparseVI.poly_bytes2 hn hn
    have hl : Poly (fun z : ((List Bool × LetterData) × ℕ) × ℕ => z.1.1.1) :=
      fst.comp (fst.comp fst)
    exact poly_payEntry H lam col (snd.comp (fst.comp fst)) (hl.pair
      (((poly_actionAt H lam).comp (hl.pair (snd.comp fst))).pair
        ((poly_actionAt H lam).comp (hl.pair snd))))
  exact hn.pair ((ht false).pair (ht true))

end Cost

variable {H lam E} {d : LetterData}

theorem DataSpec.entry (hd : DataSpec H lam E d) (hl : 0 < lam) (col : Bool) :
    EntrySpec E (payEntry H lam col d)
      (if col then finB01 (fullA E) H lam else finA01 (fullA E) H lam) := by
  intro s t
  obtain ⟨L, B, hx, hy, ht⟩ := hd.1
  let z : PayInput := (E.encode, actionCode H lam E s, actionCode H lam E t)
  let p := runForce H lam ((z.1, d.1, d.2.1, d.2.2.1), z.2)
  obtain ⟨hp, he⟩ := runForce_ok H lam E hx hy ht s t
  have hf : Represents p (finΨ (fullA E) H lam s t) := by
    refine ⟨hp, (div_eq_iff (by exact_mod_cast hp.ne' : (val p.2 : ℝ) ≠ 0)).mpr ?_⟩
    exact he.trans (mul_comm _ _)
  have hg : Represents (pairCount H lam col z, natW (lam * lam)) (interaction E col s t) := by
    simp only [Represents, val_natW, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    exact ⟨by positivity, pairCount_eq E col s t⟩
  have hv := combinePay_ok col hf hd.2 hg
  cases col
  · have h : Represents (combinePay false p d.2.2.2
        (pairCount H lam false z, natW (lam * lam))) (finA01 (fullA E) H lam s t) := by
      simpa only [interaction, Bool.false_eq_true, ↓reduceIte, mul_assoc, finA01, resc, finGA, finG1]
        using hv
    exact h.pack (finA01_mem (fullPos E) hl s t).1
  · have h : Represents (combinePay true p d.2.2.2
        (pairCount H lam true z, natW (lam * lam))) (finB01 (fullA E) H lam s t) := by
      simpa only [interaction, ↓reduceIte, mul_assoc, finB01, resc, finGB, finG2] using hv
    exact h.pack (finB01_mem (fullPos E) hl s t).1

theorem gameFrom_ok (hd : DataSpec H lam E d) (hl : 0 < lam) :
    SparseVI.GameOK (gameFrom H lam (E.encode, d))
      (numberedA (actionIndex H lam E) (fullPos E))
      (numberedB (actionIndex H lam E) (fullPos E)) :=
  writeGame_ok E hl (hd.entry hl false) (hd.entry hl true)

/-- The constructor after the homogeneous tables, and the search after candidate
evaluation, for the same fixed parameters and the actual output bit length. -/
theorem gameFrom_sound {T : ℕ} (hT : 0 < T) :
    ∃ H lam c : ℕ, 0 < H ∧ 0 < lam ∧ 0 < c ∧ Poly (gameFrom H lam) ∧
      ∀ E : EndOfLine, ∀ d : LetterData, DataSpec H lam E d →
      let g := gameFrom H lam (E.encode, d)
      let A := numberedA (actionIndex H lam E) (instF_pos E)
      let B := numberedB (actionIndex H lam E) (instF_pos E)
      SparseVI.GameOK g A B ∧
        ∀ w : SparseVI.Law (finN (instF E) H lam), SparseVI.CCE A B w (SparseVI.target c g) →
        w.rank ≤ T → ∀ (point : HistoryInput → List QEnt) (xs : List QEnt),
        PointSpec (H := H) (lam := lam) E point xs (SparseVI.colMarg w) →
        ∃ v, E.IsSolution v ∧ runSearch H point (E.encode, xs) = List.ofFn v := by
  obtain ⟨H, lam, c, hH, hl, hc, h⟩ := numbered_sound hT
  refine ⟨H, lam, c, hH, hl, hc, poly_gameFrom H lam, fun E d hd =>
    ⟨gameFrom_ok hd hl, fun w hw hr point xs hp => ?_⟩⟩
  exact ⟨_, h E _ (gameFrom_ok hd hl).1 w hw hr, runSearch_eq E hp⟩

end Lemmata.SparseEquilibria.Exchange
