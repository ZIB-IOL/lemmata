module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.LowerInstance

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
Exact gradient evaluation on binary rational queries. A coordinate of the result
is a signed word (difference of two binary integers) over a positive binary
denominator. All operations on fractions have constant depth per coordinate.
-/

noncomputable section
namespace Lemmata.PolyhedralPPAD.Performative.Lower
open Superstring.BitCode Superstring.BitCode.Poly Complexity OutE MinMax
open PDDec (Word wmul wadd wneg val val_neg)

/-- Array of `M'`, using zero for no source and `j+1` for coordinate `j`. -/
def wires (I : Code) : List ℕ := sources I ++ [0, I.1.2.1 + 1]

def addr {n : ℕ} : Fin n ⊕ Fin 2 → ℕ
  | .inl i => i.val
  | .inr j => n + j.val

variable {n : ℕ}

lemma addr_lt (i : Fin n ⊕ Fin 2) : addr i < n + 2 := by
  cases i <;> simp [addr] <;> omega

theorem wires_ok {I : Code} {M : Matching (Fin n)} (hd : I.1.2.1 = n)
    (hs : SrcOK (sources I) M) (i : Fin n ⊕ Fin 2) :
    (wires I).getD (addr i) 0 = (((ext M).src i).map (fun j => addr j + 1)).getD 0 := by
  cases i with
  | inl i =>
    have hi : i.val < (sources I).length := by rw [hs.len]; exact i.isLt
    have e := hs.src i
    rw [List.getD_eq_getElem?_getD] at e
    rw [wires, addr, List.getD_eq_getElem?_getD, List.getElem?_append_left hi, e]
    simp only [ext, extSrc]
    cases M.src i <;> rfl
  | inr j =>
    fin_cases j <;> simp [wires, List.getD_eq_getElem?_getD, addr, hs.len, hd, ext, extSrc]

def wordQ (q : QEnt) : WQ :=
  (if q.1.1 then ([], q.1.2) else (q.1.2, []), q.2)

def diffQ (x y : WQ) : WQ :=
  (wadd (wmul x.1 (y.2, [])) (wneg (wmul y.1 (x.2, []))), mulB x.2 y.2)

def prodQ (x y : WQ) : WQ := (wmul x.1 y.1, mulB x.2 y.2)

def Represents (q : WQ) (v : ℝ) : Prop := 0 < bv q.2 ∧ wq q = v

lemma word_ok {q : QEnt} (h : 0 < bv q.2) : Represents (wordQ q) (qval q) := by
  refine ⟨h, ?_⟩
  simp only [wq, wordQ, qval]
  split <;> simp [PDDec.val]

lemma diff_ok {x y : WQ} {a b : ℝ} (hx : Represents x a) (hy : Represents y b) :
    Represents (diffQ x y) (a - b) := by
  obtain ⟨hx, rfl⟩ := hx
  obtain ⟨hy, rfl⟩ := hy
  have he (z : List Bool) : val (z, []) = bv z := by simp [PDDec.val]
  unfold Represents diffQ wq
  simp only [bv_mulB, PDDec.val_add, val_neg, PDDec.val_mul, he]
  refine ⟨Nat.mul_pos hx hy, ?_⟩
  push_cast
  field_simp
  ring

lemma prod_ok {x y : WQ} {a b : ℝ} (hx : Represents x a) (hy : Represents y b) :
    Represents (prodQ x y) (a * b) := by
  obtain ⟨hx, rfl⟩ := hx
  obtain ⟨hy, rfl⟩ := hy
  unfold Represents prodQ wq
  simp only [bv_mulB, PDDec.val_mul]
  refine ⟨Nat.mul_pos hx hy, ?_⟩
  push_cast
  rw [div_mul_div_comm]

def readQ (xs : List QEnt) (j : ℕ) := wordQ (xs.getD j (qOfRat 0))

def matched (r : ℕ) (xs : List QEnt) : WQ :=
  if r = 0 then wz else readQ xs (r - 1)

def component (I : Code) (xs us : List QEnt) (j : ℕ) : WQ :=
  prodQ (wordQ I.2.1.2.2)
    (diffQ (diffQ (readQ us j) (readQ xs j))
      (prodQ (wordQ I.2.1.2.1) (matched ((wires I).getD j 0) xs)))

abbrev Query := Code × List QEnt × List QEnt

def evaluate (z : Query) : List WQ :=
  (List.range (z.1.1.2.1 + 2)).map (component z.1 z.2.1 z.2.2)

theorem poly_wires : Poly wires := by unfold wires sources; fun_prop

section PolyOps
variable {α : Type} [Coded α]

@[fun_prop] lemma poly_wordQ {f : α → QEnt} (hf : Poly f) : Poly (fun z => wordQ (f z)) := by
  unfold wordQ; fun_prop

@[fun_prop] lemma poly_diffQ {f g : α → WQ} (hf : Poly f) (hg : Poly g) :
    Poly (fun z => diffQ (f z) (g z)) := by unfold diffQ; fun_prop

@[fun_prop] lemma poly_prodQ {f g : α → WQ} (hf : Poly f) (hg : Poly g) :
    Poly (fun z => prodQ (f z) (g z)) := by unfold prodQ; fun_prop

end PolyOps

theorem poly_evaluate : Poly evaluate := by
  have hw := poly_wires
  have hf : Poly (fun z : Query × ℕ => component z.1.1 z.1.2.1 z.1.2.2 z.2) := by
    unfold component matched readQ
    fun_prop
  exact mapFn hf (by fun_prop)

lemma read_ok {xs : List QEnt} (hx : RatW (n + 2) xs) (i : Fin n ⊕ Fin 2) :
    Represents (readQ xs (addr i)) (point n xs i) := by
  have hl : addr i < xs.length := by rw [hx.1]; exact addr_lt i
  have he : point n xs i = (qval (Complexity.entry xs (addr i)) : ℝ) := by
    cases i <;> simp [point, Asm.ptOf, Complexity.entry, addr]
  rw [he, readQ, List.getD_eq_getElem _ _ hl, Complexity.entry, List.getElem?_eq_getElem hl]
  exact word_ok (hx.2 _ (List.getElem_mem hl))

theorem evaluate_ok {I : Code} {M : Matching (Fin n)} (hd : I.1.2.1 = n)
    (hs : SrcOK (sources I) M) (hp : Legal I.2.1)
    {xs us : List QEnt} (hx : RatW (n + 2) xs) (hu : RatW (n + 2) us) :
    (evaluate (I, xs, us)).length = n + 2 ∧ ∀ i : Fin n ⊕ Fin 2,
      Represents ((evaluate (I, xs, us)).getD (addr i) wz)
        (grad M (qval I.2.1.2.2) (qval I.2.1.2.1) (point n xs) (point n us) i) := by
  have hl : (evaluate (I, xs, us)).length = n + 2 := by simp [evaluate, hd]
  refine ⟨hl, fun i => ?_⟩
  have hi : addr i < (evaluate (I, xs, us)).length := by rw [hl]; exact addr_lt i
  have hm : Represents (matched ((wires I).getD (addr i) 0) xs)
      ((ext M).apply (point n xs) i) := by
    rw [wires_ok hd hs, Matching.apply]
    cases (ext M).src i with
    | none => exact ⟨show 0 < bv wz.2 by decide, wq_wz⟩
    | some j => simpa [matched] using read_ok hx j
  rw [List.getD_eq_getElem _ _ hi]
  simp only [evaluate, List.getElem_map, List.getElem_range]
  simp only [grad, datum, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, ← sub_sub]
  exact prod_ok (word_ok (positive_den hp.2.2.2))
    (diff_ok (diff_ok (read_ok hu i) (read_ok hx i)) (prod_ok (word_ok (positive_den hp.2.1)) hm))

end Lemmata.PolyhedralPPAD.Performative.Lower
