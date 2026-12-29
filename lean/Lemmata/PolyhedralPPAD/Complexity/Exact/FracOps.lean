module

public import Lemmata.PolyhedralPPAD.Complexity.Exact.Fractions

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Signed fractions on the bit-stack machine

Encode either sign, implement total division, and add an arbitrary list of
fractions by clearing denominators once. All cost statements hold on every
code, including malformed inputs.
-/

open Finset
open scoped Classical
noncomputable section
namespace Lemmata.PolyhedralPPAD.Exact
open Asm Size
open Superstring.BitCode Superstring.BitCode.Poly Ranked Enum NumE
open Complexity PaperMembership
open OutF
open PDDec AllowE

def absWord (x : Word) : Word := if wpos (wneg x) then wneg x else x

lemma val_absWord (x : Word) : val (absWord x) = |val x| := by
  by_cases h : val x < 0
  · simp [absWord, h, abs_of_neg h]
  · simp [absWord, h, abs_of_nonneg (le_of_not_gt h)]

def invFrac (p : FractionCode) : FractionCode :=
  if wnz p.1 then (if wpos p.1 then p.2 else wneg p.2, absWord p.1)
  else (zw, natW 1)

def absFrac (p : FractionCode) : FractionCode := (absWord p.1, p.2)

lemma Represents.inv {x : ℝ} {p : FractionCode} (h : Represents p x) :
    Represents (invFrac p) x⁻¹ := by
  rw [← h.2, inv_div]
  unfold invFrac
  by_cases hz : val p.1 = 0
  · simp [hz, Represents]
  rw [ite_eq_left (wnz_iff _ |>.mpr hz)]
  refine ⟨by simp [val_absWord, hz], ?_⟩
  rcases lt_or_gt_of_ne hz with hn | hp
  · simp [val_absWord, abs_of_neg hn, not_lt.mpr hn.le]
  · simp [val_absWord, abs_of_pos hp, hp]

lemma Represents.abs {x : ℝ} {p : FractionCode} (h : Represents p x) :
    Represents (absFrac p) |x| := by
  refine ⟨h.1, ?_⟩
  have hd : 0 < (val p.2 : ℝ) := by exact_mod_cast h.1
  simp only [absFrac, val_absWord, Int.cast_abs, ← h.2, abs_div, abs_of_pos hd]

def packFrac (p : FractionCode) : QEnt :=
  ((wpos (wneg p.1), lowBits (absWord p.1)), lowBits p.2)

lemma Represents.signed {x : ℝ} {p : FractionCode} (h : Represents p x) :
    0 < bv (packFrac p).2 ∧ (qval (packFrac p) : ℝ) = x := by
  have ha := lowBits_ok (absWord p.1) (by rw [val_absWord]; exact abs_nonneg _)
  rw [val_absWord] at ha
  have hb := lowBits_ok p.2 h.1.le
  have hn : (bv (lowBits (absWord p.1)) : ℝ) = |(val p.1 : ℝ)| := by exact_mod_cast ha
  have hd : (bv (lowBits p.2) : ℝ) = (val p.2 : ℝ) := by exact_mod_cast hb
  refine ⟨?_, ?_⟩
  · change 0 < bv (lowBits p.2)
    exact_mod_cast (show (0:ℤ) < bv (lowBits p.2) by rw [hb]; exact h.1)
  rw [← h.2]
  simp only [packFrac, qval, wpos_iff, val_neg, Left.neg_pos_iff, Rat.cast_div, apply_ite Rat.cast,
    Rat.cast_neg, Rat.cast_natCast, hn, hd]
  split
  · rw [abs_of_neg (by exact_mod_cast ‹val p.1 < 0›), neg_neg]
  · rw [abs_of_nonneg (by exact_mod_cast le_of_not_gt ‹¬ val p.1 < 0›)]

def unpackFrac (q : QEnt) : FractionCode :=
  (if q.1.1 then ([], q.1.2) else (q.1.2, []), (q.2, []))

lemma unpackFrac_ok (q : QEnt) (hq : 0 < bv q.2) :
    Represents (unpackFrac q) (qval q) := by
  unfold unpackFrac Represents qval
  split <;> simp [PDDec.val, hq]

def addList (xs : List QEnt) : FractionCode :=
  (wsum ((List.range xs.length).map (clearW xs)), (denomProd xs, []))

lemma addList_ok (xs : List QEnt) (hp : ∀ q ∈ xs, 0 < bv q.2) :
    Represents (addList xs) (xs.map (fun q => (qval q : ℝ))).sum := by
  have h := den_pos hp
  have he : PDDec.val (denomProd xs, []) = (den xs : ℤ) := by simp [PDDec.val, denomProd_ok]
  simp only [Represents, addList, he, val_range, Int.cast_sum, Int.cast_natCast]
  refine ⟨by exact_mod_cast h, (div_eq_iff (by positivity : (den xs : ℝ) ≠ 0)).mpr ?_⟩
  conv_rhs => lhs; rw [← List.ofFn_get xs, List.map_ofFn, List.sum_ofFn]
  rw [mul_comm, mul_sum]
  exact sum_congr rfl fun i _ => clearW_ok i.isLt (hp _ (List.getElem_mem i.isLt))

variable {α : Type} [Coded α]

@[fun_prop] theorem poly_absWord {x : α → Word} (hx : Poly x) :
    Poly (fun q => absWord (x q)) := by unfold absWord; fun_prop

@[fun_prop] theorem poly_invFrac {x : α → FractionCode} (hx : Poly x) :
    Poly (fun q => invFrac (x q)) := by unfold invFrac; fun_prop

@[fun_prop] theorem poly_absFrac {x : α → FractionCode} (hx : Poly x) :
    Poly (fun q => absFrac (x q)) := by unfold absFrac; fun_prop

@[fun_prop] theorem poly_packFrac {x : α → FractionCode} (hx : Poly x) :
    Poly (fun q => packFrac (x q)) :=
  ((PDDec.poly_pos (PDDec.poly_neg (fst.comp hx))).pair
    (poly_lowBits.comp (poly_absWord (fst.comp hx)))).pair (poly_lowBits.comp (snd.comp hx))

@[fun_prop] theorem poly_unpackFrac {x : α → QEnt} (hx : Poly x) :
    Poly (fun q => unpackFrac (x q)) := by unfold unpackFrac; fun_prop

theorem poly_addList : Poly addList :=
  (poly_rangesum (f := fun xs i => clearW xs i) Poly.length (by fun_prop)).pair
    (poly_denomProd.pair (const []))

end Lemmata.PolyhedralPPAD.Exact
