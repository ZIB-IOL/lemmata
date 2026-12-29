module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.OracleBounds

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# From separately encoded binary rational entries to integer rows

A common positive product of the denominators clears one inequality at a time.
The same routine converts a vector of individually encoded quantities into the
common-denominator representation used for gradient outputs and query points.
-/

namespace Lemmata.PolyhedralPPAD.Performative.Oracle

open Superstring.BitCode Superstring.BitCode.Poly Complexity PDDec
open scoped RealInnerProductSpace
noncomputable section

abbrev QRow := List QEnt × QEnt

def common (l : List QEnt) := l.foldl (fun a x => mulB x.2 a) [true]
def clearEntry (e : List Bool) (x : QEnt) : Word :=
  let v := mulB x.1.2 (divB e x.2)
  if x.1.1 then ([], v) else (v, [])

def pack (l : List QEnt) : Vec := (l.map (clearEntry (common l)), common l)
def clearRow (r : QRow) : List Word × Word :=
  let e := common (r.2 :: r.1)
  (r.1.map (clearEntry e), clearEntry e r.2)

def clearRows (rs : List QRow) : Rows := rs.map clearRow

theorem poly_common : Poly common := by
  have h := Poly.foldl_additive (f := fun (a : List Bool) (x : QEnt) => mulB x.2 a)
    (by fun_prop) (Polynomial.X + Polynomial.X) (by
      rintro a ⟨x, e⟩
      have hh := length_mulB e a
      simp only [bitSize_prod, bitSize_bools, Polynomial.eval_add, Polynomial.eval_X]
      omega)
  exact h.comp (Poly.id.pair (Superstring.BitCode.Poly.const [true]))

@[fun_prop] theorem poly_clearEntry {α : Type} [Coded α] {e : α → List Bool} {x : α → QEnt}
    (he : Poly e) (hx : Poly x) : Poly (fun t => clearEntry (e t) (x t)) := by
  unfold clearEntry; simp only; fun_prop

theorem poly_pack : Poly pack := by
  unfold pack
  exact (Circ.mapFnC (f := fun l x => clearEntry (common l) x)
    (poly_clearEntry (poly_common.comp fst) snd) Poly.id).pair poly_common

theorem poly_clearRow : Poly clearRow := by
  have he : Poly (fun r : QRow => common (r.2 :: r.1)) := poly_common.comp (by fun_prop)
  exact (Circ.mapFnC (f := fun r : QRow => clearEntry (common (r.2 :: r.1)))
    (poly_clearEntry (he.comp fst) snd) fst).pair (poly_clearEntry he snd)

theorem poly_clearRows : Poly clearRows := by
  unfold clearRows
  exact Circ.mapFnC (f := fun _ => clearRow) (poly_clearRow.comp snd) Poly.id

lemma common_eq (l : List QEnt) : bv (common l) = (l.map fun x => bv x.2).prod := by
  suffices ∀ a, bv (l.foldl (fun a x => mulB x.2 a) a) =
      (l.map fun x => bv x.2).prod * bv a by simpa [common] using this [true]
  induction l with
  | nil => simp
  | cons x l ih =>
    intro a
    rw [List.foldl_cons, ih, bv_mulB, List.map_cons, List.prod_cons]; ring

lemma common_pos {l : List QEnt} (h : ∀ x ∈ l, 0 < bv x.2) : 0 < bv (common l) := by
  rw [common_eq]
  exact List.prod_pos fun _ hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact h x hx

lemma clearEntry_eq {l : List QEnt} (h : ∀ x ∈ l, 0 < bv x.2) {x : QEnt} (hx : x ∈ l) :
    (val (clearEntry (common l) x) : ℝ) = bv (common l) * (qval x : ℝ) := by
  have hd : bv x.2 ∣ bv (common l) := by
    rw [common_eq]
    exact List.dvd_prod (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have he := h x hx
  have heq : ((bv (common l) / bv x.2 : ℕ) : ℝ) = (bv (common l) : ℝ) / bv x.2 := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast Nat.div_mul_cancel hd
  have hm : (bv (mulB x.1.2 (divB (common l) x.2)) : ℝ) =
      bv x.1.2 * ((bv (common l) : ℝ) / bv x.2) := by
    rw [bv_mulB, Nat.cast_mul, bv_divB, heq]
  unfold clearEntry qval
  simp only
  split
  · rw [val_nilW]
    push_cast
    rw [hm]; ring
  · rw [val_Wnil]
    push_cast
    rw [hm]; ring

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {d : ℕ}
variable {b : OrthonormalBasis (Fin d) ℝ W} {X : Set W}

lemma cleared_at {l r : List QEnt} (hl : ∀ x ∈ l, 0 < bv x.2)
    (hr : ∀ x ∈ r, x ∈ l) {i : ℕ} (hi : i < r.length) :
    (val (vAt (r.map (clearEntry (common l))) i) : ℝ) =
      bv (common l) * (qval r[i] : ℝ) := by
  simpa [vAt, hi] using clearEntry_eq hl (hr _ (List.getElem_mem hi))

theorem pack_spec {l : List QEnt} (h : ∀ x ∈ l, 0 < bv x.2) (hd : l.length = d)
    {x : W} (hx : ∀ i : Fin d, ⟪b i, x⟫ = (qval (Complexity.entry l i) : ℝ)) :
    Represents b (pack l) x := by
  refine ⟨by simp [pack, hd], common_pos h, fun i => ?_⟩
  have he := common_pos h
  have hi : i.val < l.length := by omega
  simp only [pack, hx i, Complexity.entry, List.getElem?_eq_getElem hi, Option.getD_some,
    cleared_at h (fun x hx => hx) hi]
  field_simp

/-- Rational rows in the existing binary `QEnt` encoding, one entry per coordinate. -/
def RationalDescription (b : OrthonormalBasis (Fin d) ℝ W) (rs : List QRow) (X : Set W) :=
  (∀ r ∈ rs, r.1.length = d ∧ ∀ x ∈ r.2 :: r.1, 0 < bv x.2) ∧
  ∀ x, x ∈ X ↔ ∀ r ∈ rs,
    (∑ i : Fin d, (qval (Complexity.entry r.1 i) : ℝ) * coords b x i) ≤ (qval r.2 : ℝ)

theorem description_clearRows {rs : List QRow} (h : RationalDescription b rs X) :
    Description b (clearRows rs) X := by
  have he (r : QRow) (hr : r ∈ rs) (x : W) :
      (∑ i : Fin d, (val (vAt (clearRow r).1 i) : ℝ) * coords b x i) ≤
          (val (clearRow r).2 : ℝ) ↔
      (∑ i : Fin d, (qval (Complexity.entry r.1 i) : ℝ) * coords b x i) ≤
          (qval r.2 : ℝ) := by
    obtain ⟨hd, hp⟩ := h.1 r hr
    let l := r.2 :: r.1
    have hh : 0 < (bv (common l) : ℝ) := by exact_mod_cast common_pos hp
    conv_rhs => rw [← mul_le_mul_iff_right₀ hh, Finset.mul_sum]
    have hsum : ∀ i : Fin d, (val (vAt (clearRow r).1 i) : ℝ) =
        bv (common l) * (qval (Complexity.entry r.1 i) : ℝ) := by
      intro i
      have hi : i.val < r.1.length := by omega
      simp only [clearRow, Complexity.entry, List.getElem?_eq_getElem hi, Option.getD_some]
      exact cleared_at hp (fun _ hx => List.mem_cons_of_mem _ hx) hi
    simp only [hsum, mul_assoc]
    exact iff_of_eq (congrArg (fun z => _ ≤ z) (clearEntry_eq hp List.mem_cons_self))
  intro x
  rw [h.2 x]
  have hlen : (clearRows rs).length = rs.length := by simp [clearRows]
  have heq (j : Fin (clearRows rs).length) :
      normal (clearRows rs) j ⬝ᵥ coords b x ≤ bound (clearRows rs) j ↔
        (∑ i : Fin d, (qval (Complexity.entry (rs[j.val]'(by omega)).1 i) : ℝ) *
          coords b x i) ≤ (qval (rs[j.val]'(by omega)).2 : ℝ) := by
    have hj : j.val < rs.length := by omega
    simpa [normal, bound, row, rhs, clearRows, hj, dotProduct] using
      he _ (List.getElem_mem hj) x
  simp only [heq]
  constructor
  · intro hx j
    exact hx _ (List.getElem_mem (show j.val < rs.length by omega))
  · intro hx r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    exact hx ⟨i, by omega⟩

end
end Lemmata.PolyhedralPPAD.Performative.Oracle
