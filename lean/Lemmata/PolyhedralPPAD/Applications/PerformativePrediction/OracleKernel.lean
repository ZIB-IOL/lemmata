module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.OracleProjection
public import Lemmata.PolyhedralPPAD.Complexity.Exact.KernelCode

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Exact recovery of the rational projection from its active inequalities

For active rows `A x = r`, project the last unit vector onto
`{(z,t) | A z = t (A q - r)}`. The last column of the kernel projector is a
positive multiple of `(q - P q, 1)`. The integer recurrence for kernel projection
handles dependent rows without choosing a basis on codes.
-/

namespace Lemmata.PolyhedralPPAD.Performative.Oracle

open Exact Superstring.BitCode Superstring.BitCode.Poly Complexity PDDec
open scoped RealInnerProductSpace Matrix
noncomputable section

variable {d m : ℕ}

def initV (y : Fin (d+1) → ℝ) (i : Fin d) : ℝ := y i.castSucc

lemma column_formula {H : Matrix (Fin m) (Fin (d+1)) ℤ} {v : Fin d → ℝ}
    (hin : Fin.snoc (α := fun _ => ℝ) v 1 ∈ LinearMap.ker (castMat H).mulVecLin)
    (hort : ∀ y ∈ LinearMap.ker (castMat H).mulVecLin,
      v ⬝ᵥ initV y = y (Fin.last d) * (v ⬝ᵥ v)) :
    0 < kerNum H (Fin.last d) (Fin.last d) ∧ ∀ i : Fin d,
      (kerNum H i.castSucc (Fin.last d) : ℝ) =
      (kerNum H (Fin.last d) (Fin.last d) : ℝ) * v i := by
  let w := Fin.snoc (α := fun _ => ℝ) v 1
  let K := LinearMap.ker (castMat H).mulVecLin
  have hn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hd : 0 < v ⬝ᵥ v + 1 := by linarith
  have he : projP K (Pi.single (Fin.last d) 1) = (v ⬝ᵥ v + 1)⁻¹ • w := by
    refine projP_eq_of (K.smul_mem _ hin) fun y hy => ?_
    have hw : w ⬝ᵥ y = v ⬝ᵥ initV y + y (Fin.last d) := by
      rw [dotProduct, Fin.sum_univ_castSucc]
      simp only [w, Fin.snoc_castSucc, Fin.snoc_last, one_mul]
      rfl
    rw [sub_dotProduct, single_dotProduct, smul_dotProduct, hw, hort y hy, smul_eq_mul]
    field_simp
    ring
  have he' (i : Fin (d+1)) : (kerNum H i (Fin.last d) : ℝ) =
      (kerDen H : ℝ) * ((v ⬝ᵥ v + 1)⁻¹ * w i) := by
    rw [kerNum_entry, projEntry_single, he]; rfl
  constructor
  · have hpos : (0 : ℝ) < kerNum H (Fin.last d) (Fin.last d) := by
      rw [he', show w (Fin.last d) = 1 from Fin.snoc_last ..]
      have := (kerNum_spec H).1
      positivity
    exact_mod_cast hpos
  · intro i
    rw [he', he']
    simp [w, mul_assoc]

/-- Row numerators and right sides after clearing each positive denominator. -/
abbrev Rows := List (List Word × Word)
def row (R : Rows) (j : ℕ) := (R.getD j ([], zw)).1
def rhs (R : Rows) (j : ℕ) := (R.getD j ([], zw)).2
def normal (R : Rows) (j : Fin m) (i : Fin d) : ℝ := val (vAt (row R j) i)
def bound (R : Rows) (j : Fin m) : ℝ := val (rhs R j)
def dotW (d : ℕ) (u v : List Word) := wsumR d fun i => wmul (vAt u i) (vAt v i)

/-- The integer homogeneous matrix on the selected rows. -/
def system (R : Rows) (u : Vec) (f : ℕ → Bool) : Mat :=
  table R.length (u.1.length + 1) fun j i =>
    if f j then
      if decide (i = u.1.length) then
        wadd (wmul (u.2, []) (rhs R j)) (wneg (dotW u.1.length (row R j) u.1))
      else wmul (u.2, []) (vAt (row R j) i)
    else zw

def recover (R : Rows) (u : Vec) (f : ℕ → Bool) : Vec :=
  let n := u.1.length
  let B := (kernelMat R.length (n+1) (system R u f)).1
  minus u ((List.range n).map (fun i => PDDec.entry B i n), lowBits (PDDec.entry B n n))

section Poly
variable {α : Type} [Coded α] {R : α → Rows} {u : α → Vec} {f : α → ℕ → Bool}

@[fun_prop] theorem poly_row {j : α → ℕ} (hR : Poly R) (hj : Poly j) :
    Poly (fun t => row (R t) (j t)) := by unfold row; fun_prop

@[fun_prop] theorem poly_rhs {j : α → ℕ} (hR : Poly R) (hj : Poly j) :
    Poly (fun t => rhs (R t) (j t)) := by unfold rhs; fun_prop

@[fun_prop] theorem poly_dotW {n : α → ℕ} {x y : α → List Word} (hn : Poly n)
    (hx : Poly x) (hy : Poly y) : Poly (fun t => dotW (n t) (x t) (y t)) := by
  unfold dotW
  exact poly_wsumR (by fun_prop) hn

theorem poly_system (hR : Poly R) (hu : Poly u) (hf : Poly (fun t : α × ℕ => f t.1 t.2)) :
    Poly (fun t => system (R t) (u t) (f t)) := by
  unfold system
  refine poly_table (by fun_prop) (by fun_prop) ?_
  have h : Poly (fun t : (α × ℕ) × ℕ => f t.1.1 t.1.2) := hf.comp fst
  fun_prop

theorem poly_recover (hR : Poly R) (hu : Poly u) (hf : Poly (fun t : α × ℕ => f t.1 t.2)) :
    Poly (fun t => recover (R t) (u t) (f t)) := by
  have hb : Poly (fun t =>
      (kernelMat (R t).length ((u t).1.length+1) (system (R t) (u t) (f t))).1) :=
    fst.comp (poly_kernelMat (by fun_prop) (by fun_prop) (poly_system hR hu hf))
  unfold recover
  simp only
  refine poly_minus hu (Poly.pair (poly_rangeMap ?_ (by fun_prop)) ?_)
  · exact poly_entry (hb.comp fst) snd (by fun_prop)
  · exact poly_lowBitsFn (poly_entry hb (by fun_prop) (by fun_prop))

end Poly

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable {b : OrthonormalBasis (Fin d) ℝ W} {u : Vec} {x p : W} {R : Rows} {f : ℕ → Bool}

def readMat (m n : ℕ) (B : Mat) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of (fun i j => val (PDDec.entry B i j))

lemma dotW_eq (d : ℕ) (v w : List Word) :
    (val (dotW d v w) : ℝ) = ∑ i : Fin d, (val (vAt v i) : ℝ) * (val (vAt w i) : ℝ) := by
  simp [dotW, val_wsumR, val_mul]

lemma system_row (hu : Represents b u x) (hR : R.length = m)
    (j : Fin m) (y : Fin (d+1) → ℝ) :
    (castMat (readMat m (d+1) (system R u f)) *ᵥ y) j =
    if f j then (bv u.2 : ℝ) * (normal R j ⬝ᵥ initV y +
      (bound R j - normal R j ⬝ᵥ coords b x) * y (Fin.last d)) else 0 := by
  have he : (val (dotW d (row R j) u.1) : ℝ) =
      (bv u.2 : ℝ) * (normal R j ⬝ᵥ coords b x) := by
    rw [dotW_eq, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hu.pos
    simp only [normal, coords, hu.coord i]; field_simp
  have hj : j.val < R.length := by rw [hR]; exact j.isLt
  have hw (i : Fin (d+1)) :
      castMat (readMat m (d+1) (system R u f)) j i =
        (val (PDDec.entry (system R u f) j i) : ℝ) := rfl
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  simp only [hw]
  simp only [system, hu.len]
  rw [entry_table _ hj (Fin.last d).isLt, Fin.val_last]
  by_cases hf : f j = true
  · simp only [hf, ↓reduceIte, decide_true, val_add, val_neg, val_mul, val_Wnil, Int.cast_add,
      Int.cast_neg, Int.cast_mul, Int.cast_natCast, dotProduct, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [entry_table _ hj i.castSucc.isLt]
      simp [hf, Nat.ne_of_lt i.isLt, val_mul, normal, initV, mul_assoc]
    · unfold bound
      rw [he]
      simp only [dotProduct]; ring
  · simp [hf, zw]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [entry_table _ hj (show i.val < d+1 from Nat.lt_succ_of_lt i.isLt)]
    simp [hf]

theorem recover_rep (hu : Represents b u x) (hR : R.length = m)
    (hf : ∀ j : Fin m, f j = true ↔ normal R j ⬝ᵥ coords b p = bound R j)
    {c : Fin m → ℝ} (hc : coords b x - coords b p =
      ∑ j : Fin m, c j • active (normal R) (bound R) (coords b p) j) :
    Represents b (recover R u f) p := by
  let H := readMat m (d+1) (system R u f)
  let v := coords b x - coords b p
  let K := LinearMap.ker (castMat H).mulVecLin
  have mem (y : Fin (d+1) → ℝ) : y ∈ K ↔
      ∀ j : Fin m, f j = true → normal R j ⬝ᵥ initV y =
        y (Fin.last d) * (normal R j ⬝ᵥ v) := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
    refine forall_congr' fun j => ?_
    rw [show (castMat H *ᵥ y) j = _ from system_row (f := f) hu hR j y, Pi.zero_apply]
    by_cases h : f j = true
    · have hp : (bv u.2 : ℝ) ≠ 0 := by have := hu.pos; positivity
      simp only [h, ↓reduceIte, true_implies, mul_eq_zero, hp, false_or, v, dotProduct_sub,
        (hf j).mp h]
      constructor <;> intro he <;> linarith
    · simp [h]
  have hin : Fin.snoc (α := fun _ => ℝ) v 1 ∈ K := by
    rw [mem]
    intro j _
    simp [show initV (Fin.snoc (α := fun _ => ℝ) v 1) = v by ext; simp [initV]]
  have hort : ∀ y ∈ K, v ⬝ᵥ initV y = y (Fin.last d) * (v ⬝ᵥ v) := by
    intro y hy
    have e : v = _ := hc
    conv_lhs => lhs; rw [e]
    conv_rhs => rhs; lhs; rw [e]
    rw [sum_dotProduct, sum_dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [active, smul_dotProduct, smul_eq_mul]
    split
    · rename_i h
      rw [(mem y).mp hy j ((hf j).mpr h)]; ring
    · simp
  obtain ⟨hd, hv⟩ := column_formula hin hort
  let B := (kernelMat m (d+1) (system R u f)).1
  have hB : PDDec.Rep B (kerNum H) := (rep_kernelMat
    (show PDDec.Rep (system R u f) H from fun _ _ => rfl)).1
  let den := PDDec.entry B d d
  have he : val den = kerNum H (Fin.last d) (Fin.last d) := hB (Fin.last d) (Fin.last d)
  have hden : 0 < val den := by rw [he]; exact hd
  have hlo := lowBits_ok _ hden.le
  have hz : Represents b ((List.range d).map (fun i => PDDec.entry B i d), lowBits den)
      (x - p) := by
    refine ⟨by simp, by simp only; omega, fun i => ?_⟩
    simp only [vAt_range i.isLt]
    rw [inner_sub_right]
    change v i = (val (PDDec.entry B i.castSucc (Fin.last d)) : ℝ) / bv (lowBits den)
    rw [hB, hv]
    have hn : (bv (lowBits den) : ℝ) = kerNum H (Fin.last d) (Fin.last d) := by
      exact_mod_cast hlo.trans he
    rw [hn, mul_div_cancel_left₀ _ (by positivity)]
  unfold recover
  simp only [hu.len, hR]
  simpa only [sub_sub_cancel] using hu.sub hz

end
end Lemmata.PolyhedralPPAD.Performative.Oracle
