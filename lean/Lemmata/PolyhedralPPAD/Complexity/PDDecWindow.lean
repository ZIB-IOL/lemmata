module

public import Lemmata.PolyhedralPPAD.Complexity.PDDecMat

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Repair decoder, part 2: residual window, masked repair and the exact witness

Scale comparisons `below` (`below_iff`, `below_scaled`), grid coordinates `coord`/`mv` of a
decoded node (`GridRep`, `coord_ok`, `mv_ok`), the empty residual window `window`
(**`window_ok`**: strict lower and weak upper endpoint, as `Gap`), masking of near rows and the
repair matrix `repairP` (**`repairP_ok`**), the exact witness list `points` (`points_ok`) and
the full computation `solve` (**`solve_ok`**, `poly_solve`).
-/

namespace Lemmata.PolyhedralPPAD.PDDec

open Superstring.BitCode Superstring.BitCode.Poly Complexity Circ

variable {α : Type} [Coded α]
variable {m n p : ℕ}
open Recurrence Matrix

open PDRepair PDData PDScales PDSystems PDColour WeakEOL Repair

/-! Scale comparisons. Multiplying a residual by the mesh denominator
turns the threshold into a power of two with a nonnegative exponent. -/

def below (x : Word) (e : ℕ) : Bool :=
  let bound : Word := (powBits e, [])
  !(wpos (wadd x (wneg bound)) || wpos (wadd (wneg x) (wneg bound)))

theorem below_iff (x : Word) (e : ℕ) :
    below x e = true ↔ |(val x : ℝ)| ≤ (2 : ℝ) ^ e := by
  have hc : val (powBits e, []) = (2 : ℤ) ^ e := by simp [val, bv_powBits]
  have hi : below x e = true ↔ |val x| ≤ (2 : ℤ) ^ e := by
    unfold below
    rw [Bool.not_eq_true', Bool.or_eq_false_iff]
    simp only [← Bool.not_eq_true, wpos_iff, val_add, val_neg, hc, abs_le]
    omega
  rw [hi]
  exact_mod_cast Iff.rfl

def expW (e t h k : ℕ) := (e - t) + h*k
theorem below_scaled {x : Word} {z : ℝ} {e t : ℕ} (ht : t ≤ e)
    (hz : (val x : ℝ) = 2 ^ e * z) (h k : ℕ) :
    below x (expW e t h k) = true ↔ |z| ≤ 1 / 2 ^ t * ((2 : ℝ) ^ h) ^ k := by
  rw [below_iff, hz, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ e by positivity)]
  have he : (2 : ℝ) ^ expW e t h k = 2 ^ e * (1 / 2 ^ t * ((2 : ℝ) ^ h) ^ k) := by
    unfold expW
    rw [pow_add, pow_mul]
    have hn : (2 : ℝ) ^ e = 2 ^ (e-t) * 2 ^ t := by rw [← pow_add, Nat.sub_add_cancel ht]
    rw [hn]; field_simp
  rw [he, mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 ^ e)]

@[fun_prop] theorem poly_below {x : α → Word} {e : α → ℕ} (hx : Poly x) (he : Poly e) :
    Poly (fun q => below (x q) (e q)) := by unfold below; fun_prop

abbrev Grid := List (List Bool)
def coord (n e : ℕ) (xs : Grid) (i : ℕ) : Word :=
  if decide (i = n) then (powBits e, []) else (xs[i]?.getD [], [])
def mv (n e : ℕ) (xs : Grid) (A : Mat) (j : ℕ) : Word :=
  wsum ((List.range (n+1)).map fun i => wmul (entry A j i) (coord n e xs i))
def GridRep (xs : Grid) (x : Node (n + m)) : Prop :=
  ∀ i : Fin n, (bv (xs[i.val]?.getD []) : ℤ) = qx x i

theorem coord_ok {xs : Grid} {x : Node (n + m)} (hx : GridRep xs x) (e : ℕ)
    (i : Fin (n+1)) :
    val (coord n e xs i.val) = Fin.snoc (α := fun _ => ℤ) (qx x) ((2 : ℕ)^e : ℕ) i := by
  refine Fin.lastCases ?_ (fun u => ?_) i
  · rw [Fin.snoc_last]; simp [coord, val, bv_powBits]
  · rw [Fin.snoc_castSucc]
    simpa [coord, val, Nat.ne_of_lt u.isLt] using hx u

theorem mv_ok {xs : Grid} {x : Node (n + m)} (hx : GridRep xs x)
    {A : Mat} {M : Matrix (Fin p) (Fin (n+1)) ℤ} (hA : Rep A M) (e : ℕ) (j : Fin p) :
    val (mv n e xs A j.val) =
      (M *ᵥ Fin.snoc (α := fun _ => ℤ) (qx x) ((2 : ℕ)^e : ℕ)) j := by
  rw [mv, val_range]
  exact Finset.sum_congr rfl fun i _ => by rw [val_mul, hA j i, coord_ok hx]

@[fun_prop] theorem poly_coord {n e i : α → ℕ} {xs : α → Grid}
    (hn : Poly n) (he : Poly e) (hxs : Poly xs) (hi : Poly i) :
    Poly (fun q => coord (n q) (e q) (xs q) (i q)) := by unfold coord; fun_prop
@[fun_prop] theorem poly_mv {n e j : α → ℕ} {xs : α → Grid} {A : α → Mat}
    (hn : Poly n) (he : Poly e) (hxs : Poly xs) (hA : Poly A) (hj : Poly j) :
    Poly (fun q => mv (n q) (e q) (xs q) (A q) (j q)) := by
  exact poly_rangesum (f := fun q i => wmul (entry (A q) (j q) i) (coord (n q) (e q) (xs q) i))
    (n := fun a => n a+1) (by fun_prop) (by fun_prop)

/-! Empty residual window, with the strict lower endpoint and weak upper endpoint. -/

variable {Ai : Fin m → Fin n → ℤ} {bi : Fin m → ℤ} {xs : Grid}
  {x : Node (n + m)} {D : Mat} {e t h k : ℕ}

def aug (Ai : Fin m → Fin n → ℤ) (bi : Fin m → ℤ) :
    Matrix (Fin m) (Fin (n+1)) ℤ :=
  fun j => Fin.snoc (α := fun _ => ℤ) (Ai j) (-bi j)

lemma residual_ok (hD : Rep D (aug Ai bi)) (hx : GridRep xs x) (e : ℕ) (j : Fin m) :
    (val (mv n e xs D j.val) : ℝ) =
      2 ^ e * resid Ai bi (xP (sc (2 ^ e) x.q)) j := by
  rw [mv_ok hx hD, xP_sc, resid, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  simp only [aug, Fin.snoc_castSucc, Fin.snoc_last]
  push_cast
  rw [mul_sub, Finset.mul_sum]
  have hw : (∑ i, (Ai j i : ℝ) * (qx x i : ℝ)) =
      ∑ i, 2 ^ e * ((Ai j i : ℝ) * ((qx x i : ℝ) / 2 ^ e)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [hw]; ring

def nearB (n e t h : ℕ) (xs : Grid) (D : Mat) (k j : ℕ) : Bool :=
  below (mv n e xs D j) (expW e t h k)
def gapB (n m e t h : ℕ) (xs : Grid) (D : Mat) (k : ℕ) : Bool :=
  (List.range m).all fun j => nearB n e t h xs D k j || !nearB n e t h xs D (k+1) j
def window (n m e t h : ℕ) (xs : Grid) (D : Mat) : ℕ :=
  choose m (gapB n m e t h xs D)
noncomputable def tau (t h k : ℕ) : ℝ := 1 / 2 ^ t * ((2 : ℝ) ^ h) ^ k
def Gap (Ai : Fin m → Fin n → ℤ) (bi : Fin m → ℤ)
    (x : Node (n + m)) (e t h k : ℕ) : Prop :=
  ∀ j, ¬ (tau t h k < |resid Ai bi (xP (sc (2^e) x.q)) j| ∧
    |resid Ai bi (xP (sc (2^e) x.q)) j| ≤ tau t h (k+1))

theorem nearB_ok (hD : Rep D (aug Ai bi)) (hx : GridRep xs x) (ht : t ≤ e)
    (h k : ℕ) (j : Fin m) :
    nearB n e t h xs D k j.val = true ↔ |resid Ai bi (xP (sc (2^e) x.q)) j| ≤ tau t h k :=
  below_scaled ht (residual_ok hD hx e j) h k

theorem gapB_ok (hD : Rep D (aug Ai bi)) (hx : GridRep xs x) (ht : t ≤ e)
    (h k : ℕ) : gapB n m e t h xs D k = true ↔ Gap Ai bi x e t h k := by
  have hw (j : Fin m) :
      (nearB n e t h xs D k j.val || !nearB n e t h xs D (k+1) j.val) = true ↔
      ¬ (tau t h k < |resid Ai bi (xP (sc (2^e) x.q)) j| ∧
        |resid Ai bi (xP (sc (2^e) x.q)) j| ≤ tau t h (k+1)) := by
    rw [Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, nearB_ok hD hx ht,
        nearB_ok hD hx ht, ← not_le]
    tauto
  rw [gapB, List.all_eq_true]
  exact ⟨fun hs j => (hw j).mp (hs j.val (List.mem_range.mpr j.isLt)),
    fun hs j hj => (hw ⟨j, List.mem_range.mp hj⟩).mpr (hs _)⟩

theorem window_ok (hD : Rep D (aug Ai bi)) (hx : GridRep xs x) (ht : t ≤ e) (h : ℕ) :
    window n m e t h xs D ≤ m ∧ Gap Ai bi x e t h (window n m e t h xs D) := by
  classical
  obtain ⟨i, hi, hh⟩ := window_exists (fun j => resid Ai bi (xP (sc (2^e) x.q)) j)
    (show (0 : ℝ) ≤ 1 / 2 ^ t by positivity) (show (1 : ℝ) ≤ 2 ^ h by exact one_le_pow₀ (by norm_num))
  rw [window, choose_eq _ (Gap Ai bi x e t h) (fun k _ => gapB_ok hD hx ht h k)]
  exact ⟨Nat.findGreatest_le _, Nat.findGreatest_spec hi hh⟩

@[fun_prop] theorem poly_nearB {n e t h k j : α → ℕ} {xs : α → Grid} {D : α → Mat}
    (hn : Poly n) (he : Poly e) (ht : Poly t) (hh : Poly h)
    (hxs : Poly xs) (hD : Poly D) (hk : Poly k) (hj : Poly j) :
    Poly (fun q => nearB (n q) (e q) (t q) (h q) (xs q) (D q) (k q) (j q)) := by
  unfold nearB expW; fun_prop

attribute [local irreducible] nearB
lemma poly_row_test {n e t h k : α → ℕ} {xs : α → Grid} {D : α → Mat}
    (hn : Poly n) (he : Poly e) (ht : Poly t) (hh : Poly h)
    (hxs : Poly xs) (hD : Poly D) (hk : Poly k) :
    Poly (fun q : α × ℕ => nearB (n q.1) (e q.1) (t q.1) (h q.1)
      (xs q.1) (D q.1) (k q.1) q.2) := by
  have hp : Poly (Prod.fst : α × ℕ → α) := fst
  have hq : Poly (Prod.snd : α × ℕ → ℕ) := snd
  have hw := poly_nearB (hn.comp hp) (he.comp hp) (ht.comp hp) (hh.comp hp)
    (hxs.comp hp) (hD.comp hp) (hk.comp hp) hq
  simp only [Function.comp_def] at hw
  exact hw

theorem poly_gapB {n m e t h k : α → ℕ} {xs : α → Grid} {D : α → Mat}
    (hn : Poly n) (hm : Poly m) (he : Poly e) (ht : Poly t) (hh : Poly h)
    (hxs : Poly xs) (hD : Poly D) (hk : Poly k) :
    Poly (fun q => gapB (n q) (m q) (e q) (t q) (h q) (xs q) (D q) (k q)) := by
  have h1 := poly_row_test hn he ht hh hxs hD hk
  have h2 := poly_row_test hn he ht hh hxs hD (Poly.succ.comp hk)
  have hc := allFn (Poly.or.comp (h1.pair (Poly.not.comp h2))) (Poly.range.comp hm)
  simp only [Function.comp_def] at hc
  exact hc

@[fun_prop] theorem poly_window {n m e t h : α → ℕ} {xs : α → Grid} {D : α → Mat}
    (hn : Poly n) (hm : Poly m) (he : Poly e) (ht : Poly t) (hh : Poly h)
    (hxs : Poly xs) (hD : Poly D) :
    Poly (fun q => window (n q) (m q) (e q) (t q) (h q) (xs q) (D q)) := by
  exact poly_choose (f := fun q => gapB (n q) (m q) (e q) (t q) (h q) (xs q) (D q))
    hm (poly_gapB (hn.comp fst) (hm.comp fst) (he.comp fst) (ht.comp fst) (hh.comp fst)
      (hxs.comp fst) (hD.comp fst) snd)

/-! Mask the augmented rows, apply the last recurrence matrix to the
homogeneous vector, and divide by its final coordinate. -/

def masked (n m e t h : ℕ) (xs : Grid) (D : Mat) (k : ℕ) : Mat :=
  table m (n+1) fun j i => if nearB n e t h xs D k j then entry D j i else zw
def gram (p m : ℕ) (A : Mat) : Mat :=
  prodM p m p (table p m fun i j => entry A j i) A
def repairP (n m e t h : ℕ) (xs : Grid) (D : Mat) : Mat :=
  let k := window n m e t h xs D
  terminal (n+1) (gram (n+1) m (masked n m e t h xs D k))

open Classical in
theorem masked_ok (hD : Rep D (aug Ai bi)) (hx : GridRep xs x) (ht : t ≤ e) (h k : ℕ) :
    Rep (masked n m e t h xs D k) (actL Ai bi (Near Ai bi (2^e) x (tau t h k))) := by
  intro j i
  have hw : nearB n e t h xs D k j.val = true ↔ Near Ai bi (2^e) x (tau t h k) j := by
    rw [nearB_ok hD hx ht, xP_sc]; rfl
  rw [masked, entry_table _ j.isLt i.isLt]
  by_cases hn : Near Ai bi (2^e) x (tau t h k) j
  · rw [ite_eq_left (hw.mpr hn), hD j i]
    simp only [actL, hn, ↓reduceIte, aug]
  · rw [ite_eq_right (mt hw.mp hn), val_zw]
    simp only [actL, hn, ↓reduceIte]; rfl

theorem gram_ok {A : Mat} {M : Matrix (Fin m) (Fin p) ℤ} (hA : Rep A M) :
    Rep (gram p m A) (Mᵀ * M) := by
  refine rep_prod (A := table p m fun i j => entry A j i) ?_ hA
  intro i j
  rw [entry_table _ i.isLt j.isLt]
  exact hA j i

theorem repairP_ok (hD : Rep D (aug Ai bi)) (hx : GridRep xs x) (ht : t ≤ e)
    (h : ℕ) (i : Fin (n+1)) :
    val (mv n e xs (repairP n m e t h xs D) i.val) =
      repNum Ai bi (2^e) x (tau t h (window n m e t h xs D)) i := by
  exact mv_ok hx (rep_terminal (gram_ok (masked_ok hD hx ht h _))) e i

@[fun_prop] theorem poly_masked {n m e t h k : α → ℕ} {xs : α → Grid} {D : α → Mat}
    (hn : Poly n) (hm : Poly m) (he : Poly e) (ht : Poly t) (hh : Poly h)
    (hxs : Poly xs) (hD : Poly D) (hk : Poly k) :
    Poly (fun q => masked (n q) (m q) (e q) (t q) (h q) (xs q) (D q) (k q)) := by
  refine poly_table (f := fun q j i => if nearB (n q) (e q) (t q) (h q) (xs q) (D q) (k q) j
      then entry (D q) j i else zw) hm (Poly.succ.comp hn) ?_
  have hf : Poly (Prod.fst : (α × ℕ) × ℕ → α × ℕ) := fst
  have hi : Poly (Prod.snd : (α × ℕ) × ℕ → ℕ) := snd
  have hb := poly_row_test hn he ht hh hxs hD hk
  have hy := Poly.ite (hb.comp hf) (poly_entry (hD.comp (fst.comp hf)) (snd.comp hf) hi) (const zw)
  simp only [Function.comp_def] at hy
  exact hy

@[fun_prop] theorem poly_gram {p m : α → ℕ} {A : α → Mat} (hp : Poly p) (hm : Poly m) (hA : Poly A) :
    Poly (fun q => gram (p q) (m q) (A q)) :=
  poly_prodM hp hm hp (poly_table (f := fun a i j => entry (A a) j i) hp hm
    (by fun_prop)) hA

@[fun_prop] theorem poly_repairP {n m e t h : α → ℕ} {xs : α → Grid} {D : α → Mat}
    (hn : Poly n) (hm : Poly m) (he : Poly e) (ht : Poly t) (hh : Poly h)
    (hxs : Poly xs) (hD : Poly D) :
    Poly (fun q => repairP (n q) (m q) (e q) (t q) (h q) (xs q) (D q)) :=
  poly_terminal (Poly.succ.comp hn) (poly_gram (Poly.succ.comp hn) hm
    (poly_masked hn hm he ht hh hxs hD (poly_window hn hm he ht hh hxs hD)))

/-! Encode the repaired vector in the exact witness format. -/

def points (n e : ℕ) (xs : Grid) (P : Mat) : List QEnt :=
  (List.range n).map fun i => fracW (mv n e xs P i) (mv n e xs P n)

@[simp] theorem points_length (n e : ℕ) (xs : Grid) (P : Mat) :
    (points n e xs P).length = n := by simp [points]
@[fun_prop] theorem poly_points {n e : α → ℕ} {xs : α → Grid} {P : α → Mat}
    (hn : Poly n) (he : Poly e) (hxs : Poly xs) (hP : Poly P) :
    Poly (fun q => points (n q) (e q) (xs q) (P q)) := by
  refine mapFn (f := fun q : α × ℕ => fracW (mv (n q.1) (e q.1) (xs q.1) (P q.1) q.2)
    (mv (n q.1) (e q.1) (xs q.1) (P q.1) (n q.1))) ?_ (Poly.range.comp hn)
  fun_prop

theorem points_ok {num : Fin (n+1) → ℤ} {P : Mat}
    (hv : ∀ i : Fin (n+1), val (mv n e xs P i.val) = num i)
    (hp : 0 < num (Fin.last n)) (hc : repPt num ∈ cube (Fin n)) :
    Asm.ptOf (points n e xs P) n = repPt num ∧
    ∀ q ∈ points n e xs P, 0 < bv q.2 := by
  have hd : val (mv n e xs P n) = num (Fin.last n) := hv (Fin.last n)
  have hp' : 0 < val (mv n e xs P n) := by rw [hd]; exact hp
  constructor
  · funext i
    have hu : 0 ≤ (num i.castSucc : ℝ) / (num (Fin.last n) : ℝ) := (hc i).1
    have hi : 0 ≤ num i.castSucc := by
      have hh := (le_div_iff₀ (by exact_mod_cast hp : (0 : ℝ) < num (Fin.last n))).mp hu
      rw [zero_mul] at hh
      exact_mod_cast hh
    have hn : val (mv n e xs P i.val) = num i.castSucc := hv i.castSucc
    have hv' : 0 ≤ val (mv n e xs P i.val) := by rw [hn]; exact hi
    simp only [Asm.ptOf, Complexity.entry, points, List.getElem?_map,
      List.getElem?_range i.isLt, Option.map_some, Option.getD_some,
      fracW_ok _ _ hv' hp'.le, hn, hd, Rat.cast_div, Rat.cast_intCast, repPt]
  · intro q hq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
    have := lowBits_ok _ hp'.le
    simp only [fracW]
    omega

def solve (n m e t h : ℕ) (xs : Grid) (D : Mat) : List QEnt :=
  points n e xs (repairP n m e t h xs D)
@[fun_prop] theorem poly_solve {n m e t h : α → ℕ} {xs : α → Grid} {D : α → Mat}
    (hn : Poly n) (hm : Poly m) (he : Poly e) (ht : Poly t) (hh : Poly h)
    (hxs : Poly xs) (hD : Poly D) :
    Poly (fun q => solve (n q) (m q) (e q) (t q) (h q) (xs q) (D q)) :=
  poly_points hn he hxs (poly_repairP hn hm he ht hh hxs hD)

/-- A computed rational solution at the explicit scales. -/
theorem solve_ok (M : Matching (Fin n))
    (hD : Rep D (aug Ai bi)) (hxs : GridRep xs x)
    {l r : ℕ} {H : ℝ} (hl : 1 ≤ l) (hn : n+1 ≤ 2^l) (hm : m ≤ 2^l)
    (hH0 : 0 ≤ H) (hH : H ≤ 2^l)
    (hA : ∀ j i, |(Ai j i : ℝ)| ≤ H) (hbH : ∀ j, |(bi j : ℝ)| ≤ H)
    (hbox : ∀ y : Fin n → ℝ, (∀ j, resid Ai bi y j ≤ 0) → y ∈ cube (Fin n))
    {u₀ : Fin n → ℝ} (hu₀ : ∀ j, resid Ai bi u₀ j ≤ 0)
    (hx : Valid (2 ^ nE n m l r) x) (he : x.e = n+m)
    (hfc : FC (sCol (pdF M.apply (rA Ai) (rb bi) (2 ^ bE n m l r)) (2 ^ nE n m l r)) x) :
    let ys := solve n m (nE n m l r) (tE n m l r) (kE n l) xs D
    ys.length = n ∧ (∀ q ∈ ys, 0 < bv q.2) ∧
    (∀ j, resid Ai bi (Asm.ptOf ys n) j ≤ 0) ∧
    ∀ u : Fin n → ℝ, (∀ j, resid Ai bi u j ≤ 0) → Gain M (Asm.ptOf ys n) u ≤ 1 / 2^r := by
  have ht : tE n m l r ≤ nE n m l r := by unfold nE cE bE; omega
  obtain ⟨hpow, hC, h1, h2, h3, hfin⟩ := scales_ok (r := r) hl hn hm hH0 hH
  obtain ⟨hkm, hk⟩ := window_ok hD hxs ht (kE n l)
  obtain ⟨hpos, hfeas, hcube, hgain⟩ := pd_repair M Ai bi
    (Nat.pos_of_ne_zero (by positivity)) (by positivity) hH0 (by positivity) (by positivity)
    (one_le_pow₀ (by norm_num)) hA hbH hbox hu₀ hC hpow h1 h2 h3 hx he hfc hkm hk
  obtain ⟨hp, hd⟩ := points_ok (repairP_ok hD hxs ht (kE n l)) hpos hcube
  dsimp only [solve]
  rw [hp]
  exact ⟨points_length .., hd, hfeas, fun u hu => (hgain u (hbox u hu) hu).trans hfin⟩

end Lemmata.PolyhedralPPAD.PDDec
