module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.CutInt
public import Lemmata.PolyhedralPPAD.Complexity.BinDiv

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The integer central cut on binary codes

Manuscript: Appendix `app:algorithms`, "the rational implementation [GLS88] applies", the
running-time clause of `thm:perfupper`.

`zStep` (`CutInt.lean`) on binary codes. Integers are signed binary words
`PDDec.Word = (pos, neg)` (value `bv pos − bv neg`); vectors are lists of words, matrices
lists of rows. This file adds:

* `wnorm` (`val_wnorm`, `width_wnorm`: width `Nat.size |z|`), `wabs`, and floor division by a
  binary natural `wdivN` (`val_wdivN : val (wdivN x n) = val x / bv n`, Lean's `Int.ediv`);
* `cStep T₀ Γn Γd X M g`, the cut on codes, with `d = |X|`: **`cStep_rep`**, if `X, M, g`
  represent `p, g` (`RepV`, `RepM`) then `cStep` represents `zStep T₀ Γn Γd p g` with
  normalized words; **`poly_cStep`**: `cStep` is a `Poly` bit-stack program.
-/

namespace Lemmata.PolyhedralPPAD.Performative

open Superstring.BitCode Superstring.BitCode.Poly Complexity PDDec
open Circ (normB bv_normB length_normB poly_normB)

/-! ### Signed words: normalization, absolute value, floor division -/

/-- The word with the same value and no spare digits. -/
def wnorm (x : Word) : Word :=
  if wpos (wneg x) then ([], normB (lowBits (wneg x))) else (normB (lowBits x), [])

theorem val_wnorm (x : Word) : val (wnorm x) = val x := by
  unfold wnorm
  split
  · rename_i h
    rw [wpos_iff, val_neg] at h
    have := lowBits_ok (wneg x) (by rw [val_neg]; omega)
    rw [val_neg] at this
    simp only [val, bv_nil, bv_normB, Nat.cast_zero, zero_sub] at this ⊢
    omega
  · rename_i h
    rw [wpos_iff, val_neg] at h
    have := lowBits_ok x (by omega)
    simp only [val, bv_nil, bv_normB, Nat.cast_zero, sub_zero] at this ⊢
    omega

theorem width_wnorm (x : Word) : width (wnorm x) = Nat.size (val x).natAbs := by
  unfold wnorm
  split
  · rename_i h
    rw [wpos_iff, val_neg] at h
    have := lowBits_ok (wneg x) (by rw [val_neg]; omega)
    rw [val_neg] at this
    simp only [width, List.length_nil, length_normB]
    rw [show bv (lowBits (wneg x)) = (val x).natAbs by omega]
    simp
  · rename_i h
    rw [wpos_iff, val_neg] at h
    have := lowBits_ok x (by omega)
    simp only [width, List.length_nil, length_normB]
    rw [show bv (lowBits x) = (val x).natAbs by omega]
    simp

/-- `|x|`. -/
def wabs (x : Word) : Word := if wpos (wneg x) then wneg x else x

theorem val_wabs (x : Word) : val (wabs x) = |val x| := by
  unfold wabs
  split
  · rename_i h; rw [wpos_iff, val_neg] at h; rw [val_neg, abs_of_neg (by omega)]
  · rename_i h; rw [wpos_iff, val_neg] at h; rw [abs_of_nonneg (by omega)]

/-- `⌊x / n⌋` for a binary natural `n` (`0` if `n = 0`), as `Int.ediv`. -/
def wdivN (x : Word) (n : List Bool) : Word :=
  if wpos (wneg x) then ([], divB (addB (lowBits (wneg x)) (subB n [true])) n)
  else (divB (lowBits x) n, [])

@[simp] lemma val_nilW (y : List Bool) : val ([], y) = -(bv y : ℤ) := by simp [val]
@[simp] lemma val_Wnil (y : List Bool) : val (y, []) = (bv y : ℤ) := by simp [val]

theorem val_wdivN (x : Word) (n : List Bool) : val (wdivN x n) = val x / (bv n : ℤ) := by
  unfold wdivN
  split
  · rename_i h
    rw [wpos_iff, val_neg] at h
    have hl := lowBits_ok (wneg x) (by rw [val_neg]; omega)
    rw [val_neg] at hl
    obtain ⟨a, ha⟩ : ∃ a : ℕ, val x = Int.negSucc a :=
      ⟨(val x).natAbs - 1, by omega⟩
    have hb : bv (lowBits (wneg x)) = a + 1 := by rw [ha] at hl; omega
    rw [val_nilW, bv_divB, bv_addB, bv_subB, hb, ha, IntPoly.ediv_eq]
    have h1 : bv [true] = 1 := rfl
    rw [h1]
    by_cases hn : bv n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte, Int.negSucc_eq]
      have : a + 1 + (bv n - 1) = a + 1 * bv n := by omega
      rw [this, Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero hn)]
      push_cast; ring
  · rename_i h
    rw [wpos_iff, val_neg] at h
    have hl := lowBits_ok x (by omega)
    rw [val_Wnil, bv_divB, ← hl]
    push_cast; rfl

theorem width_wdivN_le (x : Word) (n : List Bool) :
    width (wdivN x n) ≤ width x + n.length + 2 := by
  unfold wdivN
  split
  · have h1 := length_divB_le (addB (lowBits (wneg x)) (subB n [true])) n
    have h2 := length_subB_le n [true]
    have h3 : (lowBits (wneg x)).length ≤ width x := by
      unfold lowBits; simp only [width, wneg]
      exact (List.length_take_le _ _).trans (by omega)
    simp only [width, List.length_nil, length_addB, List.length_cons] at h1 h2 h3 ⊢
    omega
  · have h1 := length_divB_le (lowBits x) n
    have h3 : (lowBits x).length ≤ width x := by
      unfold lowBits; exact (List.length_take_le _ _).trans le_rfl
    simp only [width, List.length_nil] at h1 h3 ⊢
    omega

/-! ### Vectors and matrices of words -/

/-- Entry `i` of a code vector (default `0`). -/
def vAt (v : List Word) (i : ℕ) : Word := v.getD i zw
/-- Entry `(i, j)` of a code matrix (rows; default `0`). -/
def mAt (M : List (List Word)) (i j : ℕ) : Word := (M.getD i []).getD j zw
/-- `Σ_{j<d} f j`. -/
def wsumR (d : ℕ) (f : ℕ → Word) : Word := wsum ((List.range d).map f)

/-- `X` represents `v`: length `d`, entries with values `v i`. -/
def RepV {d : ℕ} (X : List Word) (v : Fin d → ℤ) : Prop :=
  X.length = d ∧ ∀ i : Fin d, val (vAt X i) = v i

/-- `M` represents `A` row by row. -/
def RepM {d : ℕ} (M : List (List Word)) (A : Fin d → Fin d → ℤ) : Prop :=
  M.length = d ∧ (∀ r ∈ M, r.length = d) ∧ ∀ i j : Fin d, val (mAt M i j) = A i j

/-- The binary natural `k`. -/
def nB (k : ℕ) : List Bool := (natW k).1

@[simp] theorem bv_nB (k : ℕ) : bv (nB k) = k := by
  have := val_natW k
  simpa [val, natW, nB] using this

theorem val_wsumR (d : ℕ) (f : ℕ → Word) :
    val (wsumR d f) = ∑ i : Fin d, val (f i.val) := val_range d f

/-! ### The cut on codes -/

/-- `H = Mᵀg`. -/
def cAdj (d : ℕ) (M : List (List Word)) (g : List Word) : List Word :=
  (List.range d).map (fun i => wsumR d (fun j => wmul (mAt M j i) (vAt g j)))

/-- `F = Σ|M_ij|`, a binary natural. -/
def cF (d : ℕ) (M : List (List Word)) : List Bool :=
  lowBits (wsumR d (fun i => wsumR d (fun j => wabs (mAt M i j))))

/-- `T = T₀ + size F`. -/
def cPrec (T₀ d : ℕ) (M : List (List Word)) : ℕ := T₀ + (normB (cF d M)).length

/-- `S = max(⌊√(Q·4^T)⌋, 1)`. -/
def cNorm (d T : ℕ) (H : List Word) : List Bool :=
  let s := sqrtB (mulB (lowBits (wsumR d (fun i => wmul (vAt H i) (vAt H i)))) (powBits (2 * T)))
  if zeroB s then [true] else s

/-- `B = ⌊√(⌊d²4^T/(d²−1)⌋)⌋`. -/
def cBeta (d T : ℕ) : List Bool :=
  sqrtB (divB (mulB (nB (d * d)) (powBits (2 * T))) (nB (d * d - 1)))

/-- `U_i = (MH)_i`. -/
def cU (d : ℕ) (M : List (List Word)) (H : List Word) (i : ℕ) : Word :=
  wsumR d (fun j => wmul (mAt M i j) (vAt H j))

/-- New center coordinate `X_i + ⌊−U_i2^T/(S(d+1))⌋`. -/
def cCenter (d T : ℕ) (S : List Bool) (Xi Ui : Word) : Word :=
  wnorm (wadd Xi (wdivN (wneg (wmul Ui (powBits T, []))) (mulB S (nB (d + 1)))))

/-- New matrix entry `⌊Γₙ(BM_ij(d+1)S² + (d2^T − B(d+1))U_iH_j4^T) / (Γ_d2^T(d+1)S²)⌋`. -/
def cEntry (Γn : Word) (Γd : List Bool) (d T : ℕ) (S B : List Bool) (Mij Ui Hj : Word) : Word :=
  wnorm (wdivN
    (wmul Γn (wadd (wmul (wmul (wmul (B, []) Mij) (natW (d + 1))) (mulB S S, []))
      (wmul (wmul (wmul (wadd (wmul (natW d) (powBits T, [])) (wneg (wmul (B, []) (natW (d + 1)))))
        Ui) Hj) (powBits (2 * T), []))))
    (mulB (mulB (mulB Γd (powBits T)) (nB (d + 1))) (mulB S S)))

/-- **The integer central cut on codes**, `d = |X|`; every output word is normalized. -/
def cStep (T₀ : ℕ) (Γn : Word) (Γd : List Bool) (X : List Word) (M : List (List Word))
    (g : List Word) : List Word × List (List Word) :=
  let d := X.length
  let H := cAdj d M g
  let T := cPrec T₀ d M
  let S := cNorm d T H
  let B := cBeta d T
  ((List.range d).map (fun i => cCenter d T S (vAt X i) (cU d M H i)),
    (List.range d).map (fun i => (List.range d).map (fun j =>
      cEntry Γn Γd d T S B (mAt M i j) (cU d M H i) (vAt H j))))

/-! ### Correctness -/

section Rep

variable {d : ℕ}

lemma vAt_range {f : ℕ → Word} {i : ℕ} (hi : i < d) : vAt ((List.range d).map f) i = f i := by
  simp [vAt, hi]

lemma mAt_range {f : ℕ → ℕ → Word} {i j : ℕ} (hi : i < d) (hj : j < d) :
    mAt ((List.range d).map (fun i => (List.range d).map (f i))) i j = f i j := by
  simp [mAt, hi, hj]

theorem cAdj_rep {M : List (List Word)} {g : List Word} {A : Fin d → Fin d → ℤ}
    {gv : Fin d → ℤ} (hM : RepM M A) (hg : RepV g gv) : RepV (cAdj d M g) (zAdj A gv) := by
  refine ⟨by simp [cAdj], fun i => ?_⟩
  rw [cAdj, vAt_range i.2, val_wsumR]
  simp only [val_mul, zAdj]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hM.2.2 j i, hg.2 j]

theorem bv_cF {M : List (List Word)} {A : Fin d → Fin d → ℤ} (hM : RepM M A) :
    bv (cF d M) = ∑ i, ∑ j, (A i j).natAbs := by
  have hv : val (wsumR d (fun i => wsumR d (fun j => wabs (mAt M i j)))) =
      ((∑ i, ∑ j, (A i j).natAbs : ℕ) : ℤ) := by
    rw [val_wsumR]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [val_wsumR]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [val_wabs, hM.2.2 i j]
  have := lowBits_ok _ (by rw [hv]; positivity)
  unfold cF
  rw [hv] at this
  exact_mod_cast this

theorem cPrec_eq {T₀ : ℕ} {M : List (List Word)} {A : Fin d → Fin d → ℤ} (hM : RepM M A) :
    cPrec T₀ d M = zPrec T₀ A := by
  rw [cPrec, zPrec, length_normB, bv_cF hM]

theorem bv_cNorm {T : ℕ} {H : List Word} {Hv : Fin d → ℤ} (hH : RepV H Hv) :
    bv (cNorm d T H) = zNorm T Hv := by
  have hv : val (wsumR d (fun i => wmul (vAt H i) (vAt H i))) = ∑ i, Hv i ^ 2 := by
    rw [val_wsumR]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [val_mul, hH.2 i, sq]
  have hq : (bv (lowBits (wsumR d (fun i => wmul (vAt H i) (vAt H i)))) : ℤ) = ∑ i, Hv i ^ 2 := by
    rw [lowBits_ok _ (by rw [hv]; positivity), hv]
  have hq' : bv (lowBits (wsumR d (fun i => wmul (vAt H i) (vAt H i)))) =
      (∑ i, Hv i ^ 2).toNat := by omega
  unfold cNorm zNorm
  simp only
  have hs : bv (sqrtB (mulB (lowBits (wsumR d (fun i => wmul (vAt H i) (vAt H i))))
      (powBits (2 * T)))) = Nat.sqrt ((∑ i, Hv i ^ 2).toNat * 4 ^ T) := by
    rw [bv_sqrtB, bv_mulB, hq', bv_powBits, pow_mul]; norm_num
  split
  · rename_i h
    rw [zeroB_eq] at h; simp only [decide_eq_true_eq] at h
    rw [hs] at h; rw [h]; rfl
  · rename_i h
    rw [zeroB_eq] at h; simp only [decide_eq_true_eq] at h
    rw [hs] at h ⊢; omega

theorem bv_cBeta (T : ℕ) : bv (cBeta d T) = zBeta (Fin d) T := by
  rw [cBeta, zBeta, bv_sqrtB, bv_divB, bv_mulB, bv_nB, bv_nB, bv_powBits, pow_mul,
    Fintype.card_fin]
  norm_num [sq]

/-- **`cStep` represents `zStep`.** -/
theorem cStep_rep {T₀ : ℕ} {Γn : Word} {Γd : List Bool} {X : List Word} {M : List (List Word)}
    {g : List Word} {p : ZState (Fin d)} {gv : Fin d → ℤ} (hX : RepV X p.1) (hM : RepM M p.2)
    (hg : RepV g gv) :
    RepV (cStep T₀ Γn Γd X M g).1 (zStep T₀ (val Γn) (bv Γd) p gv).1 ∧
    RepM (cStep T₀ Γn Γd X M g).2 (zStep T₀ (val Γn) (bv Γd) p gv).2 := by
  have hH := cAdj_rep hM hg
  have hT := cPrec_eq (T₀ := T₀) hM
  have hS := bv_cNorm (T := cPrec T₀ d M) hH
  have hB := bv_cBeta (d := d) (cPrec T₀ d M)
  rw [hT] at hS hB
  have hU : ∀ i : Fin d, val (cU d M (cAdj d M g) i) =
      ∑ j, p.2 i j * zAdj p.2 gv j := by
    intro i; rw [cU, val_wsumR]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [val_mul, hM.2.2 i j, hH.2 j]
  have hd : X.length = d := hX.1
  refine ⟨⟨by simp [cStep, hd], fun i => ?_⟩, ⟨by simp [cStep, hd], ?_, fun i j => ?_⟩⟩
  · simp only [cStep, hd]
    rw [vAt_range i.2, cCenter, val_wnorm, val_add, val_wdivN, val_neg, val_mul, hU i, hX.2 i]
    simp only [val_Wnil, bv_powBits, bv_mulB, bv_nB, hT, hS]
    simp only [zStep, Fintype.card_fin]
    push_cast
    congr 2
  · intro r hr
    simp only [cStep, hd, List.mem_map, List.mem_range] at hr
    obtain ⟨i, -, rfl⟩ := hr
    simp
  · simp only [cStep, hd]
    rw [mAt_range i.2 j.2, cEntry, val_wnorm, val_wdivN]
    simp only [val_mul, val_add, val_neg, val_natW, val_Wnil, hU i, hM.2.2 i j, hH.2 j,
      bv_powBits, bv_mulB, bv_nB, hT, hS, hB]
    simp only [zStep, Fintype.card_fin]
    push_cast
    exact congrArg₂ (· / ·) (by rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]; ring)
      (by ring)

end Rep

/-! ### Polynomial time -/

section Poly

variable {α : Type} [Coded α]

@[fun_prop] theorem poly_lowBitsFn {f : α → Word} (hf : Poly f) : Poly (fun a => lowBits (f a)) :=
  poly_lowBits.comp hf

@[fun_prop] theorem poly_wnorm {f : α → Word} (hf : Poly f) : Poly (fun a => wnorm (f a)) := by
  unfold wnorm; fun_prop

@[fun_prop] theorem poly_wabs {f : α → Word} (hf : Poly f) : Poly (fun a => wabs (f a)) := by
  unfold wabs; fun_prop

@[fun_prop] theorem poly_wdivN {f : α → Word} {n : α → List Bool} (hf : Poly f) (hn : Poly n) :
    Poly (fun a => wdivN (f a) (n a)) := by
  unfold wdivN; fun_prop

@[fun_prop] theorem poly_vAt {v : α → List Word} {i : α → ℕ} (hv : Poly v) (hi : Poly i) :
    Poly (fun a => vAt (v a) (i a)) := by
  unfold vAt; fun_prop

@[fun_prop] theorem poly_mAt {M : α → List (List Word)} {i j : α → ℕ} (hM : Poly M) (hi : Poly i)
    (hj : Poly j) : Poly (fun a => mAt (M a) (i a) (j a)) := by
  unfold mAt; fun_prop

theorem poly_rangeMap {β : Type} [Coded β] {f : α → ℕ → β} {d : α → ℕ}
    (hf : Poly (fun q : α × ℕ => f q.1 q.2)) (hd : Poly d) :
    Poly (fun a => (List.range (d a)).map (f a)) :=
  Circ.mapFnC hf (Poly.range.comp hd)

theorem poly_wsumR {f : α → ℕ → Word} {d : α → ℕ} (hf : Poly (fun q : α × ℕ => f q.1 q.2))
    (hd : Poly d) : Poly (fun a => wsumR (d a) (f a)) := by
  unfold wsumR; exact poly_sum (poly_rangeMap hf hd)

@[fun_prop] theorem poly_nB {k : α → ℕ} (hk : Poly k) : Poly (fun a => nB (k a)) := by
  unfold nB; exact fst.comp (poly_natW hk)

theorem poly_cAdj : Poly (fun q : ℕ × List (List Word) × List Word => cAdj q.1 q.2.1 q.2.2) := by
  unfold cAdj
  refine poly_rangeMap ?_ fst
  refine poly_wsumR ?_ (fst.comp fst)
  fun_prop

theorem poly_cF : Poly (fun q : ℕ × List (List Word) => cF q.1 q.2) := by
  unfold cF
  refine poly_lowBits.comp (poly_wsumR ?_ fst)
  refine poly_wsumR ?_ (fst.comp fst)
  fun_prop

theorem poly_cPrec : Poly (fun q : ℕ × ℕ × List (List Word) => cPrec q.1 q.2.1 q.2.2) := by
  unfold cPrec
  have := poly_cF
  fun_prop

set_option maxHeartbeats 1000000 in
theorem poly_cNorm : Poly (fun q : ℕ × ℕ × List Word => cNorm q.1 q.2.1 q.2.2) := by
  unfold cNorm; simp only
  have h : Poly (fun q : ℕ × ℕ × List Word =>
      wsumR q.1 (fun i => wmul (vAt q.2.2 i) (vAt q.2.2 i))) :=
    poly_wsumR (by fun_prop) fst
  fun_prop

theorem poly_cBeta : Poly (fun q : ℕ × ℕ => cBeta q.1 q.2) := by
  unfold cBeta; fun_prop

@[fun_prop] theorem poly_cCenter {d T : α → ℕ} {S : α → List Bool} {Xi Ui : α → Word}
    (hd : Poly d) (hT : Poly T) (hS : Poly S) (hX : Poly Xi) (hU : Poly Ui) :
    Poly (fun a => cCenter (d a) (T a) (S a) (Xi a) (Ui a)) := by
  unfold cCenter; fun_prop

@[fun_prop] theorem poly_cEntry {Γn : α → Word} {Γd : α → List Bool} {d T : α → ℕ}
    {S B : α → List Bool} {Mij Ui Hj : α → Word} (h1 : Poly Γn) (h2 : Poly Γd) (hd : Poly d)
    (hT : Poly T) (hS : Poly S) (hB : Poly B) (hM : Poly Mij) (hU : Poly Ui) (hH : Poly Hj) :
    Poly (fun a => cEntry (Γn a) (Γd a) (d a) (T a) (S a) (B a) (Mij a) (Ui a) (Hj a)) := by
  unfold cEntry; fun_prop

theorem poly_cU : Poly (fun q : (ℕ × List (List Word) × List Word) × ℕ =>
    cU q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  unfold cU
  exact poly_wsumR (by fun_prop) (fst.comp fst)

attribute [local irreducible] cU cAdj cPrec cNorm cBeta

@[fun_prop] theorem poly_cUFn {d i : α → ℕ} {M : α → List (List Word)} {H : α → List Word}
    (hd : Poly d) (hM : Poly M) (hH : Poly H) (hi : Poly i) :
    Poly (fun a => cU (d a) (M a) (H a) (i a)) :=
  poly_cU.comp ((hd.pair (hM.pair hH)).pair hi)

@[fun_prop] theorem poly_cAdjFn {d : α → ℕ} {M : α → List (List Word)} {g : α → List Word}
    (hd : Poly d) (hM : Poly M) (hg : Poly g) : Poly (fun a => cAdj (d a) (M a) (g a)) :=
  poly_cAdj.comp (hd.pair (hM.pair hg))

@[fun_prop] theorem poly_cPrecFn {T₀ d : α → ℕ} {M : α → List (List Word)}
    (h0 : Poly T₀) (hd : Poly d) (hM : Poly M) : Poly (fun a => cPrec (T₀ a) (d a) (M a)) :=
  poly_cPrec.comp (h0.pair (hd.pair hM))

@[fun_prop] theorem poly_cNormFn {d T : α → ℕ} {H : α → List Word}
    (hd : Poly d) (hT : Poly T) (hH : Poly H) : Poly (fun a => cNorm (d a) (T a) (H a)) :=
  poly_cNorm.comp (hd.pair (hT.pair hH))

@[fun_prop] theorem poly_cBetaFn {d T : α → ℕ} (hd : Poly d) (hT : Poly T) :
    Poly (fun a => cBeta (d a) (T a)) := poly_cBeta.comp (hd.pair hT)

/-- Inputs of one cut: `((T₀, Γn, Γd), (X, M), g)`. -/
abbrev CutIn := (ℕ × Word × List Bool) × (List Word × List (List Word)) × List Word

/-- **`cStep` is a polynomial-time bit-stack program.** -/
theorem poly_cStep :
    Poly (fun q : CutIn => cStep q.1.1 q.1.2.1 q.1.2.2 q.2.1.1 q.2.1.2 q.2.2) := by
  unfold cStep
  simp only
  refine Poly.pair (poly_rangeMap (by fun_prop) (by fun_prop)) ?_
  refine poly_rangeMap ?_ (by fun_prop)
  exact poly_rangeMap (by fun_prop) (by fun_prop)

end Poly

end Lemmata.PolyhedralPPAD.Performative
