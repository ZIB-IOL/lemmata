module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.CutRun

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# `lem:nonexp` end to end on binary codes

Manuscript: Appendix `app:algorithms`, `lem:nonexp` ("with polynomial-bit evaluations to
requested accuracy in the rational polytope model").

**Interface** (kept stable for the oracle adapters). Input `x = (I, e, C, νₙ, ν_d, D) : NxIn β`:
oracle data `I`, the center `c = C/2^e` (integer words `C`, `d = |C|`), `ν = νₙ/ν_d` and an
integer `D ≥ ‖x − c‖` on `X` (binary naturals). The code oracle
`Gc : (β × ℕ × ℕ) × List Word → List Word` is called as `Gc ((I, n, m), Y)` and returns
numerators over `2^m` of an answer at the point `Y/2^n`; it must be within `(d+1)2^{-m}` of
`q − S(P q)` (`nonexpC_spec`, `hacc`). Output `(n, X)`: the center `X/2^n`.

With `q = d(d+1)` the program `nonexpC` selects

* `T₀ = size(17920 q ν_d)`, `n = e + size(640 d² q ν_d)`, `Γₙ/Γ_d = (5q+1)/(5q)`
  (`δ = ν/16/(20q)`, `γ = 1 + 4δ/(ν/16)`, `sel_prec`), `Rₙ = 2^n(D + νₙ)` (`D₂ = D + νₙ − ν`);
* the budget `K = 4q·size(16(D+νₙ)ν_d) + 4 ≥ 2·ellCount d (D₂+ν) (ν/16)` (`ellCount_le_selK`);
* the oracle precision `m = size(128(d+1)(d+2)·A·16^K·ν_d²)`, `A = Σ|C_i| + D + νₙ`, so that
  `(d+1)2^{-m} ≤ ν²/(128(‖q − c‖ + D + νₙ))` at every center of the first `K` steps
  (`zRun_abs_le`, `center_dist_le`, `acc_of_bound`);

and returns the first center among the runs of lengths `j < K` whose oracle answer `G` passes
the integer test `16ν_d²ΣG_j² ≤ 9νₙ²4^m`, i.e. `‖G/2^m‖ ≤ 3ν/4` (`cTest_iff`).

* **`poly_nonexpC`**: for a `Poly` oracle, `nonexpC` is a `Poly` program.
* **`nonexpC_spec`**: the output center `q` satisfies `‖S(P q) − P q‖ ≤ ν`.
* `nonexp_count_round_loc`: `nonexp_count_round` with oracle accuracy needed only at the first
  `N` centers.

The program reruns the cut from the start for each `j < K` (`O(K²)` cuts and oracle calls);
the evaluation count of `lem:nonexp` is `nonexp_count_int`.
-/

namespace Lemmata.PolyhedralPPAD.Performative

open Module
open Superstring.BitCode Superstring.BitCode.Poly Complexity PDDec
open Circ (normB bv_normB length_normB poly_normB)
open scoped RealInnerProductSpace

/-! ### Parameter selection -/

/-- The bit size of a binary natural. -/
def szB (x : List Bool) : ℕ := (normB x).length

lemma szB_eq (x : List Bool) : szB x = Nat.size (bv x) := length_normB x

/-- `T₀ = size(17920·d(d+1)·ν_d)`. -/
def selT (d : ℕ) (νd : List Bool) : ℕ := szB (mulB (nB (17920 * (d * (d + 1)))) νd)

/-- `n' = size(640·d²·d(d+1)·ν_d)`; the precision is `n = e + n'`. -/
def selN (d : ℕ) (νd : List Bool) : ℕ := szB (mulB (nB (640 * (d * d) * (d * (d + 1)))) νd)

/-- The cut parameters `(T₀, 5q+1, 5q)`. -/
def selPar (d : ℕ) (νd : List Bool) : CutPar :=
  (selT d νd, natW (5 * (d * (d + 1)) + 1), nB (5 * (d * (d + 1))))

/-- `Rₙ = 2^n(D + νₙ)`. -/
def selR (n : ℕ) (D νn : List Bool) : Word := (mulB (powBits n) (addB D νn), [])

/-- The step budget `4q·size(16(D+νₙ)ν_d) + 4`. -/
def selK (d : ℕ) (D νn νd : List Bool) : ℕ :=
  4 * (d * (d + 1)) * szB (mulB (nB 16) (mulB (addB D νn) νd)) + 4

/-- The initial center `C·2^{n'}`. -/
def ctr0 (n' : ℕ) (C : List Word) : List Word := C.map (fun x => wmul x (powBits n', []))

/-- The initial matrix `Rₙ·I`. -/
def mat0 (d : ℕ) (R : Word) : List (List Word) :=
  (List.range d).map (fun i => (List.range d).map (fun j => if i = j then R else zw))

/-- The stopping test `16ν_d²ΣG_j² ≤ 9νₙ²4^m` on an oracle answer `G`. -/
def cTest (m : ℕ) (νn νd : List Bool) (g : List Word) : Bool :=
  !(gtB (mulB (nB 16) (mulB (mulB νd νd)
      (lowBits (wsumR g.length (fun i => wmul (vAt g i) (vAt g i))))))
    (mulB (nB 9) (mulB (mulB νn νn) (powBits (2 * m)))))

/-! ### The program -/

/-- Input `(I, e, C, νₙ, ν_d, D)`. -/
abbrev NxIn (β : Type) := β × ℕ × List Word × List Bool × List Bool × List Bool

/-- `A = Σ|C_i| + D + νₙ`. -/
def selA (C : List Word) (D νn : List Bool) : List Bool :=
  addB (lowBits (wsumR C.length (fun i => wabs (vAt C i)))) (addB D νn)

/-- The oracle precision `m = size(128(d+1)(d+2)·A·16^K·ν_d²)`. -/
def selM (d K : ℕ) (A νd : List Bool) : ℕ :=
  szB (mulB (nB (128 * ((d + 1) * (d + 2)))) (mulB (mulB A (powBits (4 * K))) (mulB νd νd)))

variable {β : Type} [Coded β]

/-- The precision `n = e + n'` of an input. -/
def nxN (x : NxIn β) : ℕ := x.2.1 + selN x.2.2.1.length x.2.2.2.2.1

/-- The step budget of an input. -/
def nxK (x : NxIn β) : ℕ := selK x.2.2.1.length x.2.2.2.2.2 x.2.2.2.1 x.2.2.2.2.1

/-- The oracle precision of an input. -/
def nxM (x : NxIn β) : ℕ :=
  selM x.2.2.1.length (nxK x) (selA x.2.2.1 x.2.2.2.2.2 x.2.2.2.1) x.2.2.2.2.1

/-- The center after `j` cuts; the oracle is asked at precision `(n, m)`. -/
def nxCenter (Gc : (β × ℕ × ℕ) × List Word → List Word) (x : NxIn β) (j : ℕ) : List Word :=
  (runC Gc (j, (x.1, nxN x, nxM x), selPar x.2.2.1.length x.2.2.2.2.1,
    (ctr0 (selN x.2.2.1.length x.2.2.2.2.1) x.2.2.1,
      mat0 x.2.2.1.length (selR (nxN x) x.2.2.2.2.2 x.2.2.2.1)))).1

/-- **`lem:nonexp` on codes**: the precision `n` and the first center passing the test. -/
def nonexpC (Gc : (β × ℕ × ℕ) × List Word → List Word) (x : NxIn β) : ℕ × List Word :=
  (nxN x, (((List.range (nxK x)).map (nxCenter Gc x)).filter
    (fun X => cTest (nxM x) x.2.2.2.1 x.2.2.2.2.1 (Gc ((x.1, nxN x, nxM x), X)))).headD [])

/-! ### Polynomial time -/

section Poly

variable {α : Type} [Coded α]

@[fun_prop] theorem poly_szB {f : α → List Bool} (hf : Poly f) : Poly (fun a => szB (f a)) := by
  unfold szB; exact Poly.length.comp (poly_normB.comp hf)

theorem poly_selT : Poly (fun p : ℕ × List Bool => selT p.1 p.2) := by
  unfold selT; fun_prop

theorem poly_selN : Poly (fun p : ℕ × List Bool => selN p.1 p.2) := by
  unfold selN; fun_prop

theorem poly_selPar : Poly (fun p : ℕ × List Bool => selPar p.1 p.2) := by
  unfold selPar
  have := poly_selT
  fun_prop

attribute [local irreducible] szB mulB nB powBits gtB lowBits wsumR addB in
theorem poly_selR : Poly (fun p : ℕ × List Bool × List Bool => selR p.1 p.2.1 p.2.2) := by
  unfold selR; fun_prop

attribute [local irreducible] szB mulB nB addB in
theorem poly_selK : Poly (fun p : ℕ × List Bool × List Bool × List Bool =>
    selK p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold selK; fun_prop

theorem poly_ctr0 : Poly (fun p : ℕ × List Word => ctr0 p.1 p.2) := by
  unfold ctr0; fun_prop

theorem poly_mat0 : Poly (fun p : ℕ × Word => mat0 p.1 p.2) := by
  unfold mat0
  refine poly_rangeMap ?_ (by fun_prop)
  refine poly_rangeMap ?_ (by fun_prop)
  fun_prop

attribute [local irreducible] szB mulB nB powBits gtB lowBits wsumR in
theorem poly_cTest : Poly (fun p : ℕ × List Bool × List Bool × List Word =>
    cTest p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold cTest
  have h : Poly (fun p : ℕ × List Bool × List Bool × List Word =>
      wsumR p.2.2.2.length (fun i => wmul (vAt p.2.2.2 i) (vAt p.2.2.2 i))) :=
    poly_wsumR (by fun_prop) (by fun_prop)
  fun_prop

end Poly

section PolyRun

attribute [local irreducible] selT selN selPar selR selK selA selM ctr0 mat0 cTest runC

theorem poly_selA : Poly (fun p : List Word × List Bool × List Bool => selA p.1 p.2.1 p.2.2) := by
  unfold selA
  have h : Poly (fun p : List Word × List Bool × List Bool =>
      wsumR p.1.length (fun i => wabs (vAt p.1 i))) := poly_wsumR (by fun_prop) (by fun_prop)
  fun_prop

attribute [local irreducible] szB mulB nB powBits in
theorem poly_selM : Poly (fun p : ℕ × ℕ × List Bool × List Bool =>
    selM p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold selM; fun_prop

theorem poly_nxN : Poly (fun x : NxIn β => nxN x) := by
  unfold nxN
  have := poly_selN
  fun_prop

theorem poly_nxK : Poly (fun x : NxIn β => nxK x) := by
  unfold nxK
  have := poly_selK
  fun_prop

theorem poly_nxM : Poly (fun x : NxIn β => nxM x) := by
  unfold nxM
  have := poly_selM
  have := poly_selA
  have := poly_nxK (β := β)
  fun_prop

theorem poly_nxCenter {Gc : (β × ℕ × ℕ) × List Word → List Word} (hGc : Poly Gc) :
    Poly (fun q : NxIn β × ℕ => nxCenter Gc q.1 q.2) := by
  unfold nxCenter
  have h1 := poly_runC hGc
  have h2 := poly_nxN (β := β)
  have h2' := poly_nxM (β := β)
  have h3 := poly_selPar
  have h4 := poly_selN
  have h5 := poly_ctr0
  have h6 := poly_mat0
  have h7 := poly_selR
  fun_prop

attribute [local irreducible] nxN nxK nxM in
/-- **The end-to-end program is polynomial time** for a `Poly` oracle. -/
theorem poly_nonexpC {Gc : (β × ℕ × ℕ) × List Word → List Word} (hGc : Poly Gc) :
    Poly (nonexpC Gc) := by
  unfold nonexpC
  have h1 := poly_nxCenter hGc
  have h2 := poly_nxN (β := β)
  have h2' := poly_nxM (β := β)
  have h3 := poly_nxK (β := β)
  have h4 := poly_cTest
  have hl : Poly (fun x : NxIn β => (List.range (nxK x)).map (nxCenter Gc x)) :=
    poly_rangeMap h1 h3
  have ht : Poly (fun q : NxIn β × List Word => cTest (nxM q.1) q.1.2.2.2.1 q.1.2.2.2.2.1
      (Gc ((q.1.1, nxN q.1, nxM q.1), q.2))) := by
    have h5 : Poly (fun q : NxIn β × List Word => (nxM q.1, q.1.2.2.2.1, q.1.2.2.2.2.1,
        Gc ((q.1.1, nxN q.1, nxM q.1), q.2))) := by fun_prop
    exact h4.comp h5
  have hf := filterFn ht hl
  exact h2.pair (headDWith.comp (hf.pair (const [])))

end PolyRun

/-! ### Parameter facts -/

section Facts

lemma selT_spec (d : ℕ) (νd : List Bool) : 17920 * (d * (d + 1)) * bv νd < 2 ^ selT d νd := by
  unfold selT; rw [szB_eq, bv_mulB, bv_nB]; exact Nat.lt_size_self _

lemma selN_spec (d : ℕ) (νd : List Bool) :
    640 * (d * d) * (d * (d + 1)) * bv νd < 2 ^ selN d νd := by
  unfold selN; rw [szB_eq, bv_mulB, bv_nB]; exact Nat.lt_size_self _

lemma val_selR (n : ℕ) (D νn : List Bool) :
    val (selR n D νn) = 2 ^ n * ((bv D : ℤ) + bv νn) := by
  simp [selR, val, bv_mulB, bv_powBits, bv_addB]

lemma selK_eq (d : ℕ) (D νn νd : List Bool) :
    selK d D νn νd = 4 * (d * (d + 1)) * Nat.size (16 * ((bv D + bv νn) * bv νd)) + 4 := by
  unfold selK; rw [szB_eq, bv_mulB, bv_mulB, bv_addB, bv_nB]

lemma log_le_size (N : ℕ) : Real.log N ≤ Nat.size N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · simp [h]
  have h1 : (N : ℝ) < 2 ^ Nat.size N := by exact_mod_cast Nat.lt_size_self N
  have h2 : Real.log N ≤ Real.log (2 ^ Nat.size N) :=
    Real.log_le_log (by exact_mod_cast h) h1.le
  rw [Real.log_pow] at h2
  have h3 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have h4 : (0 : ℝ) ≤ Nat.size N := by positivity
  nlinarith

/-- **The budget covers `lem:nonexp`'s count** with `D₂ + ν = D + νₙ`, `ν = νₙ/ν_d`. -/
theorem ellCount_le_selK (d : ℕ) (D νn νd : List Bool) (hνn : 0 < bv νn) (hνd : 0 < bv νd) :
    ellCount d ((bv D : ℝ) + bv νn) ((bv νn : ℝ) / bv νd / 16) * 2 ≤ selK d D νn νd := by
  have hn : (1 : ℝ) ≤ bv νn := by exact_mod_cast hνn
  have hd' : (1 : ℝ) ≤ bv νd := by exact_mod_cast hνd
  have hD0 : (0 : ℝ) ≤ bv D := by positivity
  have hν : (bv νn : ℝ) / bv νd ≤ bv νn := div_le_self (by positivity) hd'
  have hr : (0 : ℝ) < (bv νn : ℝ) / bv νd / 16 := by positivity
  have hrR : (bv νn : ℝ) / bv νd / 16 ≤ (bv D : ℝ) + bv νn := by
    have : (bv νn : ℝ) / bv νd / 16 ≤ (bv νn : ℝ) / bv νd := div_le_self (by positivity) (by norm_num)
    linarith
  have h1 := ellCount_le d hr hrR
  set N : ℕ := 16 * ((bv D + bv νn) * bv νd)
  have hRr : ((bv D : ℝ) + bv νn) / ((bv νn : ℝ) / bv νd / 16) ≤ N := by
    rw [div_le_iff₀ hr]
    simp only [N]; push_cast
    rw [show (16 : ℝ) * (((bv D : ℝ) + bv νn) * bv νd) * ((bv νn : ℝ) / bv νd / 16)
      = ((bv D : ℝ) + bv νn) * bv νn by field_simp]
    nlinarith
  have hpos : 0 < ((bv D : ℝ) + bv νn) / ((bv νn : ℝ) / bv νd / 16) := by positivity
  have h2 := (Real.log_le_log hpos hRr).trans (log_le_size N)
  have h3 : (ellCount d ((bv D : ℝ) + bv νn) ((bv νn : ℝ) / bv νd / 16) : ℝ)
      ≤ 2 * (d * (d + 1) * Nat.size N : ℕ) + 2 := by
    push_cast
    have : (0 : ℝ) ≤ 2 * (d : ℝ) * (d + 1) := by positivity
    nlinarith
  have h4 : ellCount d ((bv D : ℝ) + bv νn) ((bv νn : ℝ) / bv νd / 16)
      ≤ 2 * (d * (d + 1) * Nat.size N) + 2 := by exact_mod_cast h3
  rw [selK_eq]
  simp only [N] at h4
  nlinarith

end Facts

section Sem

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable {d : ℕ}

/-- **The integer stopping test is `‖G/2^m‖ ≤ 3ν/4`.** -/
theorem cTest_iff (b : OrthonormalBasis (Fin d) ℝ W) (m : ℕ) (νn νd : List Bool)
    (hνd : 0 < bv νd) {g : List Word} {w : Fin d → ℤ} (hg : RepV g w) :
    cTest m νn νd g = true ↔
      ‖toW b (fun j => (w j : ℚ) / 2 ^ m)‖ ≤ 3 * ((bv νn : ℝ) / bv νd) / 4 := by
  set Q : ℤ := ∑ i, w i * w i
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hv : val (wsumR g.length (fun i => wmul (vAt g i) (vAt g i))) = Q := by
    rw [hg.1, val_wsumR]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [val_mul, hg.2 i]
  have hb : (bv (lowBits (wsumR g.length (fun i => wmul (vAt g i) (vAt g i)))) : ℤ) = Q := by
    rw [lowBits_ok _ (by rw [hv]; exact hQ), hv]
  set q := bv (lowBits (wsumR g.length (fun i => wmul (vAt g i) (vAt g i))))
  have hqR : (q : ℝ) = (Q : ℝ) := by exact_mod_cast hb
  have hd' : (0 : ℝ) < bv νd := by exact_mod_cast hνd
  unfold cTest
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, gtB_eq, decide_eq_true_iff, not_lt]
  rw [bv_mulB, bv_mulB, bv_mulB, bv_mulB, bv_mulB, bv_mulB, bv_nB, bv_nB, bv_powBits]
  rw [← Nat.cast_le (α := ℝ)]
  have hn : 0 ≤ ‖toW b (fun j => (w j : ℚ) / 2 ^ m)‖ := norm_nonneg _
  rw [← sq_le_sq₀ hn (by positivity), norm_toW_sq]
  have e : ((∑ i, ((w i : ℚ) / 2 ^ m) ^ 2 : ℚ) : ℝ) = (Q : ℝ) / 4 ^ m := by
    simp only [Q]; push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_pow, show ((2 : ℝ) ^ m) ^ 2 = 4 ^ m by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num, sq]
  rw [e]
  push_cast
  rw [hqR, pow_mul, show ((2 : ℝ) ^ 2) = 4 by norm_num]
  rw [div_le_iff₀ (by positivity),
    show (3 * ((bv νn : ℝ) / bv νd) / 4) ^ 2 * 4 ^ m
      = 9 * ((bv νn : ℝ) * bv νn) * 4 ^ m / (16 * (bv νd : ℝ) ^ 2) by field_simp; ring,
    le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

end Sem

section Main

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
variable {d : ℕ}

/-- **The selected precision.** With `δ = ν/16/(20d(d+1))`, `28·2^{-T₀} + d²2^{-n} ≤ δ`. -/
theorem sel_prec (e : ℕ) (hd : 0 < d) (νn νd : List Bool) (hνn : 0 < bv νn) (hνd : 0 < bv νd) :
    28 / 2 ^ selT d νd + (d : ℝ) ^ 2 / 2 ^ (e + selN d νd)
      ≤ (bv νn : ℝ) / bv νd / 16 / (20 * d * (d + 1)) := by
  have hT := selT_spec d νd
  have hN := selN_spec d νd
  have hT' : (17920 * (d * (d + 1)) * bv νd : ℝ) < 2 ^ selT d νd := by exact_mod_cast hT
  have hN' : (640 * (d * d) * (d * (d + 1)) * bv νd : ℝ) < 2 ^ (e + selN d νd) := by
    have : (640 * (d * d) * (d * (d + 1)) * bv νd : ℝ) < 2 ^ selN d νd := by exact_mod_cast hN
    exact this.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn : (1 : ℝ) ≤ bv νn := by exact_mod_cast hνn
  have hdd : (1 : ℝ) ≤ bv νd := by exact_mod_cast hνd
  have h1 : 28 / (2 : ℝ) ^ selT d νd ≤ 28 / (17920 * (d * (d + 1)) * bv νd) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hT'.le
  have h2 : (d : ℝ) ^ 2 / 2 ^ (e + selN d νd) ≤ (d : ℝ) ^ 2 / (640 * (d * d) * (d * (d + 1)) * bv νd) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hN'.le
  have h3 : 28 / (17920 * ((d : ℝ) * (d + 1)) * bv νd)
      + (d : ℝ) ^ 2 / (640 * (d * d) * (d * (d + 1)) * bv νd)
      = 1 / (320 * (d * (d + 1)) * bv νd) := by
    field_simp; ring
  have h4 : 1 / (320 * ((d : ℝ) * (d + 1)) * bv νd) ≤ (bv νn : ℝ) / bv νd / 16 / (20 * d * (d + 1)) := by
    rw [show (bv νn : ℝ) / bv νd / 16 / (20 * d * (d + 1)) = bv νn / (320 * (d * (d + 1)) * bv νd) by
      field_simp; ring]
    exact div_le_div_of_nonneg_right hn (by positivity)
  linarith

lemma repV_ctr0 {n' : ℕ} {C : List Word} {c : Fin d → ℤ} (hC : RepV C c) :
    RepV (ctr0 n' C) (fun i => c i * 2 ^ n') := by
  refine ⟨by simp [ctr0, hC.1], fun i => ?_⟩
  have hi : (i : ℕ) < C.length := hC.1 ▸ i.2
  have : vAt (ctr0 n' C) i = wmul (vAt C i) (powBits n', []) := by
    simp [vAt, ctr0, hi]
  rw [this, val_mul, hC.2 i]
  simp [val, bv_powBits]

lemma repM_mat0 [DecidableEq (Fin d)] {R : Word} :
    RepM (mat0 d R) (fun i j : Fin d => if i = j then val R else 0) := by
  refine ⟨by simp [mat0], fun r hr => ?_, fun i j => ?_⟩
  · simp only [mat0, List.mem_map, List.mem_range] at hr
    obtain ⟨i, -, rfl⟩ := hr
    simp
  · unfold mat0
    rw [mAt_range i.2 j.2]
    by_cases h : i = j
    · subst h; simp
    · have : (i : ℕ) ≠ j := fun h' => h (Fin.ext h')
      simp [h, this]

lemma headD_mem {α : Type*} {l : List α} (h : l ≠ []) (a : α) : l.headD a ∈ l := by
  cases l with
  | nil => exact absurd rfl h
  | cons x l => simp

/-- **`lem:nonexp` with inexact cuts needed only at the first `N` centers** (`N` the count).
Localizes `nonexp_count_round`: the stopping rule also accepts every point that is not one
of the first `N` centers, so the cut and stop arguments are used only at those centers. -/
theorem nonexp_count_round_loc (hd : 0 < finrank ℝ W) {X : Set W} (hcpt : IsCompact X)
    (hX : Convex ℝ X) {P : W → W} (hP : ∀ a, P a ∈ X ∧ ∀ w ∈ X, ⟪a - P a, w - P a⟫ ≤ 0)
    {c : W} {D₂ : ℝ} (hD : ∀ x ∈ X, ‖x - c‖ ≤ D₂) {S : W → W} (hS : Set.MapsTo S X X)
    (hnx : ∀ x ∈ X, ∀ y ∈ X, ‖S x - S y‖ ≤ ‖x - y‖) {ν : ℝ} (hν : 0 < ν) {vt : W → W} {δ : ℝ}
    (hδ : 0 ≤ δ) (hδr : δ ≤ ν / 16 / (20 * finrank ℝ W * (finrank ℝ W + 1)))
    {p : ℕ → W × (W →L[ℝ] W)} (hp : IsRoundRun vt c (D₂ + ν) (ν / 16) δ p)
    (hacc : ∀ k < ellCount (finrank ℝ W) (D₂ + ν) (ν / 16) * 2,
      ‖vt (p k).1 - ((p k).1 - S (P (p k).1))‖ ≤ ν ^ 2 / (128 * (ν + ‖(p k).1 - c‖ + D₂))) :
    ∃ k < ellCount (finrank ℝ W) (D₂ + ν) (ν / 16) * 2,
      ‖vt (p k).1‖ ≤ 3 * ν / 4 ∧ ‖S (P (p k).1) - P (p k).1‖ ≤ ν := by
  set N := ellCount (finrank ℝ W) (D₂ + ν) (ν / 16) * 2
  obtain ⟨z, hz, hfix⟩ := exists_fixed_nonexp hcpt hX ⟨P c, (hP c).1⟩ hS hnx
  have hU := comp_proj_nonexp hP hnx
  have hUz : S (P z) = z := by rw [proj_fix hP hz, hfix]
  have hD₂ : 0 ≤ D₂ := (norm_nonneg _).trans (hD z hz)
  obtain ⟨k, hk, hstop⟩ := ell_stop_round_count (g := vt)
    (stop := fun q => ‖vt q‖ ≤ 3 * ν / 4 ∨ ∀ j < N, (p j).1 ≠ q) (c := c) (z := z)
    (R := D₂ + ν) (r := ν / 16) hd (by positivity) (by linarith [hD z hz]) hδ hδr
    (fun q hq => by
      simp only [not_or, not_forall, not_not] at hq
      obtain ⟨hq', j, hj, rfl⟩ := hq
      have hq'' : 3 * ν / 4 < ‖vt (p j).1‖ := lt_of_not_ge hq'
      refine ⟨fun h0 => by rw [h0, norm_zero] at hq''; linarith, fun y hy => ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      have := (inexact_cut (U := fun q => S (P q)) hU hUz hν (hD z hz) (hacc j hj) hq'' hy).2
      rw [← neg_sub, inner_neg_right]
      linarith) hp
  have hsmall : ‖vt (p k).1‖ ≤ 3 * ν / 4 := by
    rcases hstop with h | h
    · exact h
    · exact absurd rfl (h k hk)
  exact ⟨k, hk, hsmall, stop_good hP hS (inexact_stop hν hD₂ (hacc k hk) hsmall)⟩

lemma bv_selA {C : List Word} {c : Fin d → ℤ} (hC : RepV C c) (D νn : List Bool) :
    (bv (selA C D νn) : ℤ) = ∑ i, |c i| + bv D + bv νn := by
  have hv : val (wsumR C.length (fun i => wabs (vAt C i))) = ∑ i, |c i| := by
    rw [hC.1, val_wsumR]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [val_wabs, hC.2 i]
  unfold selA
  rw [bv_addB, bv_addB]
  push_cast
  rw [lowBits_ok _ (by rw [hv]; exact Finset.sum_nonneg fun i _ => abs_nonneg _), hv]
  ring

lemma selM_spec (d K : ℕ) (A νd : List Bool) :
    128 * ((d + 1) * (d + 2)) * (bv A * 2 ^ (4 * K) * (bv νd * bv νd)) < 2 ^ selM d K A νd := by
  unfold selM; rw [szB_eq, bv_mulB, bv_mulB, bv_mulB, bv_mulB, bv_nB, bv_powBits]
  exact Nat.lt_size_self _

/-- Coordinates of every center of the integer run (including the initial one). -/
theorem zRun_abs_le [DecidableEq (Fin d)] (b : OrthonormalBasis (Fin d) ℝ W)
    (hd : 0 < finrank ℝ W) (hcard : Fintype.card (Fin d) = finrank ℝ W) {n m T₀ : ℕ}
    (hT : 1 ≤ T₀) {Γn : ℤ} {Γd : ℕ} (hΓ : 0 < Γd) {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ)
    (hγ : (((Γn : ℚ) / Γd : ℚ) : ℝ) = 1 + 4 * δ / r)
    (hacc : 28 / 2 ^ T₀ + (Fintype.card (Fin d) : ℝ) ^ 2 / 2 ^ n ≤ δ)
    (G : (Fin d → ℤ) → Fin d → ℤ) (X₀ : Fin d → ℤ) {Rn : ℤ} (hR : 0 ≤ Rn) (hδr : δ ≤ r / 8)
    (hδR : δ ≤ (Rn : ℝ) / 2 ^ n) (k : ℕ) (i : Fin d) :
    |(zRun T₀ Γn Γd G X₀ Rn k).1 i| ≤ (∑ i, |X₀ i| + Rn) * 11 ^ k := by
  cases k with
  | zero =>
    simp only [zRun, pow_zero, mul_one]
    have : |X₀ i| ≤ ∑ i, |X₀ i| :=
      Finset.single_le_sum (f := fun i => |X₀ i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  | succ k =>
    exact (zRun_bits (m := m) b hd hcard hT hΓ hr hδ hγ hacc G X₀ hR hδr hδR k).1 i

lemma sel_delta {d : ℕ} (hd : 0 < d) {ν : ℝ} (hν : 0 < ν) :
    ν / 16 / (20 * d * (d + 1)) ≤ ν / 16 / 8 ∧ ν / 16 / (20 * d * (d + 1)) ≤ ν := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h8 : (8 : ℝ) ≤ 20 * d * (d + 1) := by nlinarith
  have h1 : ν / 16 / (20 * d * (d + 1)) ≤ ν / 16 / 8 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) h8
  exact ⟨h1, h1.trans (by linarith)⟩

omit [FiniteDimensional ℝ W] in
/-- Distance of a center to `c'` from coordinate bounds. -/
lemma center_dist_le (b : OrthonormalBasis (Fin d) ℝ W) {Z : Fin d → ℤ} {n k K : ℕ}
    (hk : k ≤ K) {M : ℝ} (hZ : ∀ i, |(Z i : ℝ)| ≤ M * 11 ^ k) {c' : W} {A Dν : ℝ}
    (hM : M / 2 ^ n ≤ A) (hc : ‖c'‖ ≤ A) (hDν : Dν ≤ A) :
    ‖toW b (fun i => (Z i : ℚ) / 2 ^ n) - c'‖ + Dν ≤ (d + 2) * A * 16 ^ K := by
  have hA : 0 ≤ A := (norm_nonneg _).trans hc
  have h11 : (11 : ℝ) ^ k ≤ 16 ^ K :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num) k).trans (pow_le_pow_right₀ (by norm_num) hk)
  have h16 : (1 : ℝ) ≤ 16 ^ K := one_le_pow₀ (by norm_num)
  have hi : ∀ i, |((((Z i : ℚ) / 2 ^ n : ℚ)) : ℝ)| ≤ A * 16 ^ K := by
    intro i
    push_cast
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
    calc |(Z i : ℝ)| / 2 ^ n ≤ M * 11 ^ k / 2 ^ n := by gcongr; exact hZ i
      _ = M / 2 ^ n * 11 ^ k := by ring
      _ ≤ A * 11 ^ k := by gcongr
      _ ≤ A * 16 ^ K := by gcongr
  have h1 : ‖toW b (fun i => (Z i : ℚ) / 2 ^ n)‖ ≤ d * (A * 16 ^ K) := by
    refine (norm_toW_le b _).trans ?_
    calc ∑ i, |((((Z i : ℚ) / 2 ^ n : ℚ)) : ℝ)| ≤ ∑ _i : Fin d, A * 16 ^ K :=
          Finset.sum_le_sum fun i _ => hi i
      _ = _ := by simp
  have hq := norm_sub_le (toW b (fun i => (Z i : ℚ) / 2 ^ n)) c'
  have : A ≤ A * 16 ^ K := le_mul_of_one_le_right hA h16
  nlinarith

/-- `(d+1)2^{-m}` is within the accuracy `ν²/(128B)` when `B ≤ (d+2)A16^K`. -/
lemma acc_of_bound {d K m : ℕ} {A B νn νd : ℝ} (hνn : 1 ≤ νn) (hνd : 0 < νd) (hB0 : 0 < B)
    (hB : B ≤ (d + 2) * A * 16 ^ K)
    (hm : 128 * ((d + 1) * (d + 2)) * (A * 2 ^ (4 * K) * (νd * νd)) < 2 ^ m) :
    (d + 1) / 2 ^ m ≤ (νn / νd) ^ 2 / (128 * B) := by
  have h4 : (2 : ℝ) ^ (4 * K) = 16 ^ K := by rw [pow_mul]; norm_num
  rw [h4] at hm
  rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hνd' : 0 < νd * νd := by positivity
  have e : (νn / νd) ^ 2 * 2 ^ m = νn ^ 2 * 2 ^ m / (νd * νd) := by field_simp
  rw [e, le_div_iff₀ hνd']
  have h1 : (d + 1) * (128 * B) * (νd * νd)
      ≤ (d + 1) * (128 * ((d + 2) * A * 16 ^ K)) * (νd * νd) := by gcongr
  have h2 : (1 : ℝ) ≤ νn ^ 2 := by nlinarith
  have h3 : (0 : ℝ) < 2 ^ m := by positivity
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **`lem:nonexp` end to end on codes.** Input `(I, e, C, νₙ, ν_d, D)` with `C` representing
`c`, `ν = νₙ/ν_d > 0` and `X ⊆ B̄(c/2^e, D)`. The oracle, asked at a point `Y/2^n` with
precision `m`, answers `G n m Y/2^m` within `(d+1)2^{-m}` of `q − S(P q)`. The output `(n, X)`
represents a center `q = Y/2^n` with `‖S(P q) − P q‖ ≤ ν`. -/
theorem nonexpC_spec [DecidableEq (Fin d)] (b : OrthonormalBasis (Fin d) ℝ W)
    (hd : 0 < finrank ℝ W) (hcard : d = finrank ℝ W) {X : Set W} (hcpt : IsCompact X)
    (hX : Convex ℝ X) {P : W → W} (hP : ∀ a, P a ∈ X ∧ ∀ w ∈ X, ⟪a - P a, w - P a⟫ ≤ 0)
    {S : W → W} (hS : Set.MapsTo S X X) (hnx : ∀ x ∈ X, ∀ y ∈ X, ‖S x - S y‖ ≤ ‖x - y‖)
    (Gc : (β × ℕ × ℕ) × List Word → List Word) (I : β) (e : ℕ) {C : List Word}
    {c : Fin d → ℤ} (hC : RepV C c) {νn νd D : List Bool} (hνn : 0 < bv νn) (hνd : 0 < bv νd)
    (hD : ∀ x ∈ X, ‖x - toW b (fun i => (c i : ℚ) / 2 ^ e)‖ ≤ bv D)
    {G : ℕ → ℕ → (Fin d → ℤ) → Fin d → ℤ}
    (hGc : ∀ n m Y v, RepV Y v → RepV (Gc ((I, n, m), Y)) (G n m v))
    (hacc : ∀ n m (Y : Fin d → ℤ),
      ‖toW b (fun j => (G n m Y j : ℚ) / 2 ^ m) - (toW b (fun i => (Y i : ℚ) / 2 ^ n)
          - S (P (toW b (fun i => (Y i : ℚ) / 2 ^ n))))‖ ≤ (d + 1) / 2 ^ m) :
    ∃ Y : Fin d → ℤ, RepV (nonexpC Gc (I, e, C, νn, νd, D)).2 Y ∧
      ‖S (P (toW b (fun i => (Y i : ℚ) / 2 ^ (nonexpC Gc (I, e, C, νn, νd, D)).1)))
        - P (toW b (fun i => (Y i : ℚ) / 2 ^ (nonexpC Gc (I, e, C, νn, νd, D)).1))‖
        ≤ (bv νn : ℝ) / bv νd := by
  set x : NxIn β := (I, e, C, νn, νd, D)
  set ν : ℝ := (bv νn : ℝ) / bv νd with hνdef
  have hd0 : 0 < d := hcard ▸ hd
  have hν : 0 < ν := by positivity
  have hνle : ν ≤ bv νn := div_le_self (by positivity) (by exact_mod_cast hνd)
  set n' := selN d νd
  set n := e + n'
  have hnx' : nxN x = n := by simp [x, nxN, hC.1, n, n']
  set K := selK d D νn νd
  have hKx : nxK x = K := by simp [x, nxK, hC.1, K]
  set A := selA C D νn
  set m := selM d K A νd
  have hmx : nxM x = m := by simp [x, nxM, hC.1, hKx, m, A]
  set Par := selPar d νd
  set T₀ := Par.1
  set Γn : ℤ := val Par.2.1
  set Γd : ℕ := bv Par.2.2
  have hΓn : Γn = 5 * (d * (d + 1)) + 1 := by simp [Γn, Par, selPar]
  have hΓd : Γd = 5 * (d * (d + 1)) := by simp [Γd, Par, selPar]
  set Rn : ℤ := 2 ^ n * ((bv D : ℤ) + bv νn)
  set X₀ : Fin d → ℤ := fun i => c i * 2 ^ n'
  set δ : ℝ := ν / 16 / (20 * finrank ℝ W * (finrank ℝ W + 1))
  have hδ : 0 ≤ δ := by positivity
  have hdR : (finrank ℝ W : ℝ) = d := by rw [hcard]
  have hγ : (((Γn : ℚ) / Γd : ℚ) : ℝ) = 1 + 4 * δ / (ν / 16) := by
    simp only [δ, hdR, hΓn, hΓd]; push_cast; field_simp; ring
  have hprec : 28 / 2 ^ T₀ + (d : ℝ) ^ 2 / 2 ^ n ≤ δ := by
    have := sel_prec e hd0 νn νd hνn hνd
    simp only [δ, hdR]; exact this
  have hT : 1 ≤ T₀ := by
    have h := selT_spec d νd
    have : 0 < 17920 * (d * (d + 1)) * bv νd := by positivity
    by_contra h'
    have h0 : T₀ = 0 := by omega
    simp only [T₀, Par, selPar] at h0
    rw [h0] at h; omega
  have hΓ : 0 < Γd := by rw [hΓd]; positivity
  have hdec : (fun i => ((X₀ i : ℤ) : ℚ) / 2 ^ n) = fun i => (c i : ℚ) / 2 ^ e := by
    funext i; simp only [X₀, n]; push_cast; rw [pow_add]; field_simp
  set c' := toW b (fun i => (c i : ℚ) / 2 ^ e)
  have hRn : (((Rn : ℚ) / 2 ^ n : ℚ) : ℝ) = (bv D + bv νn - ν) + ν := by
    simp only [Rn]; push_cast; field_simp; ring
  have hRn' : (Rn : ℝ) / 2 ^ n = bv D + bv νn := by simp only [Rn]; push_cast; field_simp
  have hD0 : (0 : ℝ) ≤ bv D := by positivity
  have hRn0 : 0 ≤ Rn := by positivity
  have hδ' := sel_delta hd0 hν
  have hδr8 : δ ≤ ν / 16 / 8 := by simp only [δ, hdR]; exact hδ'.1
  have hδR : δ ≤ (Rn : ℝ) / 2 ^ n := by
    have : δ ≤ ν := by simp only [δ, hdR]; exact hδ'.2
    rw [hRn']; linarith
  have hcard' : Fintype.card (Fin d) = finrank ℝ W := by rw [Fintype.card_fin]; exact hcard
  have hprec' : 28 / 2 ^ T₀ + (Fintype.card (Fin d) : ℝ) ^ 2 / 2 ^ n ≤ δ := by
    rw [Fintype.card_fin]; exact hprec
  -- the code run represents the integer run
  have hrep : ∀ j, RepV (nxCenter Gc x j) (zRun T₀ Γn Γd (G n m) X₀ Rn j).1 := by
    intro j
    have hM : RepM (mat0 d (selR n D νn)) (zRun T₀ Γn Γd (G n m) X₀ Rn 0).2 := by
      have := repM_mat0 (d := d) (R := selR n D νn)
      rw [val_selR] at this
      exact this
    have h := runC_rep b hd hcard (n := n) Par hT hΓ (r := ν / 16) (by positivity) hδ hγ hprec
      Gc (I, n, m) (hGc n m) (X₀ := X₀) (Rn := Rn) hRn0 hδr8 hδR
      (ctr0 n' C, mat0 d (selR n D νn)) (repV_ctr0 hC) hM j
    have hx : nxCenter Gc x j
        = (runC Gc (j, (I, n, m), Par, (ctr0 n' C, mat0 d (selR n D νn)))).1 := by
      simp only [nxCenter, x, hnx', hmx, hC.1, Par, n']
    rw [hx]; exact h.1
  -- an oracle on `W`
  classical
  let vt : W → W := fun q =>
    if h : ∃ Y : Fin d → ℤ, toW b (fun i => (Y i : ℚ) / 2 ^ n) = q
    then toW b (fun j => (G n m h.choose j : ℚ) / 2 ^ m) else q - S (P q)
  have hvt : ∀ Y : Fin d → ℤ, vt (toW b (fun i => (Y i : ℚ) / 2 ^ n))
      = toW b (fun j => (G n m Y j : ℚ) / 2 ^ m) := by
    intro Y
    have h : ∃ Y' : Fin d → ℤ, toW b (fun i => (Y' i : ℚ) / 2 ^ n)
        = toW b (fun i => (Y i : ℚ) / 2 ^ n) := ⟨Y, rfl⟩
    simp only [vt, h, ↓reduceDIte]
    have := toW_injective b h.choose_spec
    have hY : h.choose = Y := by
      funext i
      have := congrFun this i
      have h2 : (2 : ℚ) ^ n ≠ 0 := by positivity
      exact_mod_cast (div_left_inj' h2).1 this
    rw [hY]
  -- the run is a rounded run
  have hp := zRun_isRoundRun b hd hcard' hT hΓ (by positivity) hδ hγ hprec' (g := vt)
    (G := G n m) (fun Y => hvt Y) X₀ Rn
  rw [hRn] at hp
  rw [hdec] at hp
  -- accuracy at the centers of the first `K` steps
  set Ac : ℤ := ∑ i, |c i|
  have hAc : 0 ≤ Ac := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hAz : (bv A : ℤ) = Ac + bv D + bv νn := bv_selA hC D νn
  have hAR : (bv A : ℝ) = Ac + bv D + bv νn := by exact_mod_cast hAz
  have hX₀ : (∑ i, |X₀ i| : ℝ) / 2 ^ n ≤ Ac := by
    have e1 : (∑ i, |(X₀ i : ℝ)|) = 2 ^ n' * Ac := by
      simp only [X₀, Ac]; push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n'), mul_comm]
    rw [e1, div_le_iff₀ (by positivity)]
    have h1 : (2 : ℝ) ^ n' ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (0 : ℝ) ≤ Ac := by exact_mod_cast hAc
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left h1 h2
  have hc' : ‖c'‖ ≤ bv A := by
    refine (norm_toW_le b _).trans ?_
    have : (∑ i, |((((c i : ℚ) / 2 ^ e : ℚ)) : ℝ)|) ≤ Ac := by
      simp only [Ac]; push_cast
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)]
      exact div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))
    rw [hAR]; linarith
  have hM : ((∑ i, |X₀ i| + Rn : ℤ) : ℝ) / 2 ^ n ≤ bv A := by
    push_cast
    rw [add_div, hRn', hAR]
    have := hX₀; linarith
  have hDA : (bv D : ℝ) + bv νn ≤ bv A := by
    rw [hAR]; have : (0 : ℝ) ≤ Ac := by exact_mod_cast hAc
    linarith
  have hdist : ∀ k ≤ K, ‖toW b (fun i => ((zRun T₀ Γn Γd (G n m) X₀ Rn k).1 i : ℚ) / 2 ^ n) - c'‖
      + (bv D + bv νn) ≤ (d + 2) * bv A * 16 ^ K := by
    intro k hk
    refine center_dist_le b hk (fun i => ?_) hM hc' hDA
    have := zRun_abs_le (m := m) b hd hcard' hT hΓ (by positivity : (0 : ℝ) < ν / 16) hδ hγ
      hprec' (G n m) X₀ hRn0 hδr8 hδR k i
    exact_mod_cast this
  have hm : (128 * ((d + 1) * (d + 2)) * (bv A * 2 ^ (4 * K) * (bv νd * bv νd)) : ℝ)
      < 2 ^ m := by
    exact_mod_cast selM_spec d K A νd
  have hνn1 : (1 : ℝ) ≤ bv νn := by exact_mod_cast hνn
  have hνd0 : (0 : ℝ) < bv νd := by exact_mod_cast hνd
  have haccK : ∀ k ≤ K,
      ‖vt (toW b (fun i => ((zRun T₀ Γn Γd (G n m) X₀ Rn k).1 i : ℚ) / 2 ^ n))
        - (toW b (fun i => ((zRun T₀ Γn Γd (G n m) X₀ Rn k).1 i : ℚ) / 2 ^ n)
          - S (P (toW b (fun i => ((zRun T₀ Γn Γd (G n m) X₀ Rn k).1 i : ℚ) / 2 ^ n))))‖
        ≤ ν ^ 2 / (128 * (ν + ‖toW b (fun i => ((zRun T₀ Γn Γd (G n m) X₀ Rn k).1 i : ℚ)
          / 2 ^ n) - c'‖ + (bv D + bv νn - ν))) := by
    intro k hk
    rw [hvt]
    refine (hacc n m _).trans ?_
    have hB := hdist k hk
    rw [show ∀ B : ℝ, ν + B + (bv D + bv νn - ν) = B + (bv D + bv νn) from fun B => by ring]
    exact acc_of_bound hνn1 hνd0 (by positivity) hB hm
  have hacc' : ∀ k < ellCount (finrank ℝ W) (bv D + bv νn - ν + ν) (ν / 16) * 2,
      ‖vt (toW b (fun i => ((zRun T₀ Γn Γd (G n m) X₀ Rn k).1 i : ℚ) / 2 ^ n))
        - (toW b (fun i => ((zRun T₀ Γn Γd (G n m) X₀ Rn k).1 i : ℚ) / 2 ^ n)
          - S (P (toW b (fun i => ((zRun T₀ Γn Γd (G n m) X₀ Rn k).1 i : ℚ) / 2 ^ n))))‖
        ≤ ν ^ 2 / (128 * (ν + ‖toW b (fun i => ((zRun T₀ Γn Γd (G n m) X₀ Rn k).1 i : ℚ)
          / 2 ^ n) - c'‖ + (bv D + bv νn - ν))) := by
    intro k hk
    refine haccK k ?_
    have := ellCount_le_selK d D νn νd hνn hνd
    rw [← hcard, show (bv D : ℝ) + bv νn - ν + ν = bv D + bv νn by ring] at hk
    exact (lt_of_lt_of_le hk this).le
  -- some center passes the test
  have hD' : ∀ y ∈ X, ‖y - c'‖ ≤ bv D + bv νn - ν := by
    intro y hy; have := hD y hy; linarith
  obtain ⟨k, hk, hstop, -⟩ := nonexp_count_round_loc hd hcpt hX hP hD' hS hnx hν hδ le_rfl hp
    hacc'
  have hkK : k < K := by
    have := ellCount_le_selK d D νn νd hνn hνd
    rw [← hcard, show (bv D : ℝ) + bv νn - ν + ν = bv D + bv νn by ring] at hk
    exact lt_of_lt_of_le hk this
  set L := ((List.range K).map (nxCenter Gc x)).filter
    (fun X => cTest m νn νd (Gc ((I, n, m), X)))
  have hout : nonexpC Gc x = (n, L.headD []) := by
    simp only [nonexpC, hnx', hmx, hKx, L, x]
  have hkL : nxCenter Gc x k ∈ L := by
    simp only [L, List.mem_filter, List.mem_map, List.mem_range]
    refine ⟨⟨k, hkK, rfl⟩, ?_⟩
    rw [cTest_iff b m νn νd hνd (hGc n m _ _ (hrep k)), ← hvt]
    exact hstop
  have hmem := headD_mem (List.ne_nil_of_mem hkL) []
  simp only [L, List.mem_filter, List.mem_map, List.mem_range] at hmem
  obtain ⟨⟨j, hjK, hj⟩, htest⟩ := hmem
  rw [hout]
  refine ⟨(zRun T₀ Γn Γd (G n m) X₀ Rn j).1, hj ▸ hrep j, ?_⟩
  set Z := (zRun T₀ Γn Γd (G n m) X₀ Rn j).1
  rw [← hj, cTest_iff b m νn νd hνd (hGc n m _ _ (hrep j)), ← hvt] at htest
  have hD₂ : (0 : ℝ) ≤ bv D + bv νn - ν := by linarith
  have hacZ := haccK j hjK.le
  exact stop_good hP hS (inexact_stop hν hD₂ hacZ htest)

end Main

end Lemmata.PolyhedralPPAD.Performative
