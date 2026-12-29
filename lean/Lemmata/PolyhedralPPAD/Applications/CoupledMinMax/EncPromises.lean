module

public import Lemmata.PolyhedralPPAD.Applications.CoupledMinMax.EncSound

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Coupled min–max: promises of the encoded instances, and general parameters

Manuscript: `thm:minmax` (all rational `γ > 0`, `0 < δ ≤ 2aq`, `G = 2γq`, `L = 2γ`,
`ε = 4aγqδ`, `B = γd/2`; and the example `γ = 1/q`, `δ = a`, `L = 2`) and `thm:bounded`
(`B = G = 1`, `L = 2`, `δ = a`, `ε = 2a²`), "It remains to check the promises".

* `payoff_taylor`: the sharp first-order expansion `|f(p') − f(p) − ⟨∇f(p), p'−p⟩| ≤
  γ ‖p'−p‖² = (L/2) ‖p'−p‖²` on all of `ℝ^{2d}`.
* `qmulE`: exact product of rational witness entries (`qval_qmulE`), `Poly`.
* `mmG a γ δ`: the encoded instance for arbitrary rational `γ`, `δ` (inputs), with the
  parameters of `thm:minmax` computed from them and from `q = ⌈√d⌉`; `mmG1`, `mmG2` from the
  codes of `thm:core`, `Poly` in `(l, γ, δ)`.
* `MMInst.Promises I n`: the promises of BCCF Problems 1 and 4 stated on the encoded data
  (with the instance's own rational `ε, δ, G, L, B`): `ε, δ > 0`, `{g ≤ 0} ≠ ∅`, `g ∈ [−1,1]`
  on the cube, `|f| ≤ B`, `f` is `G`-Lipschitz, first-order expansion with remainder
  `≤ (L/2)‖·‖²` (the gradient circuits compute the gradient), the gradient is `L`-Lipschitz,
  and the local regime `δ < √(2ε/L)`, all on the cube `[0,1]^d × [0,1]^d`.
* **`minmax_promises`**: the promises of `mmE1/mmB1/mmG1` and `mmE2/mmB2/mmG2`, `Gδ = ε/(2a)`,
  concavity in `y` and diameter for `thm:bounded`, a strict point of `{g ≤ 0}` for class (2).
* **`minmax_general`**: `thm:minmax` for all allowed rational `γ`, `δ`, encoded: `Poly`
  builders and decoders, promises, soundness from End-of-Line at one rational gap.
* **Nonvacuity** (`quad_local_approx`, `quad_local`, `mm{G,E,B}_sol_approx`,
  `mm{G,E,B}_nonvacuous`, **`minmax_nonvacuous_of_vi`**): an approximate (resp. exact) VI
  solution `x` of the core instance gives the solution `(x, x)` (resp. `(x/q, x/q)`) of every
  encoded instance. Existence of such solutions, with rational witnesses, and the discharge of
  the antecedents: `EncWitness`.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.MinMax

open Complexity (bv QEnt qval mulB bv_mulB)
open Superstring.BitCode
open Asm OutF OutE PDBin

/-! ### The sharp Taylor bound for `f = γ (y−x)ᵀ M x` -/

section Taylor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- `|(b−a)ᵀ M a| ≤ ‖a‖² + ‖b‖²` (distinct pairs use disjoint variables). -/
theorem remainder_sharp (M : Matching ι) (a b : ι → ℝ) :
    |dot (b - a) (M.apply a)| ≤ dot a a + dot b b := by
  rw [M.dot_apply']
  have h1 : ∀ i, |(b - a) i * a (M.s i)| ≤ (b i ^ 2 + a i ^ 2 + a (M.s i) ^ 2) := by
    intro i
    simp only [Pi.sub_apply, abs_le]
    constructor <;> nlinarith [sq_nonneg (b i - a i + a (M.s i)), sq_nonneg (b i - a i - a (M.s i)),
      sq_nonneg (b i + a i)]
  have hsum : ∑ i ∈ M.targets, (b i ^ 2 + a i ^ 2 + a (M.s i) ^ 2) ≤ dot a a + dot b b := by
    have h2 := M.sum_targets_add_sum_sources_le (fun i => a i ^ 2 + b i ^ 2)
      (fun i => by positivity)
    simp only [sum_add_distrib] at h2 ⊢
    have hb : ∑ i ∈ M.targets, b (M.s i) ^ 2 ≥ 0 := sum_nonneg fun i _ => by positivity
    have ha : dot a a = ∑ i, a i ^ 2 := by simp [dot, _root_.sq]
    have hb' : dot b b = ∑ i, b i ^ 2 := by simp [dot, _root_.sq]
    rw [ha, hb']
    linarith
  exact ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => h1 i)).trans hsum

/-- **First-order expansion** of `f = γ (y−x)ᵀ M x` with remainder `≤ γ‖p'−p‖²`, everywhere:
the explicit gradient `(gradX, gradY)` is the gradient, with constant `L/2` for `L = 2γ`. -/
theorem payoff_taylor {γ : ℝ} (hγ : 0 ≤ γ) (M : Matching ι) (x y x' y' : ι → ℝ) :
    |payoff γ M x' y' - payoff γ M x y
        - (dot (gradX γ M x y) (x' - x) + dot (gradY γ M x) (y' - y))|
      ≤ γ * (dot (x' - x) (x' - x) + dot (y' - y) (y' - y)) := by
  have e := payoff_expand γ M x y (x' - x) (y' - y)
  rw [add_sub_cancel, add_sub_cancel] at e
  rw [e, show payoff γ M x y + dot (gradX γ M x y) (x' - x) + dot (gradY γ M x) (y' - y)
      + γ * dot (y' - y - (x' - x)) (M.apply (x' - x)) - payoff γ M x y
      - (dot (gradX γ M x y) (x' - x) + dot (gradY γ M x) (y' - y))
      = γ * dot (y' - y - (x' - x)) (M.apply (x' - x)) by ring, abs_mul, abs_of_nonneg hγ]
  exact mul_le_mul_of_nonneg_left (remainder_sharp M _ _) hγ

end Taylor

/-! ### Rational arithmetic on witness entries -/

/-- The product of two rational witness entries. -/
def qmulE (r s : QEnt) : QEnt := ((xor r.1.1 s.1.1, mulB r.1.2 s.1.2), mulB r.2 s.2)

@[simp] lemma qval_qmulE (r s : QEnt) : qval (qmulE r s) = qval r * qval s := by
  rcases r with ⟨⟨sr, nr⟩, dr⟩
  rcases s with ⟨⟨ss, ns⟩, ds⟩
  simp only [qmulE, qval, bv_mulB]
  cases sr <;> cases ss <;> simp only [Bool.xor_false, Bool.xor_true, Bool.not_false,
    Bool.not_true, Bool.false_eq_true, ite_false, ite_true] <;> push_cast <;>
    rw [div_mul_div_comm] <;> ring

theorem poly_qmulE : Poly (fun p : QEnt × QEnt => qmulE p.1 p.2) := by
  unfold qmulE; fun_prop

/-- A natural number given in binary, as a witness entry. -/
def natQ (qb : List Bool) : QEnt := ((false, qb), [true])

@[simp] lemma qval_natQ (qb : List Bool) : qval (natQ qb) = bv qb := by simp [natQ, qval]

/-- `d/2`. -/
def halfQ (d : ℕ) : QEnt := ((false, Circ.bitsL d d), [false, true])

@[simp] lemma qval_halfQ (d : ℕ) : qval (halfQ d) = (d : ℚ) / 2 := by
  simp [halfQ, qval, bv_bitsL_self]

/-! ### The encoded instances for arbitrary rational `γ`, `δ` -/

/-- **`thm:minmax` instance data for given rational `γ`, `δ`**: payoff `γ (y−x)ᵀ M x`, its
gradient, the band `K` (`q = 1` in `g`), and `ε = 4aγqδ`, `δ`, `G = 2γq`, `L = 2γ`,
`B = γ d/2` with `q = ⌈√d⌉` computed in binary. -/
def mmG (a : ℚ) (γ δ : QEnt) (d : ℕ) (src : List ℕ) (R : List PRowE) : MMInst :=
  (d, payG γ src, gradG γ src, bandE d R (wnOf a) (wdOf a) [true],
    qmulE (qOfRat (4 * a)) (qmulE γ (qmulE (natQ (qbOf d)) δ)), δ,
    qmulE (qOfRat 2) (qmulE γ (natQ (qbOf d))), qmulE (qOfRat 2) γ, qmulE γ (halfQ d))

/-- Class (1), from the code of `thm:core` and the inputs `γ`, `δ`. -/
noncomputable def mmG1 (a : ℚ) (p : List Bool × QEnt × QEnt) : MMInst :=
  mmG a p.2.1 p.2.2 (build1 p.1).2.1 (build1 p.1).2.2.2.2.1 (rows1 (build1 p.1))

/-- Class (2), from the binary code of `thm:core` and the inputs `γ`, `δ`. -/
noncomputable def mmG2 (a : ℚ) (p : List Bool × QEnt × QEnt) : MMInst :=
  mmG a p.2.1 p.2.2 (hardB p.1).1 (hardB p.1).2.2.2.1 (rows2 (hardB p.1))

open Superstring.BitCode.Poly in
theorem poly_mmG (a : ℚ) :
    Poly (fun p : (QEnt × QEnt) × ℕ × List ℕ × List PRowE =>
      mmG a p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) := by
  have hq := poly_qbOf
  have hp := poly_payG
  have hg := poly_gradG
  have hb := poly_bandE
  have hm := poly_qmulE
  unfold mmG natQ halfQ; fun_prop

open Superstring.BitCode.Poly in
attribute [local irreducible] OutE.build1 PDBin.hardB rows1 rows2 mmG in
theorem poly_mmG1 (a : ℚ) : Poly (mmG1 a) := by
  unfold mmG1
  have hc : Poly (fun p : List Bool × QEnt × QEnt => build1 p.1) := poly_build1.comp fst
  exact (poly_mmG a).comp (snd.pair (((fst.comp snd).comp hc).pair
    (((fst.comp (snd.comp (snd.comp (snd.comp snd)))).comp hc).pair (poly_rows1.comp hc))))

open Superstring.BitCode.Poly in
attribute [local irreducible] OutE.build1 PDBin.hardB rows1 rows2 mmG in
theorem poly_mmG2 (a : ℚ) : Poly (mmG2 a) := by
  unfold mmG2
  have hc : Poly (fun p : List Bool × QEnt × QEnt => hardB p.1) := poly_hardB.comp fst
  exact (poly_mmG a).comp (snd.pair ((fst.comp hc).pair
    (((fst.comp (snd.comp (snd.comp snd))).comp hc).pair (poly_rows2.comp hc))))

section Generic

variable {n d : ℕ} {src : List ℕ} {Rr : List PRowE} {R : List (ARow (Fin n))}
  {M : Matching (Fin n)} {ρ : ℚ}

lemma mmG_pay (hsrc : SrcOK src M) (a : ℚ) (γ δ : QEnt) (x y : Fin n → ℝ) :
    (mmG a γ δ d src Rr).pay x y = payoff (qval γ : ℝ) M x y :=
  payG_val hsrc x y γ

lemma mmG_grad (hsrc : SrcOK src M) (a : ℚ) (γ δ : QEnt) (x y : Fin n → ℝ) (i : Fin n) :
    (mmG a γ δ d src Rr).grad x y i = gradX (qval γ : ℝ) M x y i ∧
    (mmG a γ δ d src Rr).grad x y (n + i) = gradY (qval γ : ℝ) M x i :=
  gradG_val hsrc x y γ i

lemma mmG_con {a : ℚ} (hR : RowsOK d Rr R a) (γ δ : QEnt) (x y : Fin n → ℝ) :
    (mmG a γ δ d src Rr).con x y = gOf (bandRows R (a : ℝ) 1) x y := by
  have := hR [true] (by decide) x y
  show gE (bandE d Rr (wnOf a) (wdOf a) [true]) x y = _
  simpa using this

lemma mmG_eps (a : ℚ) (γ δ : QEnt) :
    ((mmG a γ δ d src Rr).eps : ℝ) = 4 * a * qval γ * ⌈Real.sqrt d⌉₊ * qval δ := by
  simp only [MMInst.eps, mmG, qval_qmulE, qval_qOfRat, qval_natQ, bv_qbOf]; push_cast; ring

lemma mmG_del (a : ℚ) (γ δ : QEnt) : (mmG a γ δ d src Rr).del = qval δ := rfl

lemma mmG_lipG (a : ℚ) (γ δ : QEnt) :
    ((mmG a γ δ d src Rr).lipG : ℝ) = 2 * qval γ * ⌈Real.sqrt d⌉₊ := by
  simp only [MMInst.lipG, mmG, qval_qmulE, qval_qOfRat, qval_natQ, bv_qbOf]; push_cast; ring

lemma mmG_smL (a : ℚ) (γ δ : QEnt) : ((mmG a γ δ d src Rr).smL : ℝ) = 2 * qval γ := by
  simp only [MMInst.smL, mmG, qval_qmulE, qval_qOfRat]; push_cast; ring

lemma mmG_bndB (a : ℚ) (γ δ : QEnt) :
    ((mmG a γ δ d src Rr).bndB : ℝ) = qval γ * (d / 2) := by
  simp only [MMInst.bndB, mmG, qval_qmulE, qval_halfQ]; push_cast; ring

/-- **`thm:minmax` soundness of encoded data for all allowed rational `γ`, `δ`**:
`γ > 0`, `0 < δ ≤ 2aq`. -/
theorem mmG_sound (hd : d = n) (hsrc : SrcOK src M) (hR : RowsOK d Rr R (ρ / 128))
    {Sol : List Bool → Prop} {dec : List QEnt → List Bool}
    (hs : MMSound R M ρ Sol dec) {γ δ : QEnt} (hγ : 0 < qval γ) (hδ : 0 < qval δ)
    (hδq : (qval δ : ℝ) ≤ 2 * ((ρ : ℝ) / 128) * ⌈Real.sqrt n⌉₊) (xs ys : List QEnt)
    (h : (mmG (ρ / 128) γ δ d src Rr).Sol n (ptOf xs n) (ptOf ys n)) : Sol (dec xs) := by
  subst hd
  refine hs (qval γ : ℝ) (qval δ : ℝ) (by exact_mod_cast hγ) (by exact_mod_cast hδ) hδq xs ys ?_
  have e1 : (fun u v => (mmG (ρ / 128) γ δ d src Rr).pay u v) = payoff (qval γ : ℝ) M :=
    funext fun u => funext fun v => mmG_pay hsrc _ _ _ u v
  have e2 : {p : (Fin d → ℝ) × (Fin d → ℝ) | (mmG (ρ / 128) γ δ d src Rr).con p.1 p.2 ≤ 0} =
      {p | gOf (bandRows R ((ρ : ℝ) / 128) 1) p.1 p.2 ≤ 0} := by
    ext p; simp only [Set.mem_setOf_eq]; rw [mmG_con hR]; push_cast; rfl
  have e3 := mmG_eps (d := d) (src := src) (Rr := Rr) (ρ / 128) γ δ
  push_cast at e3
  have h' := h
  unfold MMInst.Sol at h'
  rw [e1, e2, e3, mmG_del] at h'
  exact h'

end Generic

/-! ### The promises, stated on encoded data -/

namespace MMInst

variable (I : MMInst)

/-- The `x`-block of the gradient circuits. -/
noncomputable def gX {n : ℕ} (x y : Fin n → ℝ) : Fin n → ℝ := fun i => I.grad x y i
/-- The `y`-block of the gradient circuits. -/
noncomputable def gY {n : ℕ} (x y : Fin n → ℝ) : Fin n → ℝ := fun i => I.grad x y (n + i)

/-- **The promises of LR-LocalMinMax-JC** (BCCF Problems 1 and 4) for encoded data on
`[0,1]^n × [0,1]^n`, with the instance's own rational parameters: `ε, δ > 0`; `K = {g ≤ 0}` is
nonempty; `g ∈ [−1, 1]` on the cube; `|f| ≤ B`; `f` is `G`-Lipschitz; the gradient circuits
give a first-order expansion of `f` with remainder `≤ (L/2)‖·‖²`; the gradient is
`L`-Lipschitz; the local regime `δ < √(2ε/L)`. -/
def Promises (n : ℕ) : Prop :=
  0 < (I.eps : ℝ) ∧ 0 < (I.del : ℝ) ∧
  (∃ x y : Fin n → ℝ, I.con x y ≤ 0) ∧
  (∀ x y : Fin n → ℝ, x ∈ cube (Fin n) → y ∈ cube (Fin n) → -1 ≤ I.con x y ∧ I.con x y ≤ 1) ∧
  (∀ x y : Fin n → ℝ, x ∈ cube (Fin n) → y ∈ cube (Fin n) → |I.pay x y| ≤ I.bndB) ∧
  (∀ x y x' y' : Fin n → ℝ, x ∈ cube (Fin n) → y ∈ cube (Fin n) → x' ∈ cube (Fin n) →
    y' ∈ cube (Fin n) → |I.pay x y - I.pay x' y'|
      ≤ I.lipG * Real.sqrt (dot (x - x') (x - x') + dot (y - y') (y - y'))) ∧
  (∀ x y x' y' : Fin n → ℝ, x ∈ cube (Fin n) → y ∈ cube (Fin n) → x' ∈ cube (Fin n) →
    y' ∈ cube (Fin n) →
    |I.pay x' y' - I.pay x y - (dot (I.gX x y) (x' - x) + dot (I.gY x y) (y' - y))|
      ≤ I.smL / 2 * (dot (x' - x) (x' - x) + dot (y' - y) (y' - y))) ∧
  (∀ x y x' y' : Fin n → ℝ, x ∈ cube (Fin n) → y ∈ cube (Fin n) → x' ∈ cube (Fin n) →
    y' ∈ cube (Fin n) →
    dot (I.gX x y - I.gX x' y') (I.gX x y - I.gX x' y')
      + dot (I.gY x y - I.gY x' y') (I.gY x y - I.gY x' y')
      ≤ I.smL ^ 2 * (dot (x - x') (x - x') + dot (y - y') (y - y'))) ∧
  (I.del : ℝ) < Real.sqrt (2 * I.eps / I.smL)

end MMInst

/-- The rows' band `g` has range `[−1,1]` on the cube for every `q ≥ 1`. -/
def RangeOK {n : ℕ} (R : List (ARow (Fin n))) (a : ℝ) : Prop :=
  ∀ q : ℝ, 1 ≤ q → ∀ x y : Fin n → ℝ, x ∈ cube (Fin n) → y ∈ cube (Fin n) →
    -1 ≤ gOf (bandRows R a q) x y ∧ gOf (bandRows R a q) x y ≤ 1

section GenericPromises

variable {n d : ℕ} {src : List ℕ} {Rr : List PRowE} {R : List (ARow (Fin n))}
  {M : Matching (Fin n)}

lemma ceil_sqrt_ge (n : ℕ) : Real.sqrt n ≤ (⌈Real.sqrt n⌉₊ : ℝ) := Nat.le_ceil _

lemma ceil_sqrt_one {n : ℕ} (hn : 0 < n) : (1 : ℝ) ≤ (⌈Real.sqrt n⌉₊ : ℝ) := by
  exact_mod_cast ceil_sqrt_pos hn

lemma ceil_sqrt_sq {n : ℕ} : (n : ℝ) ≤ (⌈Real.sqrt n⌉₊ : ℝ) ^ 2 := by
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (ceil_sqrt_ge n) 2
  rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at h

/-- `{g ≤ 0} ≠ ∅` from a point of `P` (the point `(x/q, x/q)` of `K'`). -/
lemma con_nonempty {a q : ℝ} (ha : 0 ≤ a) (hq : 0 < q) (hne : (polyOf R).Nonempty) :
    ∃ x y : Fin n → ℝ, gOf (bandRows R a q) x y ≤ 0 := by
  obtain ⟨z, hz⟩ := hne
  refine ⟨q⁻¹ • z, q⁻¹ • z, (gOf_bandRows_iff hq _ _).2 ?_⟩
  have e : q • q⁻¹ • z = z := by rw [smul_smul, mul_inv_cancel₀ hq.ne', one_smul]
  refine ⟨by rw [e]; exact hz, by rw [e]; exact hz, fun i => ?_⟩
  simp [ha]

lemma gX_eq_of {I : MMInst} {γ : ℝ}
    (h : ∀ (x y : Fin n → ℝ) (i : Fin n), I.grad x y i = gradX γ M x y i ∧
      I.grad x y (n + i) = gradY γ M x i) (x y : Fin n → ℝ) :
    I.gX x y = gradX γ M x y ∧ I.gY x y = gradY γ M x :=
  ⟨funext fun i => (h x y i).1, funext fun i => (h x y i).2⟩

lemma gX_eq_of' {I : MMInst} {GX GY : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    (h : ∀ (x y : Fin n → ℝ) (i : Fin n), I.grad x y i = GX x y i ∧
      I.grad x y (n + i) = GY x y i) (x y : Fin n → ℝ) :
    I.gX x y = GX x y ∧ I.gY x y = GY x y :=
  ⟨funext fun i => (h x y i).1, funext fun i => (h x y i).2⟩

/-- Promises shared by the quadratic-linear instances: payoff `payoff γ M`, gradient
`(gradX, gradY)`, constraint `gOf (bandRows R a 1)`, with `G ≥ 2γq`, `L ≥ 2γ`, `B ≥ γ n/2`. -/
theorem promises_quad {I : MMInst} {γ a : ℝ} (hγ : 0 < γ) (ha : 0 < a)
    (hpay : ∀ x y : Fin n → ℝ, I.pay x y = payoff γ M x y)
    (hgrad : ∀ (x y : Fin n → ℝ) (i : Fin n), I.grad x y i = gradX γ M x y i ∧
      I.grad x y (n + i) = gradY γ M x i)
    (hcon : ∀ x y : Fin n → ℝ, I.con x y = gOf (bandRows R a 1) x y)
    (hR : RangeOK R a) (hne : (polyOf R).Nonempty)
    (heps : 0 < (I.eps : ℝ)) (hdel : 0 < (I.del : ℝ))
    (hB : γ * (n / 2) ≤ I.bndB) (hG : 2 * γ * ⌈Real.sqrt n⌉₊ ≤ I.lipG)
    (hL : 2 * γ ≤ I.smL) (hreg : (I.del : ℝ) < Real.sqrt (2 * I.eps / I.smL)) :
    I.Promises n := by
  have hnn : ∀ u v : Fin n → ℝ, 0 ≤ dot u u + dot v v :=
    fun u v => add_nonneg (dot_self_nonneg _) (dot_self_nonneg _)
  refine ⟨heps, hdel, ?_, ?_, ?_, ?_, ?_, ?_, hreg⟩
  · obtain ⟨x, y, h⟩ := con_nonempty (q := 1) ha.le one_pos hne
    exact ⟨x, y, by rw [hcon]; exact h⟩
  · intro x y hx hy; rw [hcon]; exact hR 1 le_rfl x y hx hy
  · intro x y hx hy
    rw [hpay]
    have := payoff_abs_le hγ.le M hx hy
    simp only [Fintype.card_fin] at this
    linarith
  · intro x y x' y' hx hy hx' hy'
    rw [hpay, hpay]
    have h := payoff_lipschitz hγ.le (by simpa using ceil_sqrt_ge n) M hx hy hx' hy'
    exact h.trans (mul_le_mul_of_nonneg_right hG (Real.sqrt_nonneg _))
  · intro x y x' y' _ _ _ _
    obtain ⟨e1, e2⟩ := gX_eq_of hgrad x y
    rw [hpay, hpay, e1, e2]
    exact (payoff_taylor hγ.le M x y x' y').trans
      (mul_le_mul_of_nonneg_right (by linarith) (hnn _ _))
  · intro x y x' y' _ _ _ _
    obtain ⟨e1, e2⟩ := gX_eq_of hgrad x y
    obtain ⟨e1', e2'⟩ := gX_eq_of hgrad x' y'
    rw [e1, e2, e1', e2']
    refine (grad_lipschitz_sq γ M x y x' y').trans (mul_le_mul_of_nonneg_right ?_ (hnn _ _))
    nlinarith

/-- **Promises of the general `thm:minmax` instances** `mmG a γ δ` (`γ > 0`, `0 < δ ≤ 2aq`). -/
theorem mmG_promises (hd : d = n) (hn : 0 < n) (hsrc : SrcOK src M) {a : ℚ} (ha : 0 < a)
    (hR : RowsOK d Rr R a) (hrange : RangeOK R a) (hne : (polyOf R).Nonempty)
    {γ δ : QEnt} (hγ : 0 < qval γ) (hδ : 0 < qval δ)
    (hδq : (qval δ : ℝ) ≤ 2 * a * ⌈Real.sqrt n⌉₊) :
    (mmG a γ δ d src Rr).Promises n ∧
    ((mmG a γ δ d src Rr).lipG : ℝ) * (mmG a γ δ d src Rr).del
      = 1 / (2 * a) * (mmG a γ δ d src Rr).eps := by
  subst hd
  have hγ' : (0 : ℝ) < qval γ := by exact_mod_cast hγ
  have hδ' : (0 : ℝ) < qval δ := by exact_mod_cast hδ
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hq : (0 : ℝ) < ⌈Real.sqrt d⌉₊ := by exact_mod_cast ceil_sqrt_pos hn
  have heps := mmG_eps (d := d) (src := src) (Rr := Rr) a γ δ
  have hG := mmG_lipG (d := d) (src := src) (Rr := Rr) a γ δ
  have hL := mmG_smL (d := d) (src := src) (Rr := Rr) a γ δ
  have hB := mmG_bndB (d := d) (src := src) (Rr := Rr) a γ δ
  have hdl : ((mmG a γ δ d src Rr).del : ℝ) = qval δ := by rw [mmG_del]
  refine ⟨promises_quad hγ' ha' (mmG_pay hsrc a γ δ) (mmG_grad hsrc a γ δ) (mmG_con hR γ δ)
    hrange hne (by rw [heps]; positivity) (by rw [hdl]; exact hδ') hB.ge hG.ge hL.ge ?_, ?_⟩
  · rw [hdl, heps, hL]
    exact (local_regime ha' hγ' hq hδ' hδq).2
  · rw [hG, hdl, heps]; field_simp; norm_num

end GenericPromises

section ExamplePromises

variable {n d : ℕ} {src : List ℕ} {Rr : List PRowE} {R : List (ARow (Fin n))}
  {M : Matching (Fin n)}

/-- **Promises of the example instances** `mmE a` of `thm:minmax` (`γ = 1/q`, `δ = a`,
`ε = 4a²`, `G = 2`, `L = 2`, `B = d/(2q)`), and `Gδ = ε/(2a)`. -/
theorem mmE_promises (hd : d = n) (hn : 0 < n) (hsrc : SrcOK src M) {a : ℚ} (ha : 0 < a)
    (hR : RowsOK d Rr R a) (hrange : RangeOK R a) (hne : (polyOf R).Nonempty) :
    (mmE a d src Rr).Promises n ∧
    ((mmE a d src Rr).lipG : ℝ) * (mmE a d src Rr).del = 1 / (2 * a) * (mmE a d src Rr).eps := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hq1 := ceil_sqrt_one hn
  have hq : (0 : ℝ) < ⌈Real.sqrt n⌉₊ := by linarith
  have heps : ((mmE a d src Rr).eps : ℝ) = 4 * (a : ℝ) ^ 2 := by
    simp only [MMInst.eps, mmE, qval_qOfRat]; push_cast; ring
  have hdl : ((mmE a d src Rr).del : ℝ) = a := by simp only [MMInst.del, mmE, qval_qOfRat]
  have hG : ((mmE a d src Rr).lipG : ℝ) = 2 := by
    simp only [MMInst.lipG, mmE, qval_qOfRat]; push_cast; ring
  have hL : ((mmE a d src Rr).smL : ℝ) = 2 := by
    simp only [MMInst.smL, mmE, qval_qOfRat]; push_cast; ring
  have hB : ((mmE a d src Rr).bndB : ℝ) = (1 / (⌈Real.sqrt n⌉₊ : ℝ)) * (n / 2) := by
    subst hd
    simp only [MMInst.bndB, mmE, bndE, qval, bv_mulB, bv_bitsL_self, bv_qbOf]
    simp [Complexity.bv]; field_simp
  refine ⟨promises_quad (γ := 1 / (⌈Real.sqrt n⌉₊ : ℝ)) (by positivity) ha'
    (mmE_pay hd hsrc a) (mmE_grad hd hsrc a) (mmE_con hR) hrange hne
    (by rw [heps]; positivity) (by rw [hdl]; exact ha') hB.ge ?_ ?_ ?_, ?_⟩
  · rw [hG]; field_simp; rfl
  · rw [hL]
    have : 1 / (⌈Real.sqrt n⌉₊ : ℝ) ≤ 1 := by rw [div_le_one hq]; exact hq1
    linarith
  · rw [hdl, heps, hL, Real.lt_sqrt ha'.le]
    nlinarith [sq_pos_of_pos ha']
  · rw [hG, hdl, heps]; field_simp; ring

end ExamplePromises

section BoundedPromises

variable {n d : ℕ} {src : List ℕ} {Rr : List PRowE} {R : List (ARow (Fin n))}
  {M : Matching (Fin n)}

/-- **Promises of the `thm:bounded` instances** `mmB a` (`B = G = 1`, `L = 2`, `δ = a`,
`ε = 2a²`), `Gδ = ε/(2a)`, and the further claims of `thm:bounded`: the payoff is concave in
the maximizer's variable for every `x` in the cube, and `{g ≤ 0}` has squared diameter `≤ 2`. -/
theorem mmB_promises (hd : d = n) (hn : 0 < n) (hsrc : SrcOK src M) {a : ℚ} (ha : 0 < a)
    (hR : RowsOK d Rr R a) (hrange : RangeOK R a) (hne : (polyOf R).Nonempty)
    (hcube : polyOf R ⊆ cube (Fin n)) :
    (mmB a d src Rr).Promises n ∧
    ((mmB a d src Rr).lipG : ℝ) * (mmB a d src Rr).del = 1 / (2 * a) * (mmB a d src Rr).eps ∧
    (∀ x : Fin n → ℝ, x ∈ cube (Fin n) → ConcaveOn ℝ Set.univ (fun y => (mmB a d src Rr).pay x y)) ∧
    (∀ x y x' y' : Fin n → ℝ, (mmB a d src Rr).con x y ≤ 0 → (mmB a d src Rr).con x' y' ≤ 0 →
      dot (x - x') (x - x') + dot (y - y') (y - y') ≤ 2) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hq1 := ceil_sqrt_one hn
  have hq : (0 : ℝ) < ⌈Real.sqrt n⌉₊ := by linarith
  have hdq : (Fintype.card (Fin n) : ℝ) ≤ (⌈Real.sqrt n⌉₊ : ℝ) ^ 2 := by
    simpa using (ceil_sqrt_sq (n := n))
  have heps : ((mmB a d src Rr).eps : ℝ) = 2 * (a : ℝ) ^ 2 := by
    simp only [MMInst.eps, mmB, qval_qOfRat]; push_cast; ring
  have hdl : ((mmB a d src Rr).del : ℝ) = a := by simp only [MMInst.del, mmB, qval_qOfRat]
  have hG : ((mmB a d src Rr).lipG : ℝ) = 1 := by
    simp only [MMInst.lipG, mmB, qval_qOfRat]; push_cast; ring
  have hL : ((mmB a d src Rr).smL : ℝ) = 2 := by
    simp only [MMInst.smL, mmB, qval_qOfRat]; push_cast; ring
  have hB : ((mmB a d src Rr).bndB : ℝ) = 1 := by
    simp only [MMInst.bndB, mmB, qval_qOfRat]; push_cast; ring
  have hpay := mmB_pay (Rr := Rr) hd hsrc a
  have hcon := mmB_con (src := src) hd hR hn
  have hnn : ∀ u v : Fin n → ℝ, 0 ≤ dot u u + dot v v :=
    fun u v => add_nonneg (dot_self_nonneg _) (dot_self_nonneg _)
  have hK : ∀ x y : Fin n → ℝ, (mmB a d src Rr).con x y ≤ 0 →
      (x, y) ∈ sband (polyOf R) (a : ℝ) (⌈Real.sqrt n⌉₊ : ℝ) := fun x y h => by
    rw [hcon] at h; exact (gOf_bandRows_iff hq x y).1 h
  refine ⟨⟨by rw [heps]; positivity, by rw [hdl]; exact ha', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_⟩
  · obtain ⟨x, y, h⟩ := con_nonempty (q := (⌈Real.sqrt n⌉₊ : ℝ)) ha'.le hq hne
    exact ⟨x, y, by rw [hcon]; exact h⟩
  · intro x y hx hy; rw [hcon]; exact hrange _ hq1 x y hx hy
  · intro x y hx hy; rw [hpay, hB]; exact bpayoff_abs_le hq hdq M hx hy
  · intro x y x' y' hx hy hx' _; rw [hpay, hpay, hG]; exact bpayoff_lipschitz hq hdq M hx hy hx'
  · intro x y x' y' hx _ hx' hy'
    obtain ⟨e1, e2⟩ := gX_eq_of' (mmB_grad (Rr := Rr) hd hsrc a) x y
    rw [hpay, hpay, e1, e2, hL]
    exact (bpayoff_taylor hq M hx hx' hy').trans
      (mul_le_mul_of_nonneg_right (by norm_num) (hnn _ _))
  · intro x y x' y' hx _ hx' hy'
    obtain ⟨e1, e2⟩ := gX_eq_of' (mmB_grad (Rr := Rr) hd hsrc a) x y
    obtain ⟨e1', e2'⟩ := gX_eq_of' (mmB_grad (Rr := Rr) hd hsrc a) x' y'
    rw [e1, e2, e1', e2', hL]
    exact (bgrad_lipschitz_sq hq M hx hx' hy').trans (le_of_eq (by norm_num))
  · rw [hdl, heps, hL, Real.lt_sqrt ha'.le]
    nlinarith [sq_pos_of_pos ha']
  · rw [hG, hdl, heps]; field_simp
  · intro x hx
    have e : (fun y => (mmB a d src Rr).pay x y) = fun y => bpayoff (⌈Real.sqrt n⌉₊ : ℝ) M x y :=
      funext fun y => hpay x y
    rw [e]; exact bpayoff_concave_y hq.le M fun k => (hx k).1
  · intro x y x' y' h h'
    exact sband_diam_sq hcube hq hdq (hK x y h) (hK x' y' h')

end BoundedPromises

/-! ### Nonvacuity, reduced to an (approximate) solution of the variational inequality -/

section Nonvacuity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma dot_le_of_l2_le {h : ι → ℝ} {δ : ℝ} (hh : l2 h ≤ δ) : dot h h ≤ δ ^ 2 := by
  have h0 : 0 ≤ l2 h := Real.sqrt_nonneg _
  have : dot h h = l2 h ^ 2 := (Real.sq_sqrt (dot_self_nonneg h)).symm
  rw [this]; exact pow_le_pow_left₀ h0 hh 2

omit [DecidableEq ι] in
/-- An approximate solution `x` of the VI of `M` on `P'` (unnormalized gain `≤ η`) gives the
local equilibrium `(x, x)` of any payoff that equals `γ (y−x)ᵀ M x` on a feasible set
`K ⊆ P' × P'` containing `(x, x)`, as soon as `γ (η + δ²) ≤ ε`. -/
theorem quad_local_approx {P' : Set (ι → ℝ)} (M : Matching ι) {γ ε δ η : ℝ} (hγ : 0 ≤ γ)
    (hε : γ * (η + δ ^ 2) ≤ ε) {x : ι → ℝ}
    (hvi : ∀ z ∈ P', dot (z - x) (M.apply x) ≤ η)
    {K : Set ((ι → ℝ) × (ι → ℝ))} (hK : ∀ p ∈ K, p.1 ∈ P' ∧ p.2 ∈ P') (hxx : (x, x) ∈ K)
    {f : (ι → ℝ) → (ι → ℝ) → ℝ} (hf : ∀ p ∈ K, f p.1 p.2 = payoff γ M p.1 p.2) :
    IsLocalMinMax f K ε δ x x := by
  have hxx0 : f x x = 0 := by rw [hf _ hxx]; simp [payoff, dot]
  refine ⟨hxx, fun u hu hl => ?_, fun v hv _ => ?_⟩
  · rw [hxx0, hf _ hu]
    have hP := (hK _ hu).1
    have e : payoff γ M u x = -γ * (dot (u - x) (M.apply x) + dot (u - x) (M.apply (u - x))) := by
      have : u = x + (u - x) := by abel
      simp only [payoff]
      conv_lhs => rw [show x - u = -(u - x) by abel]
      rw [show M.apply u = M.apply x + M.apply (u - x) by rw [← M.apply_add, ← this]]
      simp only [dot, Pi.neg_apply, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h1 := hvi u hP
    have h2 : dot (u - x) (M.apply (u - x)) ≤ dot (u - x) (u - x) := by
      have := remainder_sharp M (u - x) 0
      simp only [zero_sub, dot_zero_left, add_zero] at this
      have e2 : dot (-(u - x)) (M.apply (u - x)) = -dot (u - x) (M.apply (u - x)) :=
        dot_neg_left _ _
      rw [e2, abs_neg] at this
      exact (le_abs_self _).trans this
    have h3 := dot_le_of_l2_le hl
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h1 hγ, mul_le_mul_of_nonneg_left h2 hγ,
      mul_le_mul_of_nonneg_left h3 hγ]
  · rw [hxx0, hf _ hv, sub_zero]
    simp only [payoff]
    have := mul_le_mul_of_nonneg_left (hvi v (hK _ hv).2) hγ
    nlinarith [sq_nonneg δ, mul_nonneg hγ (sq_nonneg δ)]

omit [DecidableEq ι] in
/-- The exact case `η = 0`. -/
theorem quad_local {P' : Set (ι → ℝ)} (M : Matching ι) {γ ε δ : ℝ} (hγ : 0 ≤ γ)
    (hε : γ * δ ^ 2 ≤ ε) {x : ι → ℝ} (hvi : ∀ z ∈ P', dot (z - x) (M.apply x) ≤ 0)
    {K : Set ((ι → ℝ) × (ι → ℝ))} (hK : ∀ p ∈ K, p.1 ∈ P' ∧ p.2 ∈ P') (hxx : (x, x) ∈ K)
    {f : (ι → ℝ) → (ι → ℝ) → ℝ} (hf : ∀ p ∈ K, f p.1 p.2 = payoff γ M p.1 p.2) :
    IsLocalMinMax f K ε δ x x :=
  quad_local_approx M hγ (by simpa using hε) hvi hK hxx hf

end Nonvacuity

section NonvacuityEnc

variable {n d : ℕ} {src : List ℕ} {Rr : List PRowE} {R : List (ARow (Fin n))}
  {M : Matching (Fin n)}

/-- An `η`-approximate VI solution `x` of `(polyOf R, M)`: `x ∈ P`, unnormalized gain `≤ η`. -/
def ApproxVI (R : List (ARow (Fin n))) (M : Matching (Fin n)) (η : ℝ) (x : Fin n → ℝ) : Prop :=
  x ∈ polyOf R ∧ ∀ z ∈ polyOf R, dot (z - x) (M.apply x) ≤ η

/-- An exact VI solution `x` of the core instance `(polyOf R, M)`. -/
def ExactVI (R : List (ARow (Fin n))) (M : Matching (Fin n)) (x : Fin n → ℝ) : Prop :=
  ApproxVI R M 0 x

lemma band_mem {a : ℝ} {x y : Fin n → ℝ} (h : gOf (bandRows R a 1) x y ≤ 0) :
    x ∈ polyOf R ∧ y ∈ polyOf R := by
  have := (gOf_bandRows_iff one_pos x y).1 h
  simp only [sband, band, one_smul, Set.mem_setOf_eq] at this
  exact ⟨this.1, this.2.1⟩

lemma band_diag {a : ℝ} (ha : 0 ≤ a) {x : Fin n → ℝ} (hx : x ∈ polyOf R) :
    gOf (bandRows R a 1) x x ≤ 0 := by
  refine (gOf_bandRows_iff one_pos x x).2 ?_
  simp only [sband, band, one_smul, Set.mem_setOf_eq]
  exact ⟨hx, hx, fun i => by simp [ha]⟩

/-- **Nonvacuity of `mmG` from an exact VI solution**: `(x, x)` solves the encoded instance. -/
theorem mmG_nonvacuous (hsrc : SrcOK src M) {a : ℚ} (ha : 0 < a) (hR : RowsOK d Rr R a)
    {γ δ : QEnt} (hγ : 0 < qval γ) (hδ : 0 < qval δ)
    (hδq : (qval δ : ℝ) ≤ 2 * a * ⌈Real.sqrt d⌉₊) {x : Fin n → ℝ} (hx : ExactVI R M x) :
    (mmG a γ δ d src Rr).Sol n x x := by
  have hγ' : (0 : ℝ) < qval γ := by exact_mod_cast hγ
  have hδ' : (0 : ℝ) < qval δ := by exact_mod_cast hδ
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  unfold MMInst.Sol
  rw [mmG_eps, mmG_del]
  refine quad_local M hγ'.le ?_ hx.2 (K := {p | (mmG a γ δ d src Rr).con p.1 p.2 ≤ 0})
    (fun p hp => band_mem (a := (a : ℝ)) (by rw [← mmG_con hR γ δ]; exact hp))
    (by show (mmG a γ δ d src Rr).con x x ≤ 0; rw [mmG_con hR γ δ]; exact band_diag ha'.le hx.1)
    (fun p _ => mmG_pay hsrc a γ δ p.1 p.2)
  have hq : (0 : ℝ) ≤ ⌈Real.sqrt d⌉₊ := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hδq (mul_nonneg hγ'.le hδ'.le)]

/-- **Nonvacuity of the example `mmE`** from an exact VI solution. -/
theorem mmE_nonvacuous (hd : d = n) (hn : 0 < n) (hsrc : SrcOK src M) {a : ℚ} (ha : 0 < a)
    (hR : RowsOK d Rr R a) {x : Fin n → ℝ} (hx : ExactVI R M x) :
    (mmE a d src Rr).Sol n x x := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hq1 := ceil_sqrt_one hn
  have hq : (0 : ℝ) < ⌈Real.sqrt n⌉₊ := by linarith
  have heps : ((mmE a d src Rr).eps : ℝ) = 4 * (a : ℝ) ^ 2 := by
    simp only [MMInst.eps, mmE, qval_qOfRat]; push_cast; ring
  have hdl : ((mmE a d src Rr).del : ℝ) = a := by simp only [MMInst.del, mmE, qval_qOfRat]
  unfold MMInst.Sol
  rw [heps, hdl]
  refine quad_local M (γ := 1 / (⌈Real.sqrt n⌉₊ : ℝ)) (by positivity) ?_ hx.2
    (K := {p | (mmE a d src Rr).con p.1 p.2 ≤ 0})
    (fun p hp => band_mem (a := (a : ℝ)) (by rw [← mmE_con hR]; exact hp))
    (by show (mmE a d src Rr).con x x ≤ 0; rw [mmE_con hR]; exact band_diag ha'.le hx.1)
    (fun p _ => mmE_pay hd hsrc a p.1 p.2)
  have : 1 / (⌈Real.sqrt n⌉₊ : ℝ) ≤ 1 := by rw [div_le_one hq]; exact hq1
  nlinarith [sq_nonneg (a : ℝ)]

/-- **Nonvacuity of `mmB`** from an exact VI solution `x`: `(x/q, x/q)` solves the encoded
`thm:bounded` instance. -/
theorem mmB_nonvacuous (hd : d = n) (hn : 0 < n) (hsrc : SrcOK src M) {a : ℚ} (ha : 0 < a)
    (hR : RowsOK d Rr R a) (hcube : polyOf R ⊆ cube (Fin n)) {x : Fin n → ℝ}
    (hx : ExactVI R M x) :
    (mmB a d src Rr).Sol n ((⌈Real.sqrt n⌉₊ : ℝ)⁻¹ • x) ((⌈Real.sqrt n⌉₊ : ℝ)⁻¹ • x) := by
  set q : ℝ := (⌈Real.sqrt n⌉₊ : ℝ)
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hq : (0 : ℝ) < q := by have := ceil_sqrt_one hn; linarith
  have heps : ((mmB a d src Rr).eps : ℝ) = 2 * (a : ℝ) ^ 2 := by
    simp only [MMInst.eps, mmB, qval_qOfRat]; push_cast; ring
  have hdl : ((mmB a d src Rr).del : ℝ) = a := by simp only [MMInst.del, mmB, qval_qOfRat]
  have hcon := mmB_con (src := src) hd hR hn
  have hK : ∀ p ∈ {p : (Fin n → ℝ) × (Fin n → ℝ) | (mmB a d src Rr).con p.1 p.2 ≤ 0},
      p ∈ sband (polyOf R) (a : ℝ) q := fun p hp => by
    have : (mmB a d src Rr).con p.1 p.2 ≤ 0 := hp
    rw [hcon] at this; exact (gOf_bandRows_iff hq _ _).1 this
  have eq : q • q⁻¹ • x = x := by rw [smul_smul, mul_inv_cancel₀ hq.ne', one_smul]
  unfold MMInst.Sol
  rw [heps, hdl]
  refine quad_local M (P' := {z | q • z ∈ polyOf R}) (γ := 1 / 2) (by norm_num) ?_ ?_
    (K := {p | (mmB a d src Rr).con p.1 p.2 ≤ 0}) (fun p hp => ⟨(hK p hp).1, (hK p hp).2.1⟩) ?_
    (fun p hp => ?_)
  · nlinarith [sq_nonneg (a : ℝ)]
  · intro z hz
    have e : z - q⁻¹ • x = q⁻¹ • (q • z - x) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hq.ne', one_smul]
    rw [e, M.apply_smul, dot_smul_left, dot_smul_right]
    have := hx.2 _ hz
    have hqi : 0 < q⁻¹ := inv_pos.2 hq
    nlinarith [mul_pos hqi hqi]
  · show (mmB a d src Rr).con (q⁻¹ • x) (q⁻¹ • x) ≤ 0
    rw [hcon]
    refine (gOf_bandRows_iff hq _ _).2 ⟨by rw [eq]; exact hx.1, by rw [eq]; exact hx.1,
      fun i => by simp [ha'.le]⟩
  · have h := hK p hp
    rw [mmB_pay hd hsrc a]
    exact (bpayoff_agree hq M (sband_scaled_mem_cube hcube h).1
      (sband_scaled_mem_cube hcube h).2).1

/-- **`mmG` at an approximate VI solution**: `(x, x)` solves the encoded instance when the
unnormalized gain of `x` is at most `η ≤ 2aqδ`. -/
theorem mmG_sol_approx (hsrc : SrcOK src M) {a : ℚ} (ha : 0 < a) (hR : RowsOK d Rr R a)
    {γ δ : QEnt} (hγ : 0 < qval γ) (hδ : 0 < qval δ)
    (hδq : (qval δ : ℝ) ≤ 2 * a * ⌈Real.sqrt d⌉₊) {η : ℝ}
    (hηs : η ≤ 2 * a * ⌈Real.sqrt d⌉₊ * qval δ) {x : Fin n → ℝ} (hx : ApproxVI R M η x) :
    (mmG a γ δ d src Rr).Sol n x x := by
  have hγ' : (0 : ℝ) < qval γ := by exact_mod_cast hγ
  have hδ' : (0 : ℝ) < qval δ := by exact_mod_cast hδ
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  unfold MMInst.Sol
  rw [mmG_eps, mmG_del]
  refine quad_local_approx M hγ'.le ?_ hx.2 (K := {p | (mmG a γ δ d src Rr).con p.1 p.2 ≤ 0})
    (fun p hp => band_mem (a := (a : ℝ)) (by rw [← mmG_con hR γ δ]; exact hp))
    (by show (mmG a γ δ d src Rr).con x x ≤ 0; rw [mmG_con hR γ δ]; exact band_diag ha'.le hx.1)
    (fun p _ => mmG_pay hsrc a γ δ p.1 p.2)
  have h1 : (qval δ : ℝ) ^ 2 ≤ 2 * a * ⌈Real.sqrt d⌉₊ * qval δ := by
    nlinarith [mul_le_mul_of_nonneg_left hδq hδ'.le]
  have h2 : η + (qval δ : ℝ) ^ 2 ≤ 4 * a * ⌈Real.sqrt d⌉₊ * qval δ := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hγ'.le]

/-- **The example `mmE` at an approximate VI solution** (`η ≤ 3a²`). -/
theorem mmE_sol_approx (hd : d = n) (hn : 0 < n) (hsrc : SrcOK src M) {a : ℚ} (ha : 0 < a)
    (hR : RowsOK d Rr R a) {η : ℝ} (hηs : η ≤ 3 * (a : ℝ) ^ 2) {x : Fin n → ℝ}
    (hx : ApproxVI R M η x) : (mmE a d src Rr).Sol n x x := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hq1 := ceil_sqrt_one hn
  have hq : (0 : ℝ) < ⌈Real.sqrt n⌉₊ := by linarith
  have heps : ((mmE a d src Rr).eps : ℝ) = 4 * (a : ℝ) ^ 2 := by
    simp only [MMInst.eps, mmE, qval_qOfRat]; push_cast; ring
  have hdl : ((mmE a d src Rr).del : ℝ) = a := by simp only [MMInst.del, mmE, qval_qOfRat]
  unfold MMInst.Sol
  rw [heps, hdl]
  refine quad_local_approx M (γ := 1 / (⌈Real.sqrt n⌉₊ : ℝ)) (by positivity) ?_ hx.2
    (K := {p | (mmE a d src Rr).con p.1 p.2 ≤ 0})
    (fun p hp => band_mem (a := (a : ℝ)) (by rw [← mmE_con hR]; exact hp))
    (by show (mmE a d src Rr).con x x ≤ 0; rw [mmE_con hR]; exact band_diag ha'.le hx.1)
    (fun p _ => mmE_pay hd hsrc a p.1 p.2)
  have h0 : 0 < 1 / (⌈Real.sqrt n⌉₊ : ℝ) := by positivity
  have : 1 / (⌈Real.sqrt n⌉₊ : ℝ) ≤ 1 := by rw [div_le_one hq]; exact hq1
  have h2 : η + (a : ℝ) ^ 2 ≤ 4 * (a : ℝ) ^ 2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h2 h0.le, sq_nonneg (a : ℝ)]

/-- **`mmB` at an approximate VI solution** `x` (`η ≤ 3a²`): `(x/q, x/q)` solves it. -/
theorem mmB_sol_approx (hd : d = n) (hn : 0 < n) (hsrc : SrcOK src M) {a : ℚ} (ha : 0 < a)
    (hR : RowsOK d Rr R a) (hcube : polyOf R ⊆ cube (Fin n)) {η : ℝ} (hη : 0 ≤ η)
    (hηs : η ≤ 3 * (a : ℝ) ^ 2) {x : Fin n → ℝ} (hx : ApproxVI R M η x) :
    (mmB a d src Rr).Sol n ((⌈Real.sqrt n⌉₊ : ℝ)⁻¹ • x) ((⌈Real.sqrt n⌉₊ : ℝ)⁻¹ • x) := by
  set q : ℝ := (⌈Real.sqrt n⌉₊ : ℝ)
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hq1 : 1 ≤ q := ceil_sqrt_one hn
  have hq : (0 : ℝ) < q := by linarith
  have heps : ((mmB a d src Rr).eps : ℝ) = 2 * (a : ℝ) ^ 2 := by
    simp only [MMInst.eps, mmB, qval_qOfRat]; push_cast; ring
  have hdl : ((mmB a d src Rr).del : ℝ) = a := by simp only [MMInst.del, mmB, qval_qOfRat]
  have hcon := mmB_con (src := src) hd hR hn
  have hK : ∀ p ∈ {p : (Fin n → ℝ) × (Fin n → ℝ) | (mmB a d src Rr).con p.1 p.2 ≤ 0},
      p ∈ sband (polyOf R) (a : ℝ) q := fun p hp => by
    have : (mmB a d src Rr).con p.1 p.2 ≤ 0 := hp
    rw [hcon] at this; exact (gOf_bandRows_iff hq _ _).1 this
  have eq : q • q⁻¹ • x = x := by rw [smul_smul, mul_inv_cancel₀ hq.ne', one_smul]
  unfold MMInst.Sol
  rw [heps, hdl]
  refine quad_local_approx M (P' := {z | q • z ∈ polyOf R}) (γ := 1 / 2) (η := η) (by norm_num)
    ?_ ?_ (K := {p | (mmB a d src Rr).con p.1 p.2 ≤ 0})
    (fun p hp => ⟨(hK p hp).1, (hK p hp).2.1⟩) ?_ (fun p hp => ?_)
  · nlinarith [sq_nonneg (a : ℝ)]
  · intro z hz
    have e : z - q⁻¹ • x = q⁻¹ • (q • z - x) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hq.ne', one_smul]
    rw [e, M.apply_smul, dot_smul_left, dot_smul_right]
    have h1 := hx.2 _ hz
    have hqi : 0 < q⁻¹ := inv_pos.2 hq
    have hqi1 : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
    have hqq : q⁻¹ * q⁻¹ ≤ 1 := by nlinarith
    have := mul_le_mul_of_nonneg_left h1 (mul_pos hqi hqi).le
    nlinarith [mul_le_mul_of_nonneg_right hqq hη]
  · show (mmB a d src Rr).con (q⁻¹ • x) (q⁻¹ • x) ≤ 0
    rw [hcon]
    refine (gOf_bandRows_iff hq _ _).2 ⟨by rw [eq]; exact hx.1, by rw [eq]; exact hx.1,
      fun i => by simp [ha'.le]⟩
  · have h := hK p hp
    rw [mmB_pay hd hsrc a]
    exact (bpayoff_agree hq M (sband_scaled_mem_cube hcube h).1
      (sband_scaled_mem_cube hcube h).2).1

end NonvacuityEnc

/-! ### The two core classes -/

lemma match_rangeOK (A : MatchingInstance) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    RangeOK (matchRows A.H) a := fun _ hq => (match_constraint A hq ha ha1).2

lemma outF_rangeOK (E : EndOfLine) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    RangeOK (fullRows (outF E)) a := fun _ hq => (outF_constraint E hq ha ha1).2.1

lemma match_poly (A : MatchingInstance) :
    (polyOf (matchRows A.H)).Nonempty ∧ polyOf (matchRows A.H) ⊆ cube (Fin A.H.ne) := by
  rw [polyOf_matchRows]
  exact ⟨matchingPolytope_nonempty A, A.H.matchingPolytope_subset_cube⟩

lemma full_poly (A : FullInstance) :
    (polyOf (fullRows A)).Nonempty ∧ polyOf (fullRows A) ⊆ cube (Fin A.n) := by
  rw [polyOf_fullRows]
  exact ⟨fullPolytope_nonempty A, A.polytope_subset_cube⟩

lemma outF_bagree (E : EndOfLine) : BAgree (hardB E.encode) (outF E) := by
  rw [BAgree, hardB, expand_pack]; exact build2_agree E

/-- Class (2): a strict point of `{g ≤ 0}` (`q = 1` and `q = ⌈√d⌉`), from the supplied strict
point `x₀` of `P`. -/
lemma outF_strict (E : EndOfLine) {a q : ℝ} (hq : 1 ≤ q) (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ (x y : Fin (outF E).n → ℝ) (s : ℝ), 0 < s ∧ gOf (bandRows (fullRows (outF E)) a q) x y ≤ -s :=
  ⟨_, _, _, (outF_constraint E hq ha ha1).2.2.2, (outF_constraint E hq ha ha1).2.2.1⟩

section Abstract

attribute [local irreducible] OutE.build1 PDBin.hardB rows1 rows2

/-- Class (1), any instance `A` that `build1 l` lists: promises of `mmE1`, `mmB1` (and the
further `thm:bounded` claims) and of `mmG1` for all allowed `γ`, `δ`. -/
theorem enc1_promises {l : List Bool} {A : MatchingInstance} (h : Agree1 (build1 l) A)
    (hn : 0 < A.H.ne) {a : ℚ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ((mmE1 a l).Promises (mmE1 a l).1 ∧
      ((mmE1 a l).lipG : ℝ) * (mmE1 a l).del = 1 / (2 * a) * (mmE1 a l).eps) ∧
    ((mmB1 a l).Promises (mmB1 a l).1 ∧
      ((mmB1 a l).lipG : ℝ) * (mmB1 a l).del = 1 / (2 * a) * (mmB1 a l).eps ∧
      (∀ x : Fin (mmB1 a l).1 → ℝ, x ∈ cube _ →
        ConcaveOn ℝ Set.univ (fun y => (mmB1 a l).pay x y)) ∧
      (∀ x y x' y' : Fin (mmB1 a l).1 → ℝ, (mmB1 a l).con x y ≤ 0 → (mmB1 a l).con x' y' ≤ 0 →
        dot (x - x') (x - x') + dot (y - y') (y - y') ≤ 2)) ∧
    (∀ γ δ : QEnt, 0 < qval γ → 0 < qval δ →
      (qval δ : ℝ) ≤ 2 * a * ⌈Real.sqrt (mmG1 a (l, γ, δ)).1⌉₊ →
      (mmG1 a (l, γ, δ)).Promises (mmG1 a (l, γ, δ)).1 ∧
      ((mmG1 a (l, γ, δ)).lipG : ℝ) * (mmG1 a (l, γ, δ)).del
        = 1 / (2 * a) * (mmG1 a (l, γ, δ)).eps) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have ha1' : (a : ℝ) ≤ 1 := by exact_mod_cast ha1
  obtain ⟨hne, hcube⟩ := match_poly A
  have hr := match_rangeOK A ha' ha1'
  have e1 : (mmE1 a l).1 = A.H.ne := h.ne
  have e2 : (mmB1 a l).1 = A.H.ne := h.ne
  have e3 : ∀ γ δ, (mmG1 a (l, γ, δ)).1 = A.H.ne := fun _ _ => h.ne
  refine ⟨?_, ?_, fun γ δ hγ hδ hδq => ?_⟩
  · rw [e1]; exact mmE_promises h.ne hn (srcOK1 h) ha (rowsOK1 h a) hr hne
  · rw [e2]; exact mmB_promises h.ne hn (srcOK1 h) ha (rowsOK1 h a) hr hne hcube
  · rw [e3] at hδq ⊢
    exact mmG_promises h.ne hn (srcOK1 h) ha (rowsOK1 h a) hr hne hγ hδ hδq

/-- Class (2), for `outF E` and its code `hardB E.encode`. -/
theorem enc2_promises {l : List Bool} {E : EndOfLine} (h : BAgree (hardB l) (outF E))
    {a : ℚ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ((mmE2 a l).Promises (mmE2 a l).1 ∧
      ((mmE2 a l).lipG : ℝ) * (mmE2 a l).del = 1 / (2 * a) * (mmE2 a l).eps ∧
      ∃ (x y : Fin (mmE2 a l).1 → ℝ) (s : ℝ), 0 < s ∧ (mmE2 a l).con x y ≤ -s) ∧
    ((mmB2 a l).Promises (mmB2 a l).1 ∧
      ((mmB2 a l).lipG : ℝ) * (mmB2 a l).del = 1 / (2 * a) * (mmB2 a l).eps ∧
      (∀ x : Fin (mmB2 a l).1 → ℝ, x ∈ cube _ →
        ConcaveOn ℝ Set.univ (fun y => (mmB2 a l).pay x y)) ∧
      (∀ x y x' y' : Fin (mmB2 a l).1 → ℝ, (mmB2 a l).con x y ≤ 0 → (mmB2 a l).con x' y' ≤ 0 →
        dot (x - x') (x - x') + dot (y - y') (y - y') ≤ 2) ∧
      ∃ (x y : Fin (mmB2 a l).1 → ℝ) (s : ℝ), 0 < s ∧ (mmB2 a l).con x y ≤ -s) ∧
    (∀ γ δ : QEnt, 0 < qval γ → 0 < qval δ →
      (qval δ : ℝ) ≤ 2 * a * ⌈Real.sqrt (mmG2 a (l, γ, δ)).1⌉₊ →
      (mmG2 a (l, γ, δ)).Promises (mmG2 a (l, γ, δ)).1 ∧
      ((mmG2 a (l, γ, δ)).lipG : ℝ) * (mmG2 a (l, γ, δ)).del
        = 1 / (2 * a) * (mmG2 a (l, γ, δ)).eps ∧
      ∃ (x y : Fin (mmG2 a (l, γ, δ)).1 → ℝ) (s : ℝ), 0 < s ∧ (mmG2 a (l, γ, δ)).con x y ≤ -s) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have ha1' : (a : ℝ) ≤ 1 := by exact_mod_cast ha1
  have hn := dim2_pos E
  obtain ⟨hne, hcube⟩ := full_poly (outF E)
  have hr := outF_rangeOK E ha' ha1'
  have hq1 := ceil_sqrt_one hn
  have e1 : (mmE2 a l).1 = (outF E).n := h.n
  have e2 : (mmB2 a l).1 = (outF E).n := h.n
  have e3 : ∀ γ δ, (mmG2 a (l, γ, δ)).1 = (outF E).n := fun _ _ => h.n
  refine ⟨?_, ?_, fun γ δ hγ hδ hδq => ?_⟩
  · rw [e1]
    obtain ⟨x, y, s, hs, hxy⟩ := outF_strict E le_rfl ha' ha1'
    exact ⟨(mmE_promises h.n hn (srcOK2 h) ha (rowsOK2 h a) hr hne).1,
      (mmE_promises h.n hn (srcOK2 h) ha (rowsOK2 h a) hr hne).2,
      x, y, s, hs, (mmE_con (rowsOK2 h a) x y).trans_le hxy⟩
  · rw [e2]
    obtain ⟨x, y, s, hs, hxy⟩ := outF_strict E hq1 ha' ha1'
    obtain ⟨p1, p2, p3, p4⟩ := mmB_promises h.n hn (srcOK2 h) ha (rowsOK2 h a) hr hne hcube
    exact ⟨p1, p2, p3, p4, x, y, s, hs, (mmB_con h.n (rowsOK2 h a) hn x y).trans_le hxy⟩
  · rw [e3] at hδq ⊢
    obtain ⟨x, y, s, hs, hxy⟩ := outF_strict E le_rfl ha' ha1'
    obtain ⟨p1, p2⟩ := mmG_promises h.n hn (srcOK2 h) ha (rowsOK2 h a) hr hne hγ hδ hδq
    exact ⟨p1, p2, x, y, s, hs, (mmG_con (rowsOK2 h a) γ δ x y).trans_le hxy⟩

/-- Class (1), `thm:minmax` with general `γ`, `δ`: soundness of `mmG1`. -/
theorem enc1G_sound {l : List Bool} {A : MatchingInstance} (h : Agree1 (build1 l) A)
    {ρ : ℚ} {Sol : List Bool → Prop} {dec : List QEnt → List Bool}
    (hs : MMSound (matchRows A.H) A.M ρ Sol dec) {γ δ : QEnt} (hγ : 0 < qval γ)
    (hδ : 0 < qval δ)
    (hδq : (qval δ : ℝ) ≤ 2 * ((ρ : ℝ) / 128) * ⌈Real.sqrt (mmG1 (ρ / 128) (l, γ, δ)).1⌉₊)
    (xs ys : List QEnt)
    (hsol : (mmG1 (ρ / 128) (l, γ, δ)).Sol (mmG1 (ρ / 128) (l, γ, δ)).1
      (ptOf xs (mmG1 (ρ / 128) (l, γ, δ)).1) (ptOf ys (mmG1 (ρ / 128) (l, γ, δ)).1)) :
    Sol (dec xs) := by
  have e : (mmG1 (ρ / 128) (l, γ, δ)).1 = A.H.ne := h.ne
  rw [e] at hsol hδq
  exact mmG_sound h.ne (srcOK1 h) (rowsOK1 h _) hs hγ hδ hδq xs ys hsol

/-- Class (2), `thm:minmax` with general `γ`, `δ`: soundness of `mmG2`. -/
theorem enc2G_sound {l : List Bool} {A : FullInstance} (h : BAgree (hardB l) A)
    {ρ : ℚ} {Sol : List Bool → Prop} {dec : List QEnt → List Bool}
    (hs : MMSound (fullRows A) A.M ρ Sol dec) {γ δ : QEnt} (hγ : 0 < qval γ)
    (hδ : 0 < qval δ)
    (hδq : (qval δ : ℝ) ≤ 2 * ((ρ : ℝ) / 128) * ⌈Real.sqrt (mmG2 (ρ / 128) (l, γ, δ)).1⌉₊)
    (xs ys : List QEnt)
    (hsol : (mmG2 (ρ / 128) (l, γ, δ)).Sol (mmG2 (ρ / 128) (l, γ, δ)).1
      (ptOf xs (mmG2 (ρ / 128) (l, γ, δ)).1) (ptOf ys (mmG2 (ρ / 128) (l, γ, δ)).1)) :
    Sol (dec xs) := by
  have e : (mmG2 (ρ / 128) (l, γ, δ)).1 = A.n := h.n
  rw [e] at hsol hδq
  exact mmG_sound h.n (srcOK2 h) (rowsOK2 h _) hs hγ hδ hδq xs ys hsol

/-- Class (1): an exact VI solution of `A` makes all encoded instances of `A` nonvacuous. -/
theorem enc1_nonvacuous {l : List Bool} {A : MatchingInstance} (h : Agree1 (build1 l) A)
    (hn : 0 < A.H.ne) {a : ℚ} (ha : 0 < a) (hvi : ∃ x, ExactVI (matchRows A.H) A.M x) :
    (∃ x y : Fin (mmE1 a l).1 → ℝ, (mmE1 a l).Sol _ x y) ∧
    (∃ x y : Fin (mmB1 a l).1 → ℝ, (mmB1 a l).Sol _ x y) ∧
    (∀ γ δ : QEnt, 0 < qval γ → 0 < qval δ →
      (qval δ : ℝ) ≤ 2 * a * ⌈Real.sqrt (mmG1 a (l, γ, δ)).1⌉₊ →
      ∃ x y : Fin (mmG1 a (l, γ, δ)).1 → ℝ, (mmG1 a (l, γ, δ)).Sol _ x y) := by
  obtain ⟨x, hx⟩ := hvi
  have e1 : (mmE1 a l).1 = A.H.ne := h.ne
  have e2 : (mmB1 a l).1 = A.H.ne := h.ne
  have e3 : ∀ γ δ, (mmG1 a (l, γ, δ)).1 = A.H.ne := fun _ _ => h.ne
  have hcube := (match_poly A).2
  refine ⟨?_, ?_, fun γ δ hγ hδ hδq => ?_⟩
  · rw [e1]; exact ⟨x, x, mmE_nonvacuous h.ne hn (srcOK1 h) ha (rowsOK1 h a) hx⟩
  · rw [e2]; exact ⟨_, _, mmB_nonvacuous h.ne hn (srcOK1 h) ha (rowsOK1 h a) hcube hx⟩
  · rw [e3]
    have hδq' : (qval δ : ℝ) ≤ 2 * a * ⌈Real.sqrt (build1 l).2.1⌉₊ := hδq
    exact ⟨x, x, mmG_nonvacuous (srcOK1 h) ha (rowsOK1 h a) hγ hδ hδq' hx⟩

/-- Class (2): an exact VI solution of `A` makes all encoded instances of `A` nonvacuous. -/
theorem enc2_nonvacuous {l : List Bool} {A : FullInstance} (h : BAgree (hardB l) A)
    (hn : 0 < A.n) {a : ℚ} (ha : 0 < a) (hvi : ∃ x, ExactVI (fullRows A) A.M x) :
    (∃ x y : Fin (mmE2 a l).1 → ℝ, (mmE2 a l).Sol _ x y) ∧
    (∃ x y : Fin (mmB2 a l).1 → ℝ, (mmB2 a l).Sol _ x y) ∧
    (∀ γ δ : QEnt, 0 < qval γ → 0 < qval δ →
      (qval δ : ℝ) ≤ 2 * a * ⌈Real.sqrt (mmG2 a (l, γ, δ)).1⌉₊ →
      ∃ x y : Fin (mmG2 a (l, γ, δ)).1 → ℝ, (mmG2 a (l, γ, δ)).Sol _ x y) := by
  obtain ⟨x, hx⟩ := hvi
  have e1 : (mmE2 a l).1 = A.n := h.n
  have e2 : (mmB2 a l).1 = A.n := h.n
  have e3 : ∀ γ δ, (mmG2 a (l, γ, δ)).1 = A.n := fun _ _ => h.n
  have hcube := (full_poly A).2
  refine ⟨?_, ?_, fun γ δ hγ hδ hδq => ?_⟩
  · rw [e1]; exact ⟨x, x, mmE_nonvacuous h.n hn (srcOK2 h) ha (rowsOK2 h a) hx⟩
  · rw [e2]; exact ⟨_, _, mmB_nonvacuous h.n hn (srcOK2 h) ha (rowsOK2 h a) hcube hx⟩
  · rw [e3]
    have hδq' : (qval δ : ℝ) ≤ 2 * a * ⌈Real.sqrt (hardB l).1⌉₊ := hδq
    exact ⟨x, x, mmG_nonvacuous (srcOK2 h) ha (rowsOK2 h a) hγ hδ hδq' hx⟩

end Abstract

/-! ### The promises and general parameters for every End-of-Line instance -/

attribute [local irreducible] Asm.QE OutE.build1 PDBin.hardB rows1 rows2 in
/-- **The promises of the encoded instances** (`thm:minmax` example, `thm:bounded`, and
`thm:minmax` for all allowed rational `γ`, `δ`), both core classes, every band width
`0 < a ≤ 1` (in particular `a = ρ/128` of `minmax_encoded`) and every End-of-Line instance:
`MMInst.Promises` with the instance's own rational parameters, `Gδ = ε/(2a)`; for
`thm:bounded` concavity in `y` and squared diameter `≤ 2` of `{g ≤ 0}`; for class (2) a strict
point of `{g ≤ 0}`. -/
theorem minmax_promises {a : ℚ} (ha : 0 < a) (ha1 : a ≤ 1) (E : EndOfLine) :
    (((mmE1 a E.encode).Promises (mmE1 a E.encode).1 ∧
      ((mmE1 a E.encode).lipG : ℝ) * (mmE1 a E.encode).del = 1 / (2 * a) * (mmE1 a E.encode).eps) ∧
    ((mmB1 a E.encode).Promises (mmB1 a E.encode).1 ∧
      ((mmB1 a E.encode).lipG : ℝ) * (mmB1 a E.encode).del = 1 / (2 * a) * (mmB1 a E.encode).eps ∧
      (∀ x : Fin (mmB1 a E.encode).1 → ℝ, x ∈ cube _ →
        ConcaveOn ℝ Set.univ (fun y => (mmB1 a E.encode).pay x y)) ∧
      (∀ x y x' y' : Fin (mmB1 a E.encode).1 → ℝ, (mmB1 a E.encode).con x y ≤ 0 →
        (mmB1 a E.encode).con x' y' ≤ 0 → dot (x - x') (x - x') + dot (y - y') (y - y') ≤ 2)) ∧
    (∀ γ δ : QEnt, 0 < qval γ → 0 < qval δ →
      (qval δ : ℝ) ≤ 2 * a * ⌈Real.sqrt (mmG1 a (E.encode, γ, δ)).1⌉₊ →
      (mmG1 a (E.encode, γ, δ)).Promises (mmG1 a (E.encode, γ, δ)).1 ∧
      ((mmG1 a (E.encode, γ, δ)).lipG : ℝ) * (mmG1 a (E.encode, γ, δ)).del
        = 1 / (2 * a) * (mmG1 a (E.encode, γ, δ)).eps)) ∧
    (((mmE2 a E.encode).Promises (mmE2 a E.encode).1 ∧
      ((mmE2 a E.encode).lipG : ℝ) * (mmE2 a E.encode).del = 1 / (2 * a) * (mmE2 a E.encode).eps ∧
      ∃ (x y : Fin (mmE2 a E.encode).1 → ℝ) (s : ℝ), 0 < s ∧ (mmE2 a E.encode).con x y ≤ -s) ∧
    ((mmB2 a E.encode).Promises (mmB2 a E.encode).1 ∧
      ((mmB2 a E.encode).lipG : ℝ) * (mmB2 a E.encode).del = 1 / (2 * a) * (mmB2 a E.encode).eps ∧
      (∀ x : Fin (mmB2 a E.encode).1 → ℝ, x ∈ cube _ →
        ConcaveOn ℝ Set.univ (fun y => (mmB2 a E.encode).pay x y)) ∧
      (∀ x y x' y' : Fin (mmB2 a E.encode).1 → ℝ, (mmB2 a E.encode).con x y ≤ 0 →
        (mmB2 a E.encode).con x' y' ≤ 0 → dot (x - x') (x - x') + dot (y - y') (y - y') ≤ 2) ∧
      ∃ (x y : Fin (mmB2 a E.encode).1 → ℝ) (s : ℝ), 0 < s ∧ (mmB2 a E.encode).con x y ≤ -s) ∧
    (∀ γ δ : QEnt, 0 < qval γ → 0 < qval δ →
      (qval δ : ℝ) ≤ 2 * a * ⌈Real.sqrt (mmG2 a (E.encode, γ, δ)).1⌉₊ →
      (mmG2 a (E.encode, γ, δ)).Promises (mmG2 a (E.encode, γ, δ)).1 ∧
      ((mmG2 a (E.encode, γ, δ)).lipG : ℝ) * (mmG2 a (E.encode, γ, δ)).del
        = 1 / (2 * a) * (mmG2 a (E.encode, γ, δ)).eps ∧
      ∃ (x y : Fin (mmG2 a (E.encode, γ, δ)).1 → ℝ) (s : ℝ), 0 < s ∧
        (mmG2 a (E.encode, γ, δ)).con x y ≤ -s)) :=
  ⟨enc1_promises (build1_agree E) (dim1_pos E _ _) ha ha1, enc2_promises (outF_bagree E) ha ha1⟩

attribute [local irreducible] Asm.QE OutE.build1 PDBin.hardB rows1 rows2 in
/-- **`thm:minmax` for all allowed rational parameters, encoded, both core classes.** There is
`ρ ∈ (0, 1] ∩ ℚ` (`a = ρ/128`) such that the builders `mmG1 a`, `mmG2 a` (inputs: the
End-of-Line code and rational `γ`, `δ`) and the decoders are `Poly`, and for every End-of-Line
instance `E` and all rational `γ > 0`, `0 < δ ≤ 2aq` (`q = ⌈√d⌉`) the encoded instance has
positive dimension, satisfies the promises with its own `ε = 4aγqδ`, `G = 2γq`, `L = 2γ`,
`B = γd/2` (`MMInst.Promises`), `Gδ = ε/(2a)`, and every solution with rational witnesses
decodes from the minimizer's witness to a solution of `E`; class (2) also has a strict point
of `{g ≤ 0}`. -/
theorem minmax_general : ∃ ρ : ℚ, 0 < ρ ∧ ρ ≤ 1 ∧
    Poly (mmG1 (ρ / 128)) ∧ Poly (mmG2 (ρ / 128)) ∧ Poly uDecE ∧ Poly uDecF ∧
    ∀ (E : EndOfLine) (γ δ : QEnt), 0 < qval γ → 0 < qval δ →
      ((qval δ : ℝ) ≤ 2 * ((ρ : ℝ) / 128) * ⌈Real.sqrt (mmG1 (ρ / 128) (E.encode, γ, δ)).1⌉₊ →
        0 < (mmG1 (ρ / 128) (E.encode, γ, δ)).1 ∧
        (mmG1 (ρ / 128) (E.encode, γ, δ)).Promises (mmG1 (ρ / 128) (E.encode, γ, δ)).1 ∧
        ((mmG1 (ρ / 128) (E.encode, γ, δ)).lipG : ℝ) * (mmG1 (ρ / 128) (E.encode, γ, δ)).del
          = 1 / (2 * ((ρ : ℝ) / 128)) * (mmG1 (ρ / 128) (E.encode, γ, δ)).eps ∧
        ∀ xs ys : List QEnt, (mmG1 (ρ / 128) (E.encode, γ, δ)).Sol
            (mmG1 (ρ / 128) (E.encode, γ, δ)).1 (ptOf xs (mmG1 (ρ / 128) (E.encode, γ, δ)).1)
            (ptOf ys (mmG1 (ρ / 128) (E.encode, γ, δ)).1) →
          EOLSol E (uDecE (E.encode, xs))) ∧
      ((qval δ : ℝ) ≤ 2 * ((ρ : ℝ) / 128) * ⌈Real.sqrt (mmG2 (ρ / 128) (E.encode, γ, δ)).1⌉₊ →
        0 < (mmG2 (ρ / 128) (E.encode, γ, δ)).1 ∧
        (mmG2 (ρ / 128) (E.encode, γ, δ)).Promises (mmG2 (ρ / 128) (E.encode, γ, δ)).1 ∧
        ((mmG2 (ρ / 128) (E.encode, γ, δ)).lipG : ℝ) * (mmG2 (ρ / 128) (E.encode, γ, δ)).del
          = 1 / (2 * ((ρ : ℝ) / 128)) * (mmG2 (ρ / 128) (E.encode, γ, δ)).eps ∧
        (∃ (x y : Fin (mmG2 (ρ / 128) (E.encode, γ, δ)).1 → ℝ) (s : ℝ), 0 < s ∧
          (mmG2 (ρ / 128) (E.encode, γ, δ)).con x y ≤ -s) ∧
        ∀ xs ys : List QEnt, (mmG2 (ρ / 128) (E.encode, γ, δ)).Sol
            (mmG2 (ρ / 128) (E.encode, γ, δ)).1 (ptOf xs (mmG2 (ρ / 128) (E.encode, γ, δ)).1)
            (ptOf ys (mmG2 (ρ / 128) (E.encode, γ, δ)).1) →
          EOLSol E (uDecF (E.encode, xs))) := by
  obtain ⟨-, -, -, -, -, -, -, -, hE, hF, -⟩ := core_binary_complete
  obtain ⟨ρ, hρ, hρ1, h⟩ := minmax_core_sound
  have ha : (0 : ℚ) < ρ / 128 := by positivity
  have ha1 : ρ / 128 ≤ 1 := by linarith
  refine ⟨ρ, hρ, hρ1, poly_mmG1 _, poly_mmG2 _, hE, hF, fun E γ δ hγ hδ => ⟨fun hδq => ?_,
    fun hδq => ?_⟩⟩
  · obtain ⟨⟨πE, πV, -, ha1', hs1, -⟩, -⟩ := h E
    have hn1 := dim1_pos E πE πV
    have e : (mmG1 (ρ / 128) (E.encode, γ, δ)).1 = ((instE E).perm πE πV).H.ne := ha1'.ne
    have hδq' : (qval δ : ℝ) ≤ 2 * ((ρ / 128 : ℚ) : ℝ) *
        ⌈Real.sqrt (mmG1 (ρ / 128) (E.encode, γ, δ)).1⌉₊ := by push_cast; exact hδq
    obtain ⟨-, -, hp⟩ := enc1_promises ha1' hn1 ha ha1
    obtain ⟨p1, p2⟩ := hp γ δ hγ hδ hδq'
    push_cast at p2
    exact ⟨e ▸ hn1, p1, p2, fun xs ys hsol => enc1G_sound ha1' hs1 hγ hδ hδq xs ys hsol⟩
  · obtain ⟨-, ⟨-, ha2, hs2, -⟩⟩ := h E
    have hn2 := dim2_pos E
    have e : (mmG2 (ρ / 128) (E.encode, γ, δ)).1 = (outF E).n := ha2.n
    have hδq' : (qval δ : ℝ) ≤ 2 * ((ρ / 128 : ℚ) : ℝ) *
        ⌈Real.sqrt (mmG2 (ρ / 128) (E.encode, γ, δ)).1⌉₊ := by push_cast; exact hδq
    obtain ⟨-, -, hp⟩ := enc2_promises ha2 ha ha1
    obtain ⟨p1, p2, p3⟩ := hp γ δ hγ hδ hδq'
    push_cast at p2
    exact ⟨e ▸ hn2, p1, p2, p3, fun xs ys hsol => enc2G_sound ha2 hs2 hγ hδ hδq xs ys hsol⟩

attribute [local irreducible] Asm.QE OutE.build1 PDBin.hardB rows1 rows2 in
/-- **Nonvacuity, reduced to the core VI.** For every band width `a > 0` and End-of-Line
instance `E`: if the class (1) core instance (with the numbering of `build1`) has an exact VI
solution, every encoded class (1) instance (`mmE1`, `mmB1`, `mmG1` for all allowed `γ`, `δ`)
has a solution; likewise for class (2) and `outF E`. The antecedents are discharged in
`EncWitness.minmax_nonvacuous_exact`. -/
theorem minmax_nonvacuous_of_vi {a : ℚ} (ha : 0 < a) (E : EndOfLine) :
    ((∃ x, ExactVI (matchRows ((instE E).perm (NumE.πE1 E) (NumE.πV1 E)).H)
        ((instE E).perm (NumE.πE1 E) (NumE.πV1 E)).M x) →
      (∃ x y : Fin (mmE1 a E.encode).1 → ℝ, (mmE1 a E.encode).Sol _ x y) ∧
      (∃ x y : Fin (mmB1 a E.encode).1 → ℝ, (mmB1 a E.encode).Sol _ x y) ∧
      (∀ γ δ : QEnt, 0 < qval γ → 0 < qval δ →
        (qval δ : ℝ) ≤ 2 * a * ⌈Real.sqrt (mmG1 a (E.encode, γ, δ)).1⌉₊ →
        ∃ x y : Fin (mmG1 a (E.encode, γ, δ)).1 → ℝ, (mmG1 a (E.encode, γ, δ)).Sol _ x y)) ∧
    ((∃ x, ExactVI (fullRows (outF E)) (outF E).M x) →
      (∃ x y : Fin (mmE2 a E.encode).1 → ℝ, (mmE2 a E.encode).Sol _ x y) ∧
      (∃ x y : Fin (mmB2 a E.encode).1 → ℝ, (mmB2 a E.encode).Sol _ x y) ∧
      (∀ γ δ : QEnt, 0 < qval γ → 0 < qval δ →
        (qval δ : ℝ) ≤ 2 * a * ⌈Real.sqrt (mmG2 a (E.encode, γ, δ)).1⌉₊ →
        ∃ x y : Fin (mmG2 a (E.encode, γ, δ)).1 → ℝ, (mmG2 a (E.encode, γ, δ)).Sol _ x y)) :=
  ⟨enc1_nonvacuous (build1_agree E) (dim1_pos E _ _) ha,
    enc2_nonvacuous (outF_bagree E) (dim2_pos E) ha⟩

end Lemmata.PolyhedralPPAD.MinMax
