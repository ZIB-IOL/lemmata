module

public import Lemmata.PolyhedralPPAD.Coding.Uncertainty
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Tensor products of local-law polytopes

Manuscript: Section 3.2, Theorem `thm:tensor`.

For site-family sets `QA` on `A` and `QB` on `B` over a finite field `F`, the tensor set
`tensor QA QB` on `A × B` consists of the families whose restriction to every axis fibre
lies in the corresponding factor. We prove
* `tensor_distConst`: distance constants multiply (`Δ(Q⊗) ≥ Δ(QA) Δ(QB)`),
* `famProd_mem_tensor`, `dz_famProd`: the family of laws of products `X_a Y_b` of independent
  draws lies in `Q⊗` and has `d_{(a,b)} = d_a d_b`, so ratios multiply and the bound is sharp
  (`tensor_sharp`).
* `tensor_diffClosed`, `tensor_scalarClosed`: `Q⊗` again satisfies the hypotheses, so the
  theorem iterates to `κ` factors (Section `ReedSolomon`).
The product measure is `μA a · μB b`. Only fibre laws are used; no global law on words.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Coding

variable {A B F : Type*} [Fintype A] [Fintype B] [Field F] [Fintype F] [DecidableEq F]

/-- Law of `c · X` for `X ∼ q`. -/
def lawScale (c : F) (q : F → ℝ) : F → ℝ := fun y => ∑ x, if c * x = y then q x else 0

/-- Multiplication of every symbol by the common scalar `c`. -/
def famScale {I : Type*} (c : F) (p : Fam I F) : Fam I F := fun i => lawScale c (p i)

/-- Closure under multiplication of all symbols by a common scalar. -/
def ScalarClosed {I : Type*} (Q : Set (Fam I F)) : Prop := ∀ p ∈ Q, ∀ c : F, famScale c p ∈ Q

/-- The tensor set: every axis fibre lies in the corresponding factor. -/
def tensor (QA : Set (Fam A F)) (QB : Set (Fam B F)) : Set (Fam (A × B) F) :=
  {p | (∀ b, (fun a => p (a, b)) ∈ QA) ∧ ∀ a, (fun b => p (a, b)) ∈ QB}

/-- Product measure. -/
def pmeas (μA : A → ℝ) (μB : B → ℝ) : A × B → ℝ := fun ab => μA ab.1 * μB ab.2

/-- Law of `X · Y` for independent `X ∼ q`, `Y ∼ r`. -/
def lawMul (q r : F → ℝ) : F → ℝ := fun c => ∑ x, ∑ y, if x * y = c then q x * r y else 0

/-- The product family `(a,b) ↦ law(X_a Y_b)`. -/
def famProd (pA : Fam A F) (pB : Fam B F) : Fam (A × B) F := fun ab => lawMul (pA ab.1) (pB ab.2)

omit [Fintype B] in
lemma avg_pmeas (μA : A → ℝ) (μB : B → ℝ) [Fintype B] (f : A × B → ℝ) :
    avg (pmeas μA μB) f = ∑ a, μA a * ∑ b, μB b * f (a, b) := by
  unfold avg pmeas
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ => by rw [mul_sum]; exact sum_congr rfl fun b _ => by ring

/-- `thm:tensor`, lower bound: distance constants multiply. -/
theorem tensor_distConst {QA : Set (Fam A F)} {QB : Set (Fam B F)} {μA : A → ℝ} {μB : B → ℝ}
    (hμA : ∀ a, 0 ≤ μA a) {ΔA ΔB : ℝ} (hΔB : 0 ≤ ΔB)
    (hA : DistConst μA QA ΔA) (hB : DistConst μB QB ΔB) :
    DistConst (pmeas μA μB) (tensor QA QB) (ΔA * ΔB) := by
  rintro p ⟨hpA, hpB⟩ ⟨a, b⟩
  rw [avg_pmeas]
  -- average in direction `A` at the fixed `b`, then in direction `B` at every `a'`
  have h1 := hA _ (hpA b) a
  have h2 : ∀ a', ΔB * dz (p (a', b)) ≤ ∑ b', μB b' * dz (p (a', b')) := fun a' =>
    hB _ (hpB a') b
  calc ΔA * ΔB * dz (p (a, b)) = ΔB * (ΔA * dz (p (a, b))) := by ring
    _ ≤ ΔB * ∑ a', μA a' * dz (p (a', b)) := mul_le_mul_of_nonneg_left h1 hΔB
    _ = ∑ a', μA a' * (ΔB * dz (p (a', b))) := by
        rw [mul_sum]; exact sum_congr rfl fun a' _ => by ring
    _ ≤ ∑ a', μA a' * ∑ b', μB b' * dz (p (a', b')) :=
        sum_le_sum fun a' _ => mul_le_mul_of_nonneg_left (h2 a') (hμA a')

lemma lawMul_eq_left (q r : F → ℝ) :
    lawMul q r = ∑ x, q x • lawScale x r := by
  funext c
  simp only [lawMul, lawScale, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by split_ifs <;> ring

lemma lawMul_eq_right (q r : F → ℝ) :
    lawMul q r = ∑ y, r y • lawScale y q := by
  funext c
  simp only [lawMul, lawScale, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [mul_comm y x]; split_ifs <;> ring

/-- The product family has every fibre in the corresponding factor. -/
theorem famProd_mem_tensor {QA : Set (Fam A F)} {QB : Set (Fam B F)}
    (cA : Convex ℝ QA) (cB : Convex ℝ QB) (sA : ScalarClosed QA) (sB : ScalarClosed QB)
    {pA : Fam A F} {pB : Fam B F} (hpA : pA ∈ QA) (hpB : pB ∈ QB)
    (prA : ∀ a, IsProb (pA a)) (prB : ∀ b, IsProb (pB b)) :
    famProd pA pB ∈ tensor QA QB := by
  constructor
  · intro b
    have e : (fun a => famProd pA pB (a, b)) = ∑ y, pB b y • famScale y pA := by
      funext a
      simp only [famProd, lawMul_eq_right, famScale, Finset.sum_apply, Pi.smul_apply]
    rw [e]
    exact Convex.sum_mem cA (fun y _ => (prB b).1 y) (prB b).2 fun y _ => sA pA hpA y
  · intro a
    have e : (fun b => famProd pA pB (a, b)) = ∑ x, pA a x • famScale x pB := by
      funext b
      simp only [famProd, lawMul_eq_left, famScale, Finset.sum_apply, Pi.smul_apply]
    rw [e]
    exact Convex.sum_mem cB (fun x _ => (prA a).1 x) (prA a).2 fun x _ => sB pB hpB x

/-- In a field a product vanishes iff a factor does: `d(XY) = d(X) d(Y)`. -/
theorem dz_famProd (q r : F → ℝ) (hq : IsProb q) (hr : IsProb r) :
    dz (lawMul q r) = dz q * dz r := by
  unfold dz lawMul
  have hrow : ∀ x, (∑ y, if x * y = 0 then q x * r y else 0)
      = q x * r 0 + (if x = 0 then q x * (1 - r 0) else 0) := by
    intro x
    by_cases hx : x = 0
    · simp only [hx, zero_mul, ite_true, ← mul_sum, hr.2]; ring
    · rw [sum_eq_single 0]
      · simp [hx]
      · intro y _ hy; simp [mul_eq_zero, hx, hy]
      · simp
  simp only [hrow, sum_add_distrib, ← sum_mul, hq.2, sum_ite_eq', mem_univ, ite_true]
  ring

/-- Sharpness of `thm:tensor`: a distance constant of `Q⊗` is at most the product of the ratios
of any two members of the factors. -/
theorem tensor_sharp {QA : Set (Fam A F)} {QB : Set (Fam B F)} {μA : A → ℝ} {μB : B → ℝ}
    (cA : Convex ℝ QA) (cB : Convex ℝ QB) (sA : ScalarClosed QA) (sB : ScalarClosed QB)
    {Δ : ℝ} (hΔ : DistConst (pmeas μA μB) (tensor QA QB) Δ)
    {pA : Fam A F} {pB : Fam B F} (hpA : pA ∈ QA) (hpB : pB ∈ QB)
    (prA : ∀ a, IsProb (pA a)) (prB : ∀ b, IsProb (pB b)) (a : A) (b : B) :
    Δ * (dz (pA a) * dz (pB b)) ≤
      (avg μA fun a => dz (pA a)) * (avg μB fun b => dz (pB b)) := by
  have h := hΔ _ (famProd_mem_tensor cA cB sA sB hpA hpB prA prB) (a, b)
  simp only [famProd, dz_famProd _ _ (prA _) (prB _)] at h
  rw [avg_pmeas] at h
  convert h using 1
  simp only [avg]
  rw [sum_mul_sum]
  exact sum_congr rfl fun a _ => by rw [mul_sum]; exact sum_congr rfl fun b _ => by ring

/-- `Q⊗` inherits the hypotheses of `thm:mfd` from its factors. -/
theorem tensor_diffClosed {QA : Set (Fam A F)} {QB : Set (Fam B F)} [Nonempty A]
    (hA : DiffClosed QA) (hB : DiffClosed QB) : DiffClosed (tensor QA QB) := by
  refine ⟨?_, ?_, ⟨fun b => ?_, fun a => ?_⟩, ?_⟩
  · rintro p ⟨hpA, -⟩ ⟨a, b⟩
    exact hA.fam _ (hpA b) a
  · rintro p ⟨hpA, hpB⟩ p' ⟨hpA', hpB'⟩ s t hs ht hst
    exact ⟨fun b => hA.convex (hpA b) (hpA' b) hs ht hst,
      fun a => hB.convex (hpB a) (hpB' a) hs ht hst⟩
  · have e : (fun a => word (0 : A × B → F) (a, b)) = word 0 := by funext a s; simp [word]
    rw [e]; exact hA.zero
  · have e : (fun b => word (0 : A × B → F) (a, b)) = word 0 := by funext b s; simp [word]
    rw [e]; exact hB.zero
  · rintro p ⟨hpA, hpB⟩ p' ⟨hpA', hpB'⟩
    exact ⟨fun b => hA.sub _ (hpA b) _ (hpA' b), fun a => hB.sub _ (hpB a) _ (hpB' a)⟩

theorem tensor_scalarClosed {QA : Set (Fam A F)} {QB : Set (Fam B F)}
    (hA : ScalarClosed QA) (hB : ScalarClosed QB) : ScalarClosed (tensor QA QB) := by
  rintro p ⟨hpA, hpB⟩ c
  exact ⟨fun b => hA _ (hpA b) c, fun a => hB _ (hpB a) c⟩

end Lemmata.PolyhedralPPAD.Coding
