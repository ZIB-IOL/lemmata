module

public import Lemmata.TspBounds.TspKit.SplitFactor

@[expose] public section

namespace Lemmata.TspBounds

/-! Scale a nonnegative vector against a symmetric array with
positive diagonal. This part treats a general finite alphabet. -/
noncomputable section
namespace TspKit.Balance
open Finset
set_option maxHeartbeats 600000
variable {A : Type} [Fintype A] {M : A → A → ℝ} {x : A → ℝ}

def act (M : A → A → ℝ) (x : A → ℝ) (i : A) := ∑ j, M i j*x j
def form (M : A → A → ℝ) (x : A → ℝ) := ∑ i, x i*act M x i
def sphere (M : A → A → ℝ) := Set.Ici 0 ∩ {x | form M x = 1}
def monomial (u : A → ℕ) (x : A → ℝ) := ∏ i, (x i)^(u i)
def unit (M : A → A → ℝ) (x : A → ℝ) := fun i => x i/Real.sqrt (form M x)

structure Positive (M : A → A → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ M i j
  diag : ∀ i, 0 < M i i
  sym : ∀ i j, M i j = M j i

lemma act_nn (h : Positive M) (hx : 0 ≤ x) (i : A) : 0 ≤ act M x i :=
  sum_nonneg fun j _ => mul_nonneg (h.nn i j) (hx j)

lemma diagonal (h : Positive M) (hx : 0 ≤ x) (i : A) :
    (x i)^2*M i i ≤ form M x := by
  calc
    _ = x i*(M i i*x i) := by ring
    _ ≤ x i*act M x i := mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun j => M i j*x j) (fun j _ => mul_nonneg (h.nn _ _) (hx j))
        (mem_univ i)) (hx i)
    _ ≤ _ := single_le_sum (f := fun j => x j*act M x j)
      (fun j _ => mul_nonneg (hx j) (act_nn h hx j)) (mem_univ i)

lemma compact (h : Positive M) : IsCompact (sphere M) := by
  let R (i : A) := Real.sqrt (1/M i i)
  apply (isCompact_Icc (a := 0) (b := R)).of_isClosed_subset
  · have hc : Continuous (form M) := by unfold form act; fun_prop
    exact isClosed_Ici.inter (isClosed_eq hc continuous_const)
  intro x hx
  refine ⟨hx.1,fun i => Real.le_sqrt_of_sq_le ((le_div_iff₀ (h.diag i)).mpr ?_)⟩
  exact (diagonal h hx.1 i).trans_eq hx.2

lemma normalized (hx : 0 ≤ x) (hp : 0 < form M x) : unit M x ∈ sphere M := by
  have he (i) : act M (unit M x) i = act M x i/Real.sqrt (form M x) := by
    simp only [act,unit,mul_div_assoc',sum_div]
  refine ⟨fun i => div_nonneg (hx i) (Real.sqrt_nonneg _),?_⟩
  change form M (unit M x) = 1
  unfold form
  simp only [he]
  change ∑ i, x i/Real.sqrt (form M x)*(act M x i/Real.sqrt (form M x)) = 1
  simp only [div_mul_div_comm,← sq,Real.sq_sqrt hp.le,← sum_div]
  exact div_self hp.ne'

lemma scaled (M : A → A → ℝ) (x : A → ℝ) (u : A → ℕ) :
    monomial u (unit M x) = monomial u x / Real.sqrt (form M x)^(∑ i, u i) := by
  simp only [monomial,unit,div_pow,prod_div_distrib,prod_pow_eq_pow_sum]

lemma optimum [Nonempty A] (h : Positive M) (u : A → ℕ) :
    ∃ r ∈ sphere M, 0 < monomial u r ∧ IsMaxOn (monomial u) (sphere M) r := by
  let x := fun _ : A => (1:ℝ)
  have hx : 0 ≤ x := fun _ => zero_le_one
  have hp : 0 < form M x := by
    obtain ⟨i⟩ := ‹Nonempty A›
    exact lt_of_lt_of_le (by simpa [x] using h.diag i) (diagonal h hx i)
  have hu := normalized hx hp
  have hv : Continuous (monomial u) := by unfold monomial; fun_prop
  obtain ⟨r,hr,he⟩ := (compact h).exists_isMaxOn ⟨_,hu⟩ hv.continuousOn
  have hh : 0 < monomial u (unit M x) :=
    prod_pos fun i _ => pow_pos (div_pos one_pos (Real.sqrt_pos.mpr hp)) _
  exact ⟨r,hr,hh.trans_le (he hu),he⟩

end TspKit.Balance
