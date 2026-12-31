module

public import Lemmata.RollingBallRegret.Known
public import Lemmata.RollingBallRegret.Unknown
public import Lemmata.RollingBallRegret.AdaptiveMinimax
public import Mathlib.Tactic

/-! The two rates in the introduction, using the same scale s and the
same public parameters. The strategy in the unknown case precedes r. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Rates
open Real MeasureTheory Minimax
variable {T m n : ℕ} {D L r : ℝ}

inductive Information | known | unknown

noncomputable def phi : Information → ℝ → ℝ
  | .known => fun z => min z 1
  | .unknown => fun z => log (1 + z)

/-- The oracle term vanishes for a ball. -/
noncomputable def formula (info : Information) (T m : ℕ) (D L r : ℝ) :=
  let s := (D-2*r)*((m:ℝ)*T)^(-(1/4:ℝ))
  L * (D * √T + T*s^2/r * phi info (r/s))

theorem known_eq (ht : 0 < T) (hm : 0 < m) (hr : 0 < r) (hd : 2*r ≤ D) :
    formula .known T m D L r = rate D L r T m := by
  rw [Known.rate_eq ht hm]
  let s := (D-2*r)*((m:ℝ)*T)^(-(1/4:ℝ))
  change L * (D * √T + T*s^2/r * min (r/s) 1) = L * (D * √T + T * min s (s^2/r))
  have hs : 0 ≤ s := mul_nonneg (sub_nonneg.mpr hd) (by positivity)
  rcases hs.eq_or_lt with he | hp
  · simp [← he]
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ T*s^2/r),
    mul_min_of_nonneg _ _ (Nat.cast_nonneg T), mul_one]
  rw [show (T:ℝ)*s^2/r * (r/s) = T*s by field_simp, mul_div_assoc]

theorem unknown_eq (ht : 0 < T) (hm : 0 < m) (hr : 0 < r) (hd : 2*r ≤ D) :
    formula .unknown T m D L r = Unknown.rate D L T m r := by
  rw [Unknown.rate_eq ht hm hr hd, formula, phi, rpow_neg (by positivity)]
  have he : (T:ℝ) * (Unknown.fourthRoot T m)⁻¹ ^ 2 = √((T:ℝ)/m) := by
    rw [inv_pow,Unknown.root_sq,sqrt_div (by positivity)]
    field_simp
    rw [sq_sqrt (by positivity)]
  rw [← Unknown.fourthRoot,← he]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring_nf

def Sharp (info : Information) (V : ℕ → ℕ → ℝ → ℝ → ℝ → ℝ) (C : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ T m : ℕ, 0 < T → 0 < m → ∀ D L r : ℝ,
    0 < L → 0 < r → 2*r ≤ D →
    c * formula info T m D L r ≤ V T m D L r ∧ V T m D L r ≤ C * formula info T m D L r

def Strategies : Prop :=
  ∀ (T m : ℕ), 0 < T → 0 < m → ∀ D L : ℝ, 0 < D → 0 < L →
    ∀ (n : ℕ), 0 < n → ∀ a : Space n,
    (∀ r : ℝ, 0 < r → 2*r ≤ D → ∃ A : Strategy (Space n) m, A.Certified a D r ∧
      A.Guarantees a D L r T (72 * formula .known T m D L r)) ∧
    (∃ A : Strategy (Space n) m, (∀ r : ℝ, 0 < r → A.Certified a D r) ∧
      ∀ r : ℝ, 0 < r → 2*r ≤ D → A.Guarantees a D L r T
        (64000000000 * formula .unknown T m D L r))

theorem strategies : Strategies := by
  intro T m ht hm D L hD hL n hn a
  constructor
  · intro r hr hd
    rw [known_eq ht hm hr hd]
    exact geometric_bound n hn a D L r hL hr hd T m ht hm
  obtain ⟨A,hc,h⟩ := Unknown.upper a hD hL ht hm
  refine ⟨A,hc,fun r hr hd => ?_⟩
  rw [unknown_eq ht hm hr hd]
  exact h r hr hd

/-- The matching finite laws can even be chosen with unique minimizers.
Known losses are linear, unknown losses are oblivious convex functions. -/
def Laws : Prop :=
  ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∃ K : ℕ, ∀ T m : ℕ, 0 < T → 0 < m →
    ∀ D L r : ℝ, 0 < L → 0 < r → 2*r ≤ D →
      Known.LowerAt T m D L r (c * formula .known T m D L r) ∧
      Unknown.Unique.LowerAt T m D L r (K * (m*T)^5) (d * formula .unknown T m D L r)

theorem laws : Laws := by
  obtain ⟨c,hc,h⟩ := Known.lower
  obtain ⟨d,hd,K,k⟩ := Unknown.Unique.lower
  refine ⟨c,d,hc,hd,K,?_⟩
  intro T m ht hm D L r hL hr hD
  rw [known_eq ht hm hr hD,unknown_eq ht hm hr hD]
  exact ⟨h T m ht hm D L r hL hr hD,k T m ht hm D L r hL hr hD⟩

theorem rates :
    Strategies ∧ Laws ∧
    Sharp .known adaptiveValue 72 ∧ Sharp .unknown Unknown.minimaxValue 64000000000 ∧
    Sharp .known Known.minimaxValue 72 ∧ Sharp .unknown Unknown.Unique.minimaxValue 64000000000 := by
  refine ⟨strategies,laws,?_,?_,?_,?_⟩
  · obtain ⟨c,hc,h⟩ := adaptive_two_sided_minimax
    refine ⟨c,hc,?_⟩
    intro T m ht hm D L r hL hr hd
    obtain ⟨lo,mid,hi⟩ := h T m ht hm D L r hL hr hd
    rw [known_eq ht hm hr hd]
    exact ⟨lo.trans mid,hi⟩
  · obtain ⟨c,hc,h⟩ := Unknown.two_sided_minimax
    refine ⟨c,hc,?_⟩
    intro T m ht hm D L r hL hr hd
    rw [unknown_eq ht hm hr hd]
    exact h T m ht hm D L r hL hr hd
  · obtain ⟨c,hc,h⟩ := Known.two_sided_minimax
    refine ⟨c,hc,?_⟩
    intro T m ht hm D L r hL hr hd
    rw [known_eq ht hm hr hd]
    exact h T m ht hm D L r hL hr hd
  · obtain ⟨c,hc,h⟩ := Unknown.Unique.two_sided_minimax
    refine ⟨c,hc,?_⟩
    intro T m ht hm D L r hL hr hd
    rw [unknown_eq ht hm hr hd]
    exact h T m ht hm D L r hL hr hd

end Lemmata.RollingBallRegret.Rates
