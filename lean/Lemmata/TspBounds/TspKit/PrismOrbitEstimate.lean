module

public import Lemmata.TspBounds.TspKit.PrismReflection

@[expose] public section

namespace Lemmata.TspBounds

/-! A single product simultaneously bounds the logarithmic contributions
of both orientations. No symmetry of successive roundings is required. -/
noncomputable section
namespace Prism.Tensor.Pack.Mirror
open TspKit Real Finset
open scoped BigOperators
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

def unitCost (x : WordT 6) (y : WordC) :=
  (rate:ℝ)*(2/15*score (T ∘ x) (U ∘ y)) + bias
def packed (x : WordT 6) := run 6 x start
def factor32 (v : ℕ) (y : WordC) := prod32 (passes y v)
def charge (v : ℕ) := (PacketLog.unit:ℝ)*Real.log v + PacketLog.unit

lemma log_transfer (x y : ℝ) (h : ((3424:ℕ):ℝ)*Real.log 2 + x ≤ y) :
    (rate:ℝ)*(2/15*(x/((32:ℕ):ℝ))) + bias ≤ (PacketLog.unit:ℝ)*y + PacketLog.unit := by
  have hl := PacketLog.ln2_lower
  norm_num [PacketLog.unit,rate,bias,PacketLog.offset] at hl h ⊢
  linarith only [h,hl]

lemma log_charge (p : Signs → ℝ) (hp : ∀ d, 0 < p d) (g : Signs → ℕ)
    (hg : ∀ d, (2:ℝ)^107*p d ≤ g d) :
    0 < ∏ d, g d ∧
    (rate:ℝ)*(2/15*(𝔼 d, Real.log (p d))) + bias ≤ charge (∏ d, g d) := by
  have hh : (2:ℝ)^3424*(∏ d, p d) ≤ ↑(∏ d, g d) := by
    rw [Nat.cast_prod]
    have he := prod_le_prod₀ (s := univ) (fun d _ => mul_nonneg (by positivity : 0 ≤ (2:ℝ)^107)
      (hp d).le) (fun d _ => hg d)
    rw [prod_mul_distrib,prod_const,card_univ,signs_card,← pow_mul] at he
    exact he
  have pp := prod_pos (s := univ) (fun d _ => hp d)
  have hc := mul_pos (by positivity : (0:ℝ) < 2^3424) pp
  refine ⟨Nat.cast_pos.mp (hc.trans_le hh),?_⟩
  have he := Real.log_le_log hc hh
  rw [Real.log_mul (by positivity) pp.ne', Real.log_pow, Real.log_prod (fun d _ => (hp d).ne')] at he
  rw [Fintype.expect_eq_sum_div_card,signs_card]
  exact log_transfer _ _ he

lemma both_costs (x : WordT 6) (y : WordC) :
    0 < factor32 (packed x) y ∧
    unitCost x y ≤ charge (factor32 (packed x) y) ∧
    unitCost (permT x) (permC y) ≤ charge (factor32 (packed x) y) := by
  obtain ⟨g,he,hu,hl⟩ := eliminate (by decide) x (seed_raw initial)
  obtain ⟨he',hu'⟩ := passes_eq y g hu
  rw [factor32,packed,start_eq,he,he',prod32_lane _ hu']
  have hh := log_charge _ (sample_pos (y := T ∘ x) (B := U ∘ y)
      (fun _ => T_ok _) (fun _ => U_ok _)) (value y g)
    (value_upper x y g (fun d => (internal_bound initial_ok x d).trans
      (mul_le_mul_of_nonneg_left (hl d) (by norm_num))))
  refine ⟨hh.1,hh.2,?_⟩
  have hr (d : Signs) : eval (permT x) (seed initial) d ≤ (↑((g ∘ permD) d) : ℝ) := by
    have hr := eval_symmetry x (permD d)
    rw [flipD] at hr
    exact hr.trans_le (hl _)
  have hs := log_charge _ (sample_pos (y := T ∘ permT x) (B := U ∘ permC y)
      (fun _ => T_ok _) (fun _ => U_ok _)) (value (permC y) (g ∘ permD))
    (value_upper (permT x) (permC y) _ (fun d =>
      (internal_bound initial_ok _ d).trans (mul_le_mul_of_nonneg_left (hr d) (by norm_num))))
  rw [← Equiv.prod_comp permD] at hs
  simp only [outer_symmetry] at hs
  exact hs.2

lemma unitCost_le (x : WordT 6) (y : WordC) : unitCost x y ≤ PacketLog.top :=
  (estimate_upper x y).trans (Nat.cast_le.mpr (PacketLog.read_le _))

end Prism.Tensor.Pack.Mirror
