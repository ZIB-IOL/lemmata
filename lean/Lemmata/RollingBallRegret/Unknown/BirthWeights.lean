module

public import Lemmata.RollingBallRegret.Unknown.Chronology
public import Lemmata.RollingBallRegret.Unknown.Motion
public import Mathlib.Tactic

/-! Window prices on the realized births. Each coefficient vector has
energy at most 1/k before replacing the formal axes. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree.Ledger
open Finset Classical LowerUnits Windows Minimax Node Real
variable {n T m : ℕ} {C η : ℝ} {U : LowerUnits T m C} (R : Ledger U n η)
  {t i b : ℕ}

def recent (t i : ℕ) := R.B.filter fun b => Recent m b (2 ^ i) t
def H (b : ℕ) := (R.node b).height T m
def Δ (b : ℕ) := (R.node b).delta T m
def ω (t i : ℕ) := weight (cost m U.J R.B R.H t i)
def scale (t i b : ℕ) := √(R.ω t i / 2 ^ i) * √(U.J / 2 ^ i * ψ (2 ^ i * R.H b))
def W (t i : ℕ) := ∑ b ∈ R.recent t i, R.scale t i b • R.F.tag (R.node b)

theorem H_pos (b : ℕ) : 0 < R.H b := height_pos (U := U) _
theorem scale_nonneg (t i b : ℕ) : 0 ≤ R.scale t i b :=
  mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)

theorem recent_sub (t i : ℕ) : R.recent t i ⊆ Signals.window m t i := by
  intro b hb
  obtain ⟨hb, hl, hh⟩ := mem_filter.mp hb
  obtain ⟨_, _, hp, _⟩ := R.birth_call hb
  exact mem_Ioc.mpr ⟨by omega, hl⟩

theorem scale_energy (t i : ℕ) : ∑ b ∈ R.recent t i, R.scale t i b ^ 2 ≤ 1 / 2 ^ i := by
  have hj := zero_lt_one.trans_le U.one_le_J
  have hc := cost_nonneg m hj.le (B := R.B) (H := R.H) (fun b _ => R.H_pos b) t i
  have hw : 0 ≤ R.ω t i := (weight_mem hc).1
  calc
    _ = R.ω t i / 2 ^ i * cost m U.J R.B R.H t i := by
      rw [cost, ← sum_filter, mul_sum]
      apply sum_congr rfl
      intro b _
      have := ψ_pos (mul_pos (by positivity : 0 < (2 : ℝ) ^ i) (R.H_pos b))
      rw [scale, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    _ ≤ _ := by unfold ω weight; field_simp; linarith

theorem W_norm (t i : ℕ) : ‖R.W t i‖ ≤ 2 / √((2 : ℝ) ^ i) := by
  have hn : (R.recent t i).card ≤ 4096 * (slots T m) := by
    have hc : (R.recent t i).card ≤ m * T := (card_le_card (filter_subset _ _ : R.recent t i ⊆ R.B)).trans R.birth_count
    unfold slots
    rw [Nat.mul_assoc]
    omega
  have hb (b) (h : b ∈ R.recent t i) := (mem_filter.mp h).1
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  apply (norm_bound (w := R.scale t i) (u := fun b => R.F.tag (R.node b))
    (fun b _ => R.scale_nonneg t i b) R.F.accuracy.nonneg
    (fun b h => R.F.norm _ (R.birth_legal (hb b h)))
    (fun b h c h' ne => R.F.coherent _ (R.birth_legal (hb b h)) _ (R.birth_legal (hb c h'))
      (fun he => ne (R.node_inj (hb b h) (hb c h') he))) (R.F.accuracy.support hn)).trans
  rw [div_pow, sq_sqrt (by positivity), div_eq_mul_one_div]
  linarith only [R.scale_energy t i, show 0 ≤ 1 / (2 : ℝ) ^ i by positivity]

def record : (R.F.game R.g).Record where
  B := R.B
  H := R.H
  W := R.W
  calls _ h := R.birth_call h
  pos b _ := R.H_pos b
  count := R.birth_count
  mem _ _ _ _ := R.F.space.sum_mem fun _ _ => R.F.space.smul_mem _ (R.F.mem _)
  norm t _ i _ := R.W_norm t i

end Lemmata.RollingBallRegret.Unknown.Tree.Ledger
